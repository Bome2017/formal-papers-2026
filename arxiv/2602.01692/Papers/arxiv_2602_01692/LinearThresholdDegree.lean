module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hao Huang, Rui Rao, "On the $\ell$-th
   largest degree of an intersecting family", arXiv:2602.01692,
   https://arxiv.org/abs/2602.01692. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_01692.AddTwoDegree

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# Linear-Threshold $(\ell+1)$-th Largest Degree Bound and Joint Extremal Witnesses

This module proves the linear-threshold $(\ell+1)$-th largest degree bound
$\binom{n-2}{k-2} + \binom{n-\ell-1}{k-\ell}$ for $\varepsilon k \le \ell \le k + 1$ and
$n > C(\varepsilon) k$ (`arXiv:2602.01692`), together with joint intended-domain non-vacuity and
sharpness witnesses on `oneStarFamily` and `franklWangExtremalFamily` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_01692.nthLargestDegree_succ_le_of_mul_le`,
  `Papers.arxiv_2602_01692.exists_linear_threshold_nthLargestDegree_succ_le`,
  `Papers.arxiv_2602_01692.exists_linear_threshold_nthLargestDegree_succ_le_choose`: linear
  threshold bound on `nthLargestDegree ℱ (ℓ + 1)` for `ε * k ≤ ℓ ≤ k + 1`, with explicit
  threshold parameter `ε : ℝ` and explicit $C(\varepsilon)$.
- `Papers.arxiv_2602_01692.largeGround_joint_witness_add_two`,
  `Papers.arxiv_2602_01692.largeGround_joint_witness_succ`: non-vacuous extremal witnesses
  satisfying all hypotheses of both Section 4 headline theorems simultaneously.

## Source correspondence

From `main.tex` (`arXiv:2602.01692`):

-  (lines 171–174, 707–787): `nthLargestDegree_succ_le_of_mul_le`,
  `exists_linear_threshold_nthLargestDegree_succ_le`,
  `exists_linear_threshold_nthLargestDegree_succ_le_choose`,
  `largeGround_joint_witness_add_two`, `largeGround_joint_witness_succ`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_01692

open Finset

/-! ### 1. The linear-threshold $(\ell+1)$-th largest degree bound -/

section LinearThresholdDegree

private lemma exists_base_for_linear_threshold (T : ℕ) :
    ∃ M₀ : ℕ, 3 ≤ M₀ ∧ ∀ ⦃k ℓ : ℕ⦄, 10 ≤ ℓ → ℓ ≤ k + 1 → k ≤ T * ℓ →
      2 ^ (2 * k + ℓ + 1 - ℓ / 2) ≤ M₀ ^ (ℓ / 2 - 2) := by
  refine ⟨max 3 (2 ^ (8 * T + 5)), le_max_left _ _, fun k ℓ hℓ10 hℓk hkT ↦ ?_⟩
  set m := ℓ / 2
  have hm_ge : 5 ≤ m := by omega
  have hℓ_ub : ℓ ≤ 2 * m + 1 := by omega
  have hk_ub : k ≤ T * (2 * m + 1) := hkT.trans (Nat.mul_le_mul_left T hℓ_ub)
  have hmul_T : 2 * k ≤ 8 * T * (m - 2) := by
    have hm_ineq : 2 * m + 1 ≤ 4 * (m - 2) := by omega
    calc
      2 * k ≤ 2 * (T * (2 * m + 1)) := Nat.mul_le_mul_left 2 hk_ub
      _ ≤ 2 * (T * (4 * (m - 2))) := Nat.mul_le_mul_left 2 (Nat.mul_le_mul_left T hm_ineq)
      _ = 8 * T * (m - 2) := by ring
  have hmul_const : ℓ + 1 - m ≤ 5 * (m - 2) := by omega
  have h_exp : 2 * k + ℓ + 1 - m ≤ (8 * T + 5) * (m - 2) := by
    calc
      2 * k + ℓ + 1 - m = 2 * k + (ℓ + 1 - m) := by omega
      _ ≤ 8 * T * (m - 2) + 5 * (m - 2) := Nat.add_le_add hmul_T hmul_const
      _ = (8 * T + 5) * (m - 2) := by ring
  calc
    2 ^ (2 * k + ℓ + 1 - m) ≤ 2 ^ ((8 * T + 5) * (m - 2)) :=
      Nat.pow_le_pow_right (by omega) h_exp
    _ = (2 ^ (8 * T + 5)) ^ (m - 2) := pow_mul 2 (8 * T + 5) (m - 2)
    _ ≤ (max 3 (2 ^ (8 * T + 5))) ^ (m - 2) := Nat.pow_le_pow_left (le_max_right _ _) _

private lemma choose_le_two_pow_mul_choose_of_add {A B r : ℕ} (hA : 2 * r ≤ A) :
    (A + B).choose r ≤ 2 ^ B * A.choose r := by
  have hv := Nat.add_choose_eq A B r
  rw [Nat.sum_antidiagonal_eq_sum_range_succ (fun x y ↦ A.choose x * B.choose y)] at hv
  calc
    (A + B).choose r
        = ∑ x ∈ range (r + 1), A.choose x * B.choose (r - x) := hv
    _ ≤ ∑ x ∈ range (r + 1), A.choose r * B.choose (r - x) := by
          refine sum_le_sum fun x hx ↦ Nat.mul_le_mul_right _ ?_
          rw [mem_range] at hx
          exact choose_le_choose_of_two_mul_le (by omega) hA
    _ = A.choose r * ∑ x ∈ range (r + 1), B.choose (r - x) := by rw [← mul_sum]
    _ ≤ A.choose r * 2 ^ B := by
          refine Nat.mul_le_mul_left _ ?_
          have hsum_eq : ∑ x ∈ range (r + 1), B.choose (r - x) = ∑ y ∈ range (r + 1), B.choose y :=
            sum_range_reflect (fun y ↦ B.choose y) (r + 1)
          rw [hsum_eq]
          by_cases hrB : r + 1 ≤ B + 1
          · exact (sum_le_sum_of_subset (range_mono hrB)).trans_eq (Nat.sum_range_choose B)
          · have hsplit : range (r + 1) = range (B + 1) ∪ (range (r + 1) \ range (B + 1)) := by
              ext y
              simp only [mem_union, mem_sdiff, mem_range]
              omega
            have hzero : ∑ y ∈ range (r + 1) \ range (B + 1), B.choose y = 0 := by
              refine sum_eq_zero fun y hy ↦ ?_
              rw [mem_sdiff, mem_range, mem_range] at hy
              exact Nat.choose_eq_zero_of_lt (by omega)
            rw [hsplit, sum_union disjoint_sdiff_self_right, hzero, add_zero,
              Nat.sum_range_choose B]
    _ = 2 ^ B * A.choose r := by ring

private lemma card_filter_inter_pair_le_sub_of_intersecting {n k L : ℕ} (hLn : L ≤ n)
    (hLk : L ≤ k + 2) (hL2 : 2 ≤ L) {ℱ : Finset (Finset (Fin n))}
    (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting)
    {c j : Fin n} (hcP : c ∈ finInitialSegment n L) (hjP : j ∈ finInitialSegment n L)
    (hcj : c ≠ j) {B : Finset (Fin n)} (hBℱ : B ∈ ℱ)
    (hBP : B ∩ finInitialSegment n L = ((finInitialSegment n L).erase c).erase j) :
    prefixSetDegree L ℱ {c, j} ≤ (n - L).choose (k - 2) - (n - k - 2).choose (k - 2) := by
  set P := finInitialSegment n L
  set Q := (univ : Finset (Fin n)) \ P
  set T₀ : Finset (Fin n) := B \ P
  have hT₀_sub : T₀ ⊆ Q := by
    intro x hx
    rcases mem_sdiff.mp hx with ⟨_, hxP⟩
    exact mem_sdiff.mpr ⟨mem_univ x, hxP⟩
  have hT₀_card : #T₀ = k - (L - 2) := by
    have hsp : #(B ∩ P) + #T₀ = #B := card_inter_add_card_sdiff B P
    have hBP_card : #(B ∩ P) = L - 2 := by
      rw [hBP, card_erase_of_mem (mem_erase.mpr ⟨hcj.symm, hjP⟩), card_erase_of_mem hcP,
        card_finInitialSegment_of_le hLn]
      omega
    rw [hsz hBℱ, hBP_card] at hsp
    omega
  have hQ_card : #Q = n - L := by
    rw [card_sdiff_of_subset (subset_univ P), card_univ, Fintype.card_fin,
      card_finInitialSegment_of_le hLn]
  set 𝒮 : Finset (Finset (Fin n)) := {A ∈ ℱ | A ∩ P = {c, j}}
  have hinj : Set.InjOn (fun A : Finset (Fin n) ↦ A \ P) (𝒮 : Set (Finset (Fin n))) := by
    intro A₁ hA₁ A₂ hA₂ heq
    have h1 : A₁ ∩ P = {c, j} := (mem_filter.mp (mem_coe.mp hA₁)).2
    have h2 : A₂ ∩ P = {c, j} := (mem_filter.mp (mem_coe.mp hA₂)).2
    ext x
    by_cases hxP : x ∈ P
    · have hx1 : x ∈ A₁ ↔ x ∈ A₁ ∩ P := ⟨fun h ↦ mem_inter.mpr ⟨h, hxP⟩, fun h ↦ (mem_inter.mp h).1⟩
      have hx2 : x ∈ A₂ ↔ x ∈ A₂ ∩ P := ⟨fun h ↦ mem_inter.mpr ⟨h, hxP⟩, fun h ↦ (mem_inter.mp h).1⟩
      rw [hx1, hx2, h1, h2]
    · have hx1 : x ∈ A₁ ↔ x ∈ A₁ \ P := ⟨fun h ↦ mem_sdiff.mpr ⟨h, hxP⟩, fun h ↦ (mem_sdiff.mp h).1⟩
      have hx2 : x ∈ A₂ ↔ x ∈ A₂ \ P := ⟨fun h ↦ mem_sdiff.mpr ⟨h, hxP⟩, fun h ↦ (mem_sdiff.mp h).1⟩
      have heq' : A₁ \ P = A₂ \ P := heq
      rw [hx1, hx2, heq']
  have himg_sub : 𝒮.image (fun A ↦ A \ P) ⊆
      (Q.powersetCard (k - 2)).filter fun R ↦ ¬ Disjoint R T₀ := by
    intro R hR
    rcases mem_image.mp hR with ⟨A, hA𝒮, rfl⟩
    rcases mem_filter.mp hA𝒮 with ⟨hAℱ, hAP⟩
    have hRsub : A \ P ⊆ Q := fun x hx ↦
      mem_sdiff.mpr ⟨mem_univ x, (mem_sdiff.mp hx).2⟩
    have hRcard : #(A \ P) = k - 2 := by
      have hsp : #(A ∩ P) + #(A \ P) = #A := card_inter_add_card_sdiff A P
      rw [hsz hAℱ, hAP, card_pair hcj] at hsp
      omega
    have hnot_disj : ¬ Disjoint (A \ P) T₀ := by
      have hintAB := hint hAℱ hBℱ
      rw [Finset.not_disjoint_iff] at hintAB ⊢
      obtain ⟨x, hxA, hxB⟩ := hintAB
      by_cases hxP : x ∈ P
      · exfalso
        have hxAP : x ∈ A ∩ P := mem_inter.mpr ⟨hxA, hxP⟩
        have hxBP : x ∈ B ∩ P := mem_inter.mpr ⟨hxB, hxP⟩
        rw [hAP, mem_insert, mem_singleton] at hxAP
        rw [hBP] at hxBP
        rcases hxAP with rfl | rfl
        · exact (mem_erase.mp (mem_erase.mp hxBP).2).1 rfl
        · exact (mem_erase.mp hxBP).1 rfl
      · exact ⟨x, mem_sdiff.mpr ⟨hxA, hxP⟩, mem_sdiff.mpr ⟨hxB, hxP⟩⟩
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hRsub, hRcard⟩, hnot_disj⟩
  have hcompl_sub : (Q.powersetCard (k - 2)).filter (fun R ↦ ¬ Disjoint R T₀) ⊆
      Q.powersetCard (k - 2) \ (Q \ T₀).powersetCard (k - 2) := by
    intro R hR
    rcases mem_filter.mp hR with ⟨hRQ, hnot⟩
    refine mem_sdiff.mpr ⟨hRQ, fun hRdisj ↦ hnot ?_⟩
    rw [mem_powersetCard] at hRdisj
    rw [disjoint_left]
    intro x hxR hxT₀
    exact (mem_sdiff.mp (hRdisj.1 hxR)).2 hxT₀
  have hsub_pow : (Q \ T₀).powersetCard (k - 2) ⊆ Q.powersetCard (k - 2) :=
    powersetCard_mono sdiff_subset
  have hcard_le : #𝒮 ≤ (n - L).choose (k - 2) - (n - L - (k - (L - 2))).choose (k - 2) := by
    rw [← card_image_of_injOn hinj]
    refine (card_le_card (himg_sub.trans hcompl_sub)).trans_eq ?_
    rw [card_sdiff_of_subset hsub_pow, card_powersetCard, card_powersetCard, hQ_card,
      card_sdiff_of_subset hT₀_sub, hQ_card, hT₀_card]
  have hchoose_le : (n - k - 2).choose (k - 2) ≤
      (n - L - (k - (L - 2))).choose (k - 2) := by
    refine Nat.choose_le_choose (k - 2) ?_
    omega
  rw [prefixSetDegree_def]
  exact hcard_le.trans (Nat.sub_le_sub_left hchoose_le _)

private lemma pow_mul_choose_le_choose_sub_k_two {M₀ n k m : ℕ} (hm2 : 2 ≤ m)
    (hmk : m ≤ k) (hn : (M₀ + 3) * k ≤ n) :
    M₀ ^ (m - 2) * (n - k - 2).choose (k - m) ≤ (n - k - 2).choose (k - 2) := by
  suffices hstep : ∀ d ≤ m - 2,
      M₀ ^ d * (n - k - 2).choose (k - m) ≤ (n - k - 2).choose (k - m + d) by
    simpa [show k - m + (m - 2) = k - 2 by omega] using hstep (m - 2) le_rfl
  intro d hd
  induction d with
  | zero => simp
  | succ d ih =>
    have hd_le : d ≤ m - 2 := by omega
    have hprev := ih hd_le
    set r := k - m + d
    have hr_lt : r + 1 ≤ k - 2 := by omega
    have hr_step := Nat.choose_succ_right_eq (n - k - 2) r
    have hquot : M₀ * (r + 1) ≤ n - k - 2 - r := by
      have hmul1 : M₀ * (r + 1) ≤ M₀ * k := Nat.mul_le_mul_left M₀ (by omega)
      have h3k : (M₀ + 3) * k = M₀ * k + 3 * k := by ring
      omega
    have hmul : (r + 1) * (M₀ ^ (d + 1) * (n - k - 2).choose (k - m)) ≤
        (r + 1) * (n - k - 2).choose (r + 1) := by
      calc
        (r + 1) * (M₀ ^ (d + 1) * (n - k - 2).choose (k - m))
            = (M₀ * (r + 1)) * (M₀ ^ d * (n - k - 2).choose (k - m)) := by
              rw [pow_succ']; ring
        _ ≤ (n - k - 2 - r) * (n - k - 2).choose r := Nat.mul_le_mul hquot hprev
        _ = (n - k - 2).choose r * (n - k - 2 - r) := by ring
        _ = (n - k - 2).choose (r + 1) * (r + 1) := hr_step.symm
        _ = (r + 1) * (n - k - 2).choose (r + 1) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.succ_pos r)

/-- **The $(\ell+1)$-th Largest Degree Bound (`Nat.choose` Explicit Parameter Form)**: for every
integer ratio `T`, `54 ≤ k`, `10 ≤ ℓ ≤ k + 1`, `k ≤ T * ℓ`, and `n ≥ M * k` (with explicit
`M = max 13 (max 3 (2 ^ (8 * T + 5)) + 6)`), every `k`-uniform intersecting family `ℱ` on `Fin n`
satisfies
`nthLargestDegree ℱ (ℓ + 1)` is bounded by
`(n - 2).choose (k - 2) + if ℓ ≤ k then (n - ℓ - 1).choose (k - ℓ) else 0`.
-/
theorem nthLargestDegree_succ_le_of_mul_le (T : ℕ) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ ⦃k ℓ n : ℕ⦄, 54 ≤ k → 10 ≤ ℓ → ℓ ≤ k + 1 → k ≤ T * ℓ → M * k ≤ n →
      ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
        (ℱ : Set (Finset (Fin n))).Sized k →
        (ℱ : Set (Finset (Fin n))).Intersecting →
        nthLargestDegree ℱ (ℓ + 1) ≤
          (n - 2).choose (k - 2) + if ℓ ≤ k then (n - ℓ - 1).choose (k - ℓ) else 0 := by
  obtain ⟨M₀, hM₀3, hM₀_pow⟩ := exists_base_for_linear_threshold T
  refine ⟨max 13 (M₀ + 6), by omega, fun k ℓ n hk54 hℓ10 hℓk hkT hn ℱ hsz hint ↦ ?_⟩
  have hM₀_le : (M₀ + 3) * k ≤ n := by
    have h1 : M₀ + 3 ≤ max 13 (M₀ + 6) := le_trans (by omega) (le_max_right 13 (M₀ + 6))
    exact (Nat.mul_le_mul_right k h1).trans hn
  have h13k : 13 * k ≤ n := (Nat.mul_le_mul_right k (le_max_left 13 (M₀ + 6))).trans hn
  by_cases hℓ_eq : ℓ = k + 1
  · subst hℓ_eq
    rw [ite_eq_right (by omega), add_zero]
    exact degree_add_two_le_of_ge hk54 (by omega) hsz hint
  have hℓ_le_k : ℓ ≤ k := by omega
  rw [ite_eq_left hℓ_le_k]
  set L := ℓ + 1
  have hk2 : 2 ≤ k := by omega
  have hL2 : 2 ≤ L := by omega
  have hL3 : 3 ≤ L := by omega
  have hL_le_k1 : L ≤ k + 1 := by omega
  have hL_le_n : L ≤ n := by omega
  have h4kL : 4 * k + L ≤ n := by omega
  have ht1 : (ℱ : Set (Finset (Fin n))).IsTIntersecting 1 := Set.isTIntersecting_one_iff.mpr hint
  obtain ⟨ℱ', hsh, hsz', ht', -, hant, hnth⟩ :=
    exists_isLShifted_and_antitone (t := 1) (ℓ := L) hsz ht1
  rw [Set.isTIntersecting_one_iff] at ht'
  have hnth_le : nthLargestDegree ℱ' L ≤ (n - 2).choose (k - 2) + (n - ℓ - 1).choose (k - ℓ) := by
    set P := finInitialSegment n L
    set m := ℓ / 2
    have hm_eq : (L - 1) / 2 = m := by omega
    have hm2 : 2 ≤ m := by omega
    have hmk : m ≤ k := by omega
    have h2mL : 2 * m < L := by omega
    have hL_rep : L ≤ k + (L - 1) / 2 := by omega
    set 𝒢 := largeDegreePrefixFamily k L ℱ'
    have h𝒢sub : ∀ X ∈ 𝒢, X ⊆ P := fun X hX ↦ (mem_largeDegreePrefixFamily.mp hX).1
    have h𝒢card : ∀ X ∈ 𝒢, #X ≤ m := fun X hX ↦ by
      have := (mem_largeDegreePrefixFamily.mp hX).2.1
      omega
    have h𝒢int : (𝒢 : Set (Finset (Fin n))).Intersecting :=
      intersecting_largeDegreePrefixFamily h4kL hL_rep hsh hsz' ht'
    have hX_not : ∀ X ⊆ P, X ∉ 𝒢 →
        prefixSetDegree L ℱ' X ≤ 2 ^ (2 * k - m) * (n - k - 2).choose (k - m) := by
      intro X hXP hXnot
      have hchoose_shift : (n - L).choose (k - m) ≤ 2 ^ k * (n - k - 2).choose (k - m) := by
        have hadd : n - L = (n - k - 2) + (k + 2 - L) := by omega
        rw [hadd]
        have h2km := choose_le_two_pow_mul_choose_of_add (A := n - k - 2) (B := k + 2 - L)
          (r := k - m) (by omega)
        exact h2km.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega)))
      by_cases hXm : #X ≤ m
      · rw [mem_largeDegreePrefixFamily] at hXnot
        push Not at hXnot
        have hlt := hXnot hXP (by omega)
        rw [hm_eq] at hlt
        have hr_nn : 0 ≤ (k : ℤ) - (L : ℤ) + (m : ℤ) := by omega
        set r := ((k : ℤ) - (L : ℤ) + (m : ℤ)).toNat
        have hr_eq : (k : ℤ) - (L : ℤ) + (m : ℤ) = (r : ℤ) := by omega
        rw [hr_eq, binom_natCast] at hlt
        have hr_le_km : r ≤ k - m := by omega
        have htop_le : (n - k - L + m).choose r ≤ (n - L).choose r :=
          Nat.choose_le_choose r (by omega)
        have hbot_le : (n - L).choose r ≤ (n - L).choose (k - m) :=
          choose_le_choose_of_two_mul_le hr_le_km (by omega)
        have hpow_eq : 2 ^ (k - m) * 2 ^ k = 2 ^ (2 * k - m) := by
          rw [← pow_add]; congr 1; omega
        calc
          prefixSetDegree L ℱ' X
              ≤ 2 ^ (k - m) * (n - k - L + m).choose r := hlt.le
          _ ≤ 2 ^ (k - m) * (n - L).choose (k - m) :=
              Nat.mul_le_mul_left _ (htop_le.trans hbot_le)
          _ ≤ 2 ^ (k - m) * (2 ^ k * (n - k - 2).choose (k - m)) :=
              Nat.mul_le_mul_left _ hchoose_shift
          _ = 2 ^ (2 * k - m) * (n - k - 2).choose (k - m) := by rw [← mul_assoc, hpow_eq]
      · have hle := prefixSetDegree_le_choose hL_le_n hsz' X
        have hchoose_le : (n - L).choose (k - #X) ≤ (n - L).choose (k - m) :=
          choose_le_choose_of_two_mul_le (by omega) (by omega)
        have h1 : 2 ^ k * (n - k - 2).choose (k - m) ≤
            2 ^ (2 * k - m) * (n - k - 2).choose (k - m) :=
          Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by omega) (by omega))
        exact hle.trans (hchoose_le.trans (hchoose_shift.trans h1))
    have hB_le : 2 ^ L * (2 ^ (2 * k - m) * (n - k - 2).choose (k - m)) ≤
        (n - k - 2).choose (k - 2) := by
      have hpow_le : 2 ^ L * 2 ^ (2 * k - m) ≤ 2 ^ (2 * k + ℓ + 1 - m) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by omega) (by omega)
      have hM : 2 ^ (2 * k + ℓ + 1 - m) ≤ M₀ ^ (m - 2) := hM₀_pow hℓ10 hℓk hkT
      have hch := pow_mul_choose_le_choose_sub_k_two (M₀ := M₀) (n := n) (k := k) (m := m)
        hm2 hmk hM₀_le
      calc
        2 ^ L * (2 ^ (2 * k - m) * (n - k - 2).choose (k - m))
            = (2 ^ L * 2 ^ (2 * k - m)) * (n - k - 2).choose (k - m) := by ring
        _ ≤ M₀ ^ (m - 2) * (n - k - 2).choose (k - m) := Nat.mul_le_mul_right _ (hpow_le.trans hM)
        _ ≤ (n - k - 2).choose (k - 2) := hch
    have hD_bound : ∀ j ∈ P,
        (∀ u ∈ Icc 2 m,
          #{Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ j ∈ Z ∧ #Z = u} ≤ (L - 2).choose (u - 2)) →
        #{A ∈ ℱ' | A ∩ P ∈ 𝒢 ∧ #(A ∩ P) ≤ 2 ∧ j ∈ A} ≤
          (n - L).choose (k - 2) - (n - k - 2).choose (k - 2) →
        elemDegree ℱ' j ≤ (n - 2).choose (k - 2) := by
      intro j hjP hdeg_j hpair_bound
      set D₁_hi : Finset (Finset (Fin n)) := {A ∈ ℱ' | j ∈ A ∧ A ∩ P ∈ 𝒢 ∧ 3 ≤ #(A ∩ P)}
      set D₂ : Finset (Finset (Fin n)) := {A ∈ ℱ' | j ∈ A ∧ A ∩ P ∉ 𝒢}
      have hpart : {A ∈ ℱ' | j ∈ A} =
          {A ∈ ℱ' | A ∩ P ∈ 𝒢 ∧ #(A ∩ P) ≤ 2 ∧ j ∈ A} ∪ D₁_hi ∪ D₂ := by
        ext A
        simp only [D₁_hi, D₂, mem_filter, mem_union]
        constructor
        · rintro ⟨hA, hjA⟩
          by_cases hAP : A ∩ P ∈ 𝒢
          · by_cases h2 : #(A ∩ P) ≤ 2
            · exact Or.inl (Or.inl ⟨hA, hAP, h2, hjA⟩)
            · exact Or.inl (Or.inr ⟨hA, hjA, hAP, by omega⟩)
          · exact Or.inr ⟨hA, hjA, hAP⟩
        · rintro ((⟨hA, _, _, hjA⟩ | ⟨hA, hjA, _, _⟩) | ⟨hA, hjA, _⟩) <;> exact ⟨hA, hjA⟩
      have hD₁_hi_eq : D₁_hi =
          ((Icc 3 k).biUnion fun u ↦ {X ∈ 𝒢 | j ∈ X ∧ #X = u}).biUnion
            fun X ↦ {A ∈ ℱ' | A ∩ P = X} := by
        ext A
        simp only [D₁_hi, mem_filter, mem_biUnion, mem_Icc]
        constructor
        · rintro ⟨hA, hjA, hAP, h3⟩
          have hcard_le : #(A ∩ P) ≤ k := (card_le_card inter_subset_left).trans_eq (hsz' hA)
          exact ⟨A ∩ P, ⟨#(A ∩ P), ⟨h3, hcard_le⟩, hAP, mem_inter.mpr ⟨hjA, hjP⟩, rfl⟩, hA, rfl⟩
        · rintro ⟨X, ⟨u, ⟨hu3, _⟩, hX𝒢, hjX, rfl⟩, hA, rfl⟩
          exact ⟨hA, (mem_inter.mp hjX).1, hX𝒢, hu3⟩
      have hdisj_X : ((((Icc 3 k).biUnion fun u ↦ {X ∈ 𝒢 | j ∈ X ∧ #X = u}) :
          Finset (Finset (Fin n))) : Set (Finset (Fin n))).PairwiseDisjoint
            (fun X ↦ {A ∈ ℱ' | A ∩ P = X}) := by
        intro X₁ _ X₂ _ hne
        refine disjoint_left.mpr fun A hA₁ hA₂ ↦ hne ?_
        exact (mem_filter.mp hA₁).2.symm.trans (mem_filter.mp hA₂).2
      have hdisj_u : ((Icc 3 k : Finset ℕ) : Set ℕ).PairwiseDisjoint
          (fun u ↦ {X ∈ 𝒢 | j ∈ X ∧ #X = u}) := by
        intro u₁ _ u₂ _ hne
        refine disjoint_left.mpr fun X hX₁ hX₂ ↦ hne ?_
        exact (mem_filter.mp hX₁).2.2.symm.trans (mem_filter.mp hX₂).2.2
      have hD₁_hi_bound :
          #D₁_hi ≤ ∑ u ∈ Icc 3 k, (L - 2).choose (u - 2) * (n - L).choose (k - u) := by
        rw [hD₁_hi_eq, card_biUnion hdisj_X, sum_biUnion hdisj_u]
        calc
          ∑ u ∈ Icc 3 k, ∑ X ∈ {X ∈ 𝒢 | j ∈ X ∧ #X = u}, #{A ∈ ℱ' | A ∩ P = X}
              ≤ ∑ u ∈ Icc 3 k, ∑ _X ∈ {X ∈ 𝒢 | j ∈ X ∧ #X = u}, (n - L).choose (k - u) := by
                refine sum_le_sum fun u _ ↦ sum_le_sum fun X hX ↦ ?_
                have hXu : #X = u := (mem_filter.mp hX).2.2
                rw [← hXu]
                exact prefixSetDegree_le_choose hL_le_n hsz' X
          _ = ∑ u ∈ Icc 3 k, #{X ∈ 𝒢 | j ∈ X ∧ #X = u} * (n - L).choose (k - u) := by
                refine sum_congr rfl fun u _ ↦ ?_
                rw [sum_const, smul_eq_mul]
          _ ≤ ∑ u ∈ Icc 3 k, (L - 2).choose (u - 2) * (n - L).choose (k - u) := by
                refine sum_le_sum fun u hu ↦ Nat.mul_le_mul_right _ ?_
                exact filter_upwardClosure_card_eq_le_choose h𝒢sub h𝒢card hdeg_j (mem_Icc.mp hu).1
      have hD₂_sub : D₂ ⊆ (P.powerset.filter (fun X ↦ j ∈ X ∧ X ∉ 𝒢)).biUnion
          (fun X ↦ {A ∈ ℱ' | A ∩ P = X}) := by
        intro A hA
        rcases mem_filter.mp hA with ⟨hAℱ', hjA, hAPnot⟩
        exact mem_biUnion.mpr ⟨A ∩ P, mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
          mem_inter.mpr ⟨hjA, hjP⟩, hAPnot⟩, mem_filter.mpr ⟨hAℱ', rfl⟩⟩
      have hD₂_bound : #D₂ ≤ 2 ^ L * (2 ^ (2 * k - m) * (n - k - 2).choose (k - m)) := by
        calc
          #D₂ ≤ #((P.powerset.filter (fun X ↦ j ∈ X ∧ X ∉ 𝒢)).biUnion
                (fun X ↦ {A ∈ ℱ' | A ∩ P = X})) := card_le_card hD₂_sub
          _ ≤ ∑ X ∈ P.powerset.filter (fun X ↦ j ∈ X ∧ X ∉ 𝒢), #{A ∈ ℱ' | A ∩ P = X} :=
                card_biUnion_le
          _ ≤ ∑ _X ∈ P.powerset.filter (fun X ↦ j ∈ X ∧ X ∉ 𝒢),
                2 ^ (2 * k - m) * (n - k - 2).choose (k - m) := by
                refine sum_le_sum fun X hX ↦ ?_
                rcases mem_filter.mp hX with ⟨hXP, _, hXnot⟩
                exact hX_not X (mem_powerset.mp hXP) hXnot
          _ = #(P.powerset.filter (fun X ↦ j ∈ X ∧ X ∉ 𝒢)) *
                (2 ^ (2 * k - m) * (n - k - 2).choose (k - m)) := by
                rw [sum_const, smul_eq_mul]
          _ ≤ #P.powerset * (2 ^ (2 * k - m) * (n - k - 2).choose (k - m)) :=
                Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
          _ = 2 ^ L * (2 ^ (2 * k - m) * (n - k - 2).choose (k - m)) := by
                rw [card_powerset, card_finInitialSegment_of_le hL_le_n]
      have hsum := sum_binom_prefix_shift_eq hk2 hL2 hL_le_n
      have hdeg_le : elemDegree ℱ' j ≤
          ({A ∈ ℱ' | A ∩ P ∈ 𝒢 ∧ #(A ∩ P) ≤ 2 ∧ j ∈ A}).card + #D₁_hi + #D₂ := by
        rw [elemDegree_def, hpart]
        exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      have hle_choose_diff : (n - k - 2).choose (k - 2) ≤ (n - L).choose (k - 2) :=
        Nat.choose_le_choose (k - 2) (by omega)
      have hD₂_le' : #D₂ ≤ (n - k - 2).choose (k - 2) := hD₂_bound.trans hB_le
      omega
    obtain ⟨i, hiP, hi_mdeg⟩ :=
      prefix_upwardClosure_mDegree_le (n := n) (ℓ := L) (m := m) h2mL hL_le_n h𝒢sub h𝒢int
    have hi_deg : ∀ u ∈ Icc 2 m,
        #{Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ i ∈ Z ∧ #Z = u} ≤ (L - 2).choose (u - 2) := by
      intro u hu
      have h2u : 2 ≤ u := (mem_Icc.mp hu).1
      have hum : u ≤ m := (mem_Icc.mp hu).2
      have hres := hi_mdeg u hum
      have hcast : (u : ℤ) - 2 = (u : ℤ) - ((2 : ℕ) : ℤ) := rfl
      rwa [hcast, binom_sub_nat_of_le h2u] at hres
    have hpair_le : #{Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ i ∈ Z ∧ #Z = 2} ≤ 1 :=
      pair_mem_upwardClosure_mDegree_eq_one_pair_bound hm2 hi_deg
    have hnth_ant : nthLargestDegree ℱ' L = elemDegree ℱ' ⟨L - 1, by omega⟩ :=
      nthLargestDegree_eq_of_antitone hant (by omega : 1 ≤ L) hL_le_n
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hpair_le with h0 | h1
    · have hpair0 := card_pair_le_zero_of_upwardClosure_mDegree_zero hL2 hL_le_n (ℱ := ℱ') hiP h0
      have hle_i := hD_bound i hiP hi_deg (by rw [hpair0]; exact Nat.zero_le _)
      rw [hnth_ant]
      have hlast_le_i : elemDegree ℱ' ⟨L - 1, by omega⟩ ≤ elemDegree ℱ' i :=
        hant (Nat.le_sub_one_of_lt (mem_finInitialSegment.mp hiP))
      exact (hlast_le_i.trans hle_i).trans (Nat.le_add_right _ _)
    · obtain ⟨W₀, hW₀⟩ := card_eq_one.mp h1
      have hW₀_mem : W₀ ∈ {Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ i ∈ Z ∧ #Z = 2} :=
        hW₀ ▸ mem_singleton_self W₀
      rcases mem_filter.mp hW₀_mem with ⟨hW₀up, hW₀P, hiW₀, hW₀2⟩
      obtain ⟨c, hci, hW₀_eq⟩ : ∃ c ≠ i, W₀ = {c, i} := by
        obtain ⟨a, b, hab, rfl⟩ := card_eq_two.mp hW₀2
        rcases mem_insert.mp hiW₀ with rfl | hmem
        · exact ⟨b, hab.symm, by rw [pair_comm]⟩
        · rw [mem_singleton.mp hmem]
          exact ⟨a, hab, rfl⟩
      subst hW₀_eq
      have hcP : c ∈ P := hW₀P (mem_insert_self c {i})
      by_cases hex_small : ∃ j ∈ P, j ≠ c ∧
          #{A ∈ ℱ' | A ∩ P ∈ 𝒢 ∧ #(A ∩ P) ≤ 2 ∧ j ∈ A} ≤
            (n - L).choose (k - 2) - (n - k - 2).choose (k - 2)
      · obtain ⟨j, hjP, hjc, hjsmall⟩ := hex_small
        have hj_deg := all_prefix_not_single_element_deg_bound hL3 hL_le_n hm2 h𝒢sub h𝒢card
          h𝒢int hiP hcP hci hi_deg hW₀up j hjP hjc
        have hle_j := hD_bound j hjP hj_deg hjsmall
        rw [hnth_ant]
        exact ((hant (Nat.le_sub_one_of_lt (mem_finInitialSegment.mp hjP))).trans hle_j).trans
          (Nat.le_add_right _ _)
      · push Not at hex_small
        have hall_or : ∀ A ∈ ℱ', c ∈ A ∨ P.erase c ⊆ A := by
          intro A hA
          by_contra hnot
          rw [not_or] at hnot
          rcases hnot with ⟨hcA, hPnot⟩
          rw [not_subset] at hPnot
          obtain ⟨j, hjPe, hjA⟩ := hPnot
          have hjc : j ≠ c := (mem_erase.mp hjPe).1
          have hjP : j ∈ P := mem_of_mem_erase hjPe
          have hj_lt := hex_small j hjP hjc
          have hj_deg := all_prefix_not_single_element_deg_bound hL3 hL_le_n hm2 h𝒢sub h𝒢card
            h𝒢int hiP hcP hci hi_deg hW₀up j hjP hjc
          have hj_le1 : #{Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ j ∈ Z ∧ #Z = 2} ≤ 1 :=
            pair_mem_upwardClosure_mDegree_eq_one_pair_bound hm2 hj_deg
          have hj_pos : 0 < #{Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ j ∈ Z ∧ #Z = 2} := by
            by_contra h0'
            have hj0 : #{Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ j ∈ Z ∧ #Z = 2} = 0 := by omega
            have h0c := card_pair_le_zero_of_upwardClosure_mDegree_zero hL2 hL_le_n (ℱ := ℱ')
              hjP hj0
            rw [h0c] at hj_lt
            exact Nat.not_lt_zero _ hj_lt
          have hj1 : #{Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ j ∈ Z ∧ #Z = 2} = 1 := by omega
          obtain ⟨Z₀, hZ₀⟩ := card_eq_one.mp hj1
          have hZ₀_mem : Z₀ ∈ {Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ j ∈ Z ∧ #Z = 2} :=
            hZ₀ ▸ mem_singleton_self Z₀
          rcases mem_filter.mp hZ₀_mem with ⟨hZ₀up, hZ₀P, hjZ₀, hZ₀2⟩
          rcases mem_upwardClosure.mp hZ₀up with ⟨X, hX𝒢, hXZ₀⟩
          have hallX := all_mem_pair_of_upwardClosure_mDegree_eq_one hL3 hL_le_n hm2 h𝒢sub h𝒢card
            h𝒢int hiP hcP hci hi_deg hW₀up X hX𝒢
          have hcZ₀ : c ∈ Z₀ := hXZ₀ hallX
          have hZ₀_eq : Z₀ = {c, j} := by
            obtain ⟨a, b, hab, hZ₀_ab⟩ := card_eq_two.mp hZ₀2
            rw [hZ₀_ab] at hcZ₀ hjZ₀ ⊢
            rcases mem_insert.mp hcZ₀ with rfl | hcb
            · have hb : b = j := by
                rcases mem_insert.mp hjZ₀ with h | h
                · exact (hjc h).elim
                · exact (mem_singleton.mp h).symm
              subst hb; rfl
            · rw [← mem_singleton.mp hcb] at hjZ₀ ⊢
              rcases mem_insert.mp hjZ₀ with rfl | h
              · rw [pair_comm]
              · have hjc_eq : j = c := mem_singleton.mp h
                exact (hjc hjc_eq).elim
          rw [hZ₀_eq] at hZ₀
          have hX_mem : A ∩ P ∈ prefixTrace L ℱ' := mem_prefixTrace.mpr ⟨A, hA, rfl⟩
          have hsub_Pe : A ∩ P ⊆ (P.erase c).erase j := by
            intro x hx
            rcases mem_inter.mp hx with ⟨hxA, hxP⟩
            exact mem_erase.mpr ⟨fun h ↦ hjA (h ▸ hxA), mem_erase.mpr ⟨fun h ↦ hcA (h ▸ hxA), hxP⟩⟩
          have hB_tr : (P.erase c).erase j ∈ prefixTrace L ℱ' :=
            prefixTrace_upward_closed hsh hsz' hsub_Pe
              ((erase_subset _ _).trans (erase_subset _ _)) hX_mem (by
                have hP_card : #P = L := card_finInitialSegment_of_le hL_le_n
                rw [card_erase_of_mem (mem_erase.mpr ⟨hjc, hjP⟩), card_erase_of_mem hcP, hP_card]
                omega)
          obtain ⟨B, hBℱ', hBP⟩ := mem_prefixTrace.mp hB_tr
          have hdeg_cj := card_filter_inter_pair_le_sub_of_intersecting hL_le_n (by omega) hL2 hsz'
            ht' hcP hjP hjc.symm hBℱ' hBP
          rw [prefixSetDegree_def] at hdeg_cj
          have heq_sub : {A ∈ ℱ' | A ∩ P ∈ 𝒢 ∧ #(A ∩ P) ≤ 2 ∧ j ∈ A} ⊆
              {A ∈ ℱ' | A ∩ P = {c, j}} := by
            intro A' hA'
            rcases mem_filter.mp hA' with ⟨hA'ℱ, hA'G, hA'2, hjA'⟩
            have hjA'P : j ∈ A' ∩ P := mem_inter.mpr ⟨hjA', hjP⟩
            have hA'up : A' ∩ P ∈ upwardClosure 𝒢 := subset_upwardClosure 𝒢 hA'G
            have hpos' : 0 < #(A' ∩ P) := card_pos.mpr ⟨j, hjA'P⟩
            have hc2' : #(A' ∩ P) = 2 ∨ #(A' ∩ P) = 1 := by omega
            rcases hc2' with h2 | h1'
            · have hm' : A' ∩ P ∈ {Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ j ∈ Z ∧ #Z = 2} :=
                mem_filter.mpr ⟨hA'up, inter_subset_right, hjA'P, h2⟩
              rw [hZ₀, mem_singleton] at hm'
              exact mem_filter.mpr ⟨hA'ℱ, hm'⟩
            · exfalso
              have hA'_eq : A' ∩ P = {j} := by
                obtain ⟨w, hw⟩ := card_eq_one.mp h1'
                rw [hw] at hjA'P
                rw [← mem_singleton.mp hjA'P] at hw
                exact hw
              have hP_card : #P = L := card_finInitialSegment_of_le hL_le_n
              have hP_rest : ((P.erase c).erase j).Nonempty := by
                rw [← card_pos, card_erase_of_mem (mem_erase.mpr ⟨hjc, hjP⟩),
                  card_erase_of_mem hcP, hP_card]
                omega
              obtain ⟨y, hy⟩ := hP_rest
              have hyj : y ≠ j := (mem_erase.mp hy).1
              have hyc : y ≠ c := (mem_erase.mp (mem_erase.mp hy).2).1
              have hyP : y ∈ P := mem_of_mem_erase (mem_of_mem_erase hy)
              have hy_mem : ({y, j} : Finset (Fin n)) ∈
                  {Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ j ∈ Z ∧ #Z = 2} := by
                refine mem_filter.mpr ⟨mem_upwardClosure_of_subset hA'up (by
                  rw [hA'_eq]; exact singleton_subset_iff.mpr
                    (mem_insert_of_mem (mem_singleton_self j))),
                  insert_subset_iff.mpr ⟨hyP, singleton_subset_iff.mpr hjP⟩,
                  mem_insert_of_mem (mem_singleton_self j), card_pair hyj⟩
              rw [hZ₀, mem_singleton] at hy_mem
              have hy_in : y ∈ ({c, j} : Finset (Fin n)) := hy_mem ▸ mem_insert_self y {j}
              rcases mem_insert.mp hy_in with rfl | h
              · exact hyc rfl
              · exact hyj (mem_singleton.mp h)
          have hcard_small := (card_le_card heq_sub).trans hdeg_cj
          omega
        have hi_deg_tail :
            elemDegree ℱ' i ≤ (n - 2).choose (k - 2) + (n - ℓ - 1).choose (k - ℓ) := by
          have hpart_i : {A ∈ ℱ' | i ∈ A} ⊆
              {A ∈ ℱ' | c ∈ A ∧ i ∈ A} ∪ {A ∈ ℱ' | c ∉ A ∧ P.erase c ⊆ A} := by
            intro A hA
            rcases mem_filter.mp hA with ⟨hAℱ', hiA⟩
            by_cases hcA : c ∈ A
            · exact mem_union_left _ (mem_filter.mpr ⟨hAℱ', hcA, hiA⟩)
            · have hPeA : P.erase c ⊆ A := (hall_or A hAℱ').resolve_left hcA
              exact mem_union_right _ (mem_filter.mpr ⟨hAℱ', hcA, hPeA⟩)
          have hstar_le : #{A ∈ ℱ' | c ∈ A ∧ i ∈ A} ≤ (n - 2).choose (k - 2) := by
            have hsub : {A ∈ ℱ' | c ∈ A ∧ i ∈ A} ⊆
                ((univ : Finset (Fin n)).powersetCard k).filter ({c, i} ⊆ ·) := by
              intro A hA
              rcases mem_filter.mp hA with ⟨hAℱ', hcA, hiA⟩
              exact mem_filter.mpr ⟨mem_powersetCard_univ.mpr (hsz' hAℱ'),
                insert_subset_iff.mpr ⟨hcA, singleton_subset_iff.mpr hiA⟩⟩
            exact (card_le_card hsub).trans_eq <| by
              rw [Johnson.card_powersetCard_filter_subset (subset_univ {c, i}) k,
                card_pair hci, card_univ, Fintype.card_fin, ite_eq_left hk2]
          have htail_le : #{A ∈ ℱ' | c ∉ A ∧ P.erase c ⊆ A} ≤ (n - ℓ - 1).choose (k - ℓ) := by
            have hsub : {A ∈ ℱ' | c ∉ A ∧ P.erase c ⊆ A} ⊆
                ((univ.erase c : Finset (Fin n)).powersetCard k).filter (P.erase c ⊆ ·) := by
              intro A hA
              rcases mem_filter.mp hA with ⟨hAℱ', hcA, hPeA⟩
              exact mem_filter.mpr ⟨mem_powersetCard.mpr
                ⟨subset_erase.mpr ⟨subset_univ A, hcA⟩, hsz' hAℱ'⟩, hPeA⟩
            have hPe_card : #(P.erase c) = ℓ := by
              rw [card_erase_of_mem hcP, card_finInitialSegment_of_le hL_le_n]
              omega
            have hPe_sub : P.erase c ⊆ univ.erase c :=
              erase_subset_erase c (subset_univ P)
            exact (card_le_card hsub).trans_eq <| by
              rw [Johnson.card_powersetCard_filter_subset hPe_sub k, hPe_card,
                card_erase_of_mem (mem_univ c), card_univ, Fintype.card_fin,
                ite_eq_left hℓ_le_k, show n - 1 - ℓ = n - ℓ - 1 by omega]
          rw [elemDegree_def]
          exact ((card_le_card hpart_i).trans (card_union_le _ _)).trans
            (Nat.add_le_add hstar_le htail_le)
        rw [hnth_ant]
        exact (hant (Nat.le_sub_one_of_lt (mem_finInitialSegment.mp hiP))).trans hi_deg_tail
  exact hnth.trans hnth_le

/-- **The $(\ell+1)$-th Largest Degree Bound (`binom` Form, )**: for
every real `ε > 0`, there exist `K₀ : ℕ` and `C : ℝ` (with `0 < C`) such that for all
`k ≥ K₀`, `ℓ : ℕ` with `(ℓ : ℝ) ≥ ε * k` and `ℓ ≤ k + 1`, `n : ℕ` with `(n : ℝ) > C * k`, and
every `k`-uniform intersecting family `ℱ` on `Fin n`,
`nthLargestDegree ℱ (ℓ + 1) ≤ binom (n - 2) ((k : ℤ) - 2) + binom (n - ℓ - 1) ((k : ℤ) - ℓ)`. -/
theorem exists_linear_threshold_nthLargestDegree_succ_le {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ⦃k ℓ n : ℕ⦄, K₀ ≤ k → ε * (k : ℝ) ≤ (ℓ : ℝ) → ℓ ≤ k + 1 →
      C * (k : ℝ) < (n : ℝ) →
      ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
        (ℱ : Set (Finset (Fin n))).Sized k →
        (ℱ : Set (Finset (Fin n))).Intersecting →
        nthLargestDegree ℱ (ℓ + 1) ≤
          binom (n - 2) ((k : ℤ) - 2) + binom (n - ℓ - 1) ((k : ℤ) - ℓ) := by
  obtain ⟨T, hT⟩ := exists_nat_gt (1 / ε)
  obtain ⟨M, hM, hbound⟩ := nthLargestDegree_succ_le_of_mul_le T
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (10 / ε)
  refine ⟨max K₀ 54, (M : ℝ), Nat.cast_pos.mpr hM, fun k ℓ n hk hεk hℓk hn ℱ hsz hint ↦ ?_⟩
  have hk_ge_K₀ : K₀ ≤ k := (le_max_left K₀ 54).trans hk
  have hk54 : 54 ≤ k := (le_max_right K₀ 54).trans hk
  have hℓ10 : 10 ≤ ℓ := by
    have h1 : (10 : ℝ) < ε * (k : ℝ) := by
      have h2 : 10 / ε < (K₀ : ℝ) := hK₀
      have h3 : (K₀ : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk_ge_K₀
      exact (div_lt_iff₀' hε).mp (h2.trans_le h3)
    have h2 : (9 : ℝ) < (ℓ : ℝ) := (by linarith : (9 : ℝ) < (10 : ℝ)).trans (h1.trans_le hεk)
    exact_mod_cast (by
      have : (9 : ℕ) < ℓ := Nat.cast_lt.mp (by push_cast; exact h2)
      omega : 10 ≤ ℓ)
  have hkT : k ≤ T * ℓ := by
    have h1 : (k : ℝ) ≤ ((T * ℓ : ℕ) : ℝ) := by
      have h1ε : 1 / ε < (T : ℝ) := hT
      have h2 : (k : ℝ) = (1 / ε) * (ε * (k : ℝ)) := by field_simp
      rw [Nat.cast_mul]
      calc
        (k : ℝ) = (1 / ε) * (ε * (k : ℝ)) := h2
        _ ≤ (T : ℝ) * (ℓ : ℝ) :=
            mul_le_mul h1ε.le hεk (mul_nonneg hε.le (Nat.cast_nonneg k)) (Nat.cast_nonneg T)
    exact Nat.cast_le.mp h1
  have hMn : M * k ≤ n := by
    have : ((M * k : ℕ) : ℝ) < (n : ℝ) := by push_cast; exact hn
    exact (Nat.cast_lt.mp this).le
  have hres := hbound hk54 hℓ10 hℓk hkT hMn hsz hint
  have hk2 : 2 ≤ k := by omega
  have h1 : (k : ℤ) - 2 = (k : ℤ) - ((2 : ℕ) : ℤ) := rfl
  rw [h1, binom_sub_nat_of_le hk2]
  by_cases hℓ_le_k : ℓ ≤ k
  · rw [ite_eq_left hℓ_le_k] at hres
    rwa [binom_sub_nat_of_le hℓ_le_k]
  · rw [ite_eq_right hℓ_le_k, add_zero] at hres
    have hneg : (k : ℤ) - (ℓ : ℤ) < 0 := by omega
    rwa [binom_of_neg hneg, add_zero]

/-- **The $(\ell+1)$-th Largest Degree Bound (`Nat.choose` Form)**: real-parameter version yielding
`(n - 2).choose (k - 2) + if ℓ ≤ k then (n - ℓ - 1).choose (k - ℓ) else 0`. -/
theorem exists_linear_threshold_nthLargestDegree_succ_le_choose {ε : ℝ} (hε : 0 < ε) :
    ∃ K₀ : ℕ, ∃ C : ℝ, 0 < C ∧ ∀ ⦃k ℓ n : ℕ⦄, K₀ ≤ k → ε * (k : ℝ) ≤ (ℓ : ℝ) → ℓ ≤ k + 1 →
      C * (k : ℝ) < (n : ℝ) →
      ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
        (ℱ : Set (Finset (Fin n))).Sized k →
        (ℱ : Set (Finset (Fin n))).Intersecting →
        nthLargestDegree ℱ (ℓ + 1) ≤
          (n - 2).choose (k - 2) + if ℓ ≤ k then (n - ℓ - 1).choose (k - ℓ) else 0 := by
  obtain ⟨K₀, C, hC, hthm⟩ := exists_linear_threshold_nthLargestDegree_succ_le hε
  refine ⟨max K₀ 2, C, hC, fun k ℓ n hk hεk hℓk hn ℱ hsz hint ↦ ?_⟩
  have hk2 : 2 ≤ k := (le_max_right K₀ 2).trans hk
  have hres := hthm ((le_max_left K₀ 2).trans hk) hεk hℓk hn hsz hint
  have h1 : (k : ℤ) - 2 = (k : ℤ) - ((2 : ℕ) : ℤ) := rfl
  rw [h1, binom_sub_nat_of_le hk2] at hres
  by_cases hℓ_le_k : ℓ ≤ k
  · rw [ite_eq_left hℓ_le_k]
    rwa [binom_sub_nat_of_le hℓ_le_k] at hres
  · rw [ite_eq_right hℓ_le_k, add_zero]
    have hneg : (k : ℤ) - (ℓ : ℤ) < 0 := by omega
    rwa [binom_of_neg hneg, add_zero] at hres

end LinearThresholdDegree

/-! ### 2. Joint intended-domain non-vacuity and extremal witnesses -/

section JointWitnesses

/-- **Joint Intended-Domain Non-Vacuity Witness for Theorem 1.4**: there exist `(n, k)` satisfying
`54 ≤ k` and `12 * k < n` together with `oneStarFamily n k ⟨0, _⟩` attaining the sharp `(k + 2)`-th
largest degree `(n - 2).choose (k - 2)`. -/
theorem largeGround_joint_witness_add_two :
    ∃ n k : ℕ, ∃ hn : 0 < n, 54 ≤ k ∧ 12 * k < n ∧
      ((oneStarFamily n k ⟨0, hn⟩ : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))).Sized k ∧
      ((oneStarFamily n k ⟨0, hn⟩ : Finset (Finset (Fin n))) :
        Set (Finset (Fin n))).Intersecting ∧
      nthLargestDegree (oneStarFamily n k ⟨0, hn⟩) (k + 2) =
        (n - 2).choose (k - 2) :=
  ⟨650, 54, by decide, le_rfl, by decide, sized_oneStarFamily 650 54 ⟨0, by decide⟩,
    intersecting_oneStarFamily 650 54 ⟨0, by decide⟩,
    nthLargestDegree_oneStarFamily_add_two (by decide) (by decide) ⟨0, by decide⟩⟩

/-- **Joint Intended-Domain Non-Vacuity Witness for Theorem 1.6**: for any `ε > 0` with `ε ≤ 1`
and the parameters `(K₀, C)` returned by `exists_linear_threshold_nthLargestDegree_succ_le hε`,
there exist `(k, ℓ, n)` satisfying all arithmetic hypotheses together with
`franklWangExtremalFamily n k ℓ` attaining `(n - 2).choose (k - 2) + (n - ℓ - 1).choose (k - ℓ)`.
-/
theorem largeGround_joint_witness_succ {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ K₀ : ℕ, ∃ C : ℝ, 0 < C ∧
      (∀ ⦃k ℓ n : ℕ⦄, K₀ ≤ k → ε * (k : ℝ) ≤ (ℓ : ℝ) → ℓ ≤ k + 1 →
        C * (k : ℝ) < (n : ℝ) →
        ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
          (ℱ : Set (Finset (Fin n))).Sized k →
          (ℱ : Set (Finset (Fin n))).Intersecting →
          nthLargestDegree ℱ (ℓ + 1) ≤
            binom (n - 2) ((k : ℤ) - 2) + binom (n - ℓ - 1) ((k : ℤ) - ℓ)) ∧
      (∃ k ℓ n : ℕ, K₀ ≤ k ∧ ε * (k : ℝ) ≤ (ℓ : ℝ) ∧ ℓ ≤ k ∧ C * (k : ℝ) < (n : ℝ) ∧
        ((franklWangExtremalFamily n k ℓ : Finset (Finset (Fin n))) :
          Set (Finset (Fin n))).Sized k ∧
        ((franklWangExtremalFamily n k ℓ : Finset (Finset (Fin n))) :
          Set (Finset (Fin n))).Intersecting ∧
        nthLargestDegree (franklWangExtremalFamily n k ℓ) (ℓ + 1) =
          (n - 2).choose (k - 2) + (n - ℓ - 1).choose (k - ℓ)) := by
  obtain ⟨K₀, C, hC, hthm⟩ := exists_linear_threshold_nthLargestDegree_succ_le hε
  refine ⟨K₀, C, hC, hthm, ?_⟩
  set k := max K₀ 2
  obtain ⟨N, hN⟩ := exists_nat_gt (C * (k : ℝ))
  set n := max N (k + 1)
  refine ⟨k, k, n, le_max_left K₀ 2, ?_, le_rfl, ?_,
    sized_franklWangExtremalFamily n k k,
    intersecting_franklWangExtremalFamily (by omega) (by omega),
    nthLargestDegree_franklWangExtremalFamily (by omega) le_rfl (by omega)⟩
  · have hk_nonneg : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    calc
      ε * (k : ℝ) ≤ 1 * (k : ℝ) := mul_le_mul_of_nonneg_right hε1 hk_nonneg
      _ = (k : ℝ) := one_mul _
  · have h1 : C * (k : ℝ) < (N : ℝ) := hN
    have h2 : (N : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr (le_max_left N (k + 1))
    exact h1.trans_le h2

end JointWitnesses

end Papers.arxiv_2602_01692
