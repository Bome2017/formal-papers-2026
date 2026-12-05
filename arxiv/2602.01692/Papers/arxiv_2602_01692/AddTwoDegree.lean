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

public import Papers.arxiv_2602_01692.LargeGroundDegree

import Mathlib.Data.Nat.Choose.Vandermonde

/-!
# The $(k+2)$-th Largest Degree Bound and Shared Prefix-Degree Helpers

This module develops shared prefix-degree, upward-closure, and shifting helpers on `Fin n`, and
proves the $(k+2)$-th largest degree bound $\binom{n-2}{k-2}$ for $k \ge 54$ and $n > 12k$ with
$1$-star sharpness for `arXiv:2602.01692` under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2602_01692.sum_binom_prefix_shift_eq`: Vandermonde shift decomposition of
  $\binom{n-2}{k-2}$.
- `Papers.arxiv_2602_01692.prefix_upwardClosure_mDegree_le`: restriction of the uniform low
  $m$-degree lemma to the upward closure of a prefix family $\mathcal{G} \subseteq 2^{[L]}$.
- `Papers.arxiv_2602_01692.degree_add_two_le_of_ge`,
  `Papers.arxiv_2602_01692.exists_threshold_degree_add_two_le`,
  `Papers.arxiv_2602_01692.exists_threshold_degree_add_two_le_choose`,
  `Papers.arxiv_2602_01692.nthLargestDegree_oneStarFamily_add_two`: $(k+2)$-th largest degree
  bound for `54 ≤ k` and `12 * k < n`, with $1$-star sharpness.

## Source correspondence

From `main.tex` (`arXiv:2602.01692`):

-  (lines 142–145, 630–702): `degree_add_two_le_of_ge`,
  `exists_threshold_degree_add_two_le`, `exists_threshold_degree_add_two_le_choose`,
  `nthLargestDegree_oneStarFamily_add_two`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_01692

open Finset

/-! ### 1. Shared prefix-degree, upward-closure, and shifting lemmas -/

section SharedPrefixHelpers

private lemma pow_mul_choose_le_choose_sub_two {M₀ n k m : ℕ} (hk : 3 ≤ k) (hm2 : 2 ≤ m)
    (hmk : m ≤ k) (hn : (M₀ + 2) * k < n) :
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
      have h2k : (M₀ + 2) * k = M₀ * k + 2 * k := by ring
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

/-- Vandermonde shift decomposition:
`∑ j ∈ Icc 3 k, (ℓ - 2).choose (j - 2) * (n - ℓ).choose (k - j) + (n - ℓ).choose (k - 2) =
(n - 2).choose (k - 2)`. -/
lemma sum_binom_prefix_shift_eq {n k ℓ : ℕ} (hk : 2 ≤ k) (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n) :
    (∑ j ∈ Icc 3 k, (ℓ - 2).choose (j - 2) * (n - ℓ).choose (k - j)) +
        (n - ℓ).choose (k - 2) =
      (n - 2).choose (k - 2) := by
  have hv := Nat.add_choose_eq (ℓ - 2) (n - ℓ) (k - 2)
  rw [Nat.sum_antidiagonal_eq_sum_range_succ
    (fun x y ↦ (ℓ - 2).choose x * (n - ℓ).choose y),
    show ℓ - 2 + (n - ℓ) = n - 2 by omega] at hv
  have hsucc : (k - 2).succ = (k - 2) + 1 := rfl
  rw [hsucc, sum_range_succ'] at hv
  simp only [Nat.sub_zero, Nat.choose_zero_right, one_mul] at hv
  rw [hv]
  congr 1
  refine sum_bij (fun j _ ↦ j - 3) ?_ ?_ ?_ ?_
  · intro j hj
    rw [mem_Icc] at hj
    rw [mem_range]
    omega
  · intro j₁ hj₁ j₂ hj₂ h
    rw [mem_Icc] at hj₁ hj₂
    omega
  · intro r hr
    rw [mem_range] at hr
    exact ⟨r + 3, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · intro j hj
    rw [mem_Icc] at hj
    rw [show j - 3 + 1 = j - 2 by omega, show k - 2 - (j - 2) = k - j by omega]

/-- Prefix restriction of the uniform low `m`-degree bound to `upwardClosure 𝒢` on `[ℓ]`. -/
lemma prefix_upwardClosure_mDegree_le {n ℓ m : ℕ} (hℓ : 2 * m < ℓ) (hℓn : ℓ ≤ n)
    {𝒢 : Finset (Finset (Fin n))} (h𝒢sub : ∀ X ∈ 𝒢, X ⊆ finInitialSegment n ℓ)
    (h𝒢int : (𝒢 : Set (Finset (Fin n))).Intersecting) :
    ∃ i ∈ finInitialSegment n ℓ, ∀ j ≤ m,
      #{Z ∈ upwardClosure 𝒢 | Z ⊆ finInitialSegment n ℓ ∧ i ∈ Z ∧ #Z = j} ≤
        binom (ℓ - 2) ((j : ℤ) - 2) := by
  set P := finInitialSegment n ℓ
  set pull : Finset (Fin n) → Finset (Fin ℓ) := fun X ↦ univ.filter fun y ↦ Fin.castLE hℓn y ∈ X
  have hmap_pull : ∀ X ⊆ P, (pull X).map (Fin.castLEEmb hℓn) = X := by
    intro X hX
    ext z
    simp only [pull, mem_map, mem_filter, mem_univ, true_and, Fin.castLEEmb_apply]
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact hy
    · intro hz
      have hzlt : z.val < ℓ := mem_finInitialSegment.mp (hX hz)
      exact ⟨⟨z.val, hzlt⟩, hz, rfl⟩
  set 𝒢₀ : Finset (Finset (Fin ℓ)) := 𝒢.image pull
  have h𝒢₀int : (𝒢₀ : Set (Finset (Fin ℓ))).Intersecting := by
    intro Y₁ hY₁ Y₂ hY₂ hdisj
    rcases mem_image.mp (mem_coe.mp hY₁) with ⟨X₁, hX₁, rfl⟩
    rcases mem_image.mp (mem_coe.mp hY₂) with ⟨X₂, hX₂, rfl⟩
    have hmap := (disjoint_map (Fin.castLEEmb hℓn)).mpr hdisj
    rw [hmap_pull X₁ (h𝒢sub X₁ hX₁), hmap_pull X₂ (h𝒢sub X₂ hX₂)] at hmap
    exact h𝒢int hX₁ hX₂ hmap
  obtain ⟨x₀, hx₀⟩ := exists_mDegree_upwardClosure_le (n := ℓ) (k := m) hℓ h𝒢₀int
  set i₀ : Fin n := Fin.castLE hℓn x₀
  have hi₀P : i₀ ∈ P := mem_finInitialSegment.mpr x₀.isLt
  refine ⟨i₀, hi₀P, fun j hj ↦ ?_⟩
  have hcard_le : #{Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ i₀ ∈ Z ∧ #Z = j} ≤
      mDegree (upwardClosure 𝒢₀) x₀ j := by
    rw [mDegree_def]
    refine card_le_card_of_injOn pull ?_ ?_
    · intro Z hZ
      rcases mem_filter.mp (mem_coe.mp hZ) with ⟨hZup, hZP, hi₀Z, hZj⟩
      rcases mem_upwardClosure.mp hZup with ⟨X, hX𝒢, hXZ⟩
      refine mem_coe.mpr (mem_filter.mpr
        ⟨mem_upwardClosure.mpr ⟨pull X, mem_image_of_mem _ hX𝒢, ?_⟩, ?_, ?_⟩)
      · intro y hy
        rw [mem_filter] at hy ⊢
        exact ⟨mem_univ y, hXZ hy.2⟩
      · rw [mem_filter]
        exact ⟨mem_univ x₀, hi₀Z⟩
      · rw [← card_map (Fin.castLEEmb hℓn), hmap_pull Z hZP, hZj]
    · intro Z₁ hZ₁ Z₂ hZ₂ heq
      have hZ₁P := (mem_filter.mp (mem_coe.mp hZ₁)).2.1
      have hZ₂P := (mem_filter.mp (mem_coe.mp hZ₂)).2.1
      rw [← hmap_pull Z₁ hZ₁P, ← hmap_pull Z₂ hZ₂P, heq]
  exact hcard_le.trans (hx₀ j hj)

/-- If `{c, i} ∈ upwardClosure 𝒢` and `i` meets the binomial `m`-degree bound on `[ℓ]`, then `c`
belongs to every member of `𝒢`. -/
lemma all_mem_pair_of_upwardClosure_mDegree_eq_one {n ℓ m : ℕ} (hℓ : 3 ≤ ℓ) (hℓn : ℓ ≤ n)
    (hm : 2 ≤ m) {𝒢 : Finset (Finset (Fin n))} (h𝒢sub : ∀ X ∈ 𝒢, X ⊆ finInitialSegment n ℓ)
    (h𝒢card : ∀ X ∈ 𝒢, #X ≤ m) (h𝒢int : (𝒢 : Set (Finset (Fin n))).Intersecting)
    {i c : Fin n} (hiP : i ∈ finInitialSegment n ℓ) (hcP : c ∈ finInitialSegment n ℓ)
    (hci : c ≠ i)
    (hdeg : ∀ j ∈ Icc 2 m,
      #{Z ∈ upwardClosure 𝒢 | Z ⊆ finInitialSegment n ℓ ∧ i ∈ Z ∧ #Z = j} ≤
        (ℓ - 2).choose (j - 2))
    (hci_mem : ({c, i} : Finset (Fin n)) ∈ upwardClosure 𝒢) :
    ∀ X ∈ 𝒢, c ∈ X := by
  set P := finInitialSegment n ℓ
  have hmem_pair : ∀ Z ∈ upwardClosure 𝒢, Z ⊆ P → i ∈ Z → #Z ≤ m → c ∈ Z := by
    intro Z hZup hZP hiZ hZm
    by_cases hZ2 : #Z < 2
    · have hpos : 0 < #Z := card_pos.mpr ⟨i, hiZ⟩
      have hZ1 : #Z = 1 := by omega
      obtain ⟨w₀, hZeq⟩ := card_eq_one.mp hZ1
      rw [hZeq] at hiZ
      have hw₀ : i = w₀ := mem_singleton.mp hiZ
      rw [← hw₀] at hZeq
      exfalso
      have hsub_all : ((P.erase i).image fun y ↦ ({i, y} : Finset (Fin n))) ⊆
          {Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ i ∈ Z ∧ #Z = 2} := by
        intro W hW
        rcases mem_image.mp hW with ⟨y, hy, rfl⟩
        have hyP : y ∈ P := mem_of_mem_erase hy
        have hyi : y ≠ i := (mem_erase.mp hy).1
        refine mem_filter.mpr ⟨mem_upwardClosure_of_subset hZup (by
          rw [hZeq]
          exact singleton_subset_iff.mpr (mem_insert_self i {y})),
          insert_subset_iff.mpr ⟨hiP, singleton_subset_iff.mpr hyP⟩,
          mem_insert_self i {y}, card_pair hyi.symm⟩
      have hinj : Set.InjOn (fun y ↦ ({i, y} : Finset (Fin n))) (P.erase i : Set (Fin n)) := by
        intro y₁ hy₁ y₂ hy₂ heq
        have hy₁i : y₁ ≠ i := (mem_erase.mp (mem_coe.mp hy₁)).1
        have hy₁mem : y₁ ∈ ({i, y₁} : Finset (Fin n)) := mem_insert_of_mem (mem_singleton_self _)
        rw [show ({i, y₁} : Finset (Fin n)) = ({i, y₂} : Finset (Fin n)) from heq] at hy₁mem
        rcases mem_insert.mp hy₁mem with rfl | h
        · exact (hy₁i rfl).elim
        · exact mem_singleton.mp h
      have hle := (card_le_card hsub_all).trans (hdeg 2 (mem_Icc.mpr ⟨le_rfl, hm⟩))
      rw [card_image_of_injOn hinj, card_erase_of_mem hiP, card_finInitialSegment_of_le hℓn,
        Nat.sub_self, Nat.choose_zero_right] at hle
      omega
    · set j := #Z
      have hj2 : 2 ≤ j := by omega
      have hj : j ∈ Icc 2 m := mem_Icc.mpr ⟨hj2, hZm⟩
      set 𝒜j : Finset (Finset (Fin n)) :=
        ((P.powersetCard j).filter fun W ↦ ({c, i} : Finset (Fin n)) ⊆ W)
      have h𝒜j_sub : 𝒜j ⊆ {W ∈ upwardClosure 𝒢 | W ⊆ P ∧ i ∈ W ∧ #W = j} := by
        intro W hW
        rcases mem_filter.mp hW with ⟨hWP, hciW⟩
        rcases mem_powersetCard.mp hWP with ⟨hWPsub, hWj⟩
        exact mem_filter.mpr ⟨mem_upwardClosure_of_subset hci_mem hciW, hWPsub,
          hciW (mem_insert_of_mem (mem_singleton_self i)), hWj⟩
      have h𝒜j_card : #𝒜j = (ℓ - 2).choose (j - 2) := by
        have hsubP : ({c, i} : Finset (Fin n)) ⊆ P :=
          insert_subset_iff.mpr ⟨hcP, singleton_subset_iff.mpr hiP⟩
        rw [Johnson.card_powersetCard_filter_subset hsubP j, card_pair hci,
          card_finInitialSegment_of_le hℓn, ite_eq_left hj2]
      have heq_set : 𝒜j = {W ∈ upwardClosure 𝒢 | W ⊆ P ∧ i ∈ W ∧ #W = j} :=
        eq_of_subset_of_card_le h𝒜j_sub ((hdeg j hj).trans_eq h𝒜j_card.symm)
      have hZ_mem : Z ∈ {W ∈ upwardClosure 𝒢 | W ⊆ P ∧ i ∈ W ∧ #W = j} :=
        mem_filter.mpr ⟨hZup, hZP, hiZ, rfl⟩
      rw [← heq_set] at hZ_mem
      exact (mem_filter.mp hZ_mem).2 (mem_insert_self c {i})
  intro X hX𝒢
  have hXup : X ∈ upwardClosure 𝒢 := subset_upwardClosure 𝒢 hX𝒢
  by_contra hcX
  have hint_ci : ¬ Disjoint X ({c, i} : Finset (Fin n)) :=
    intersecting_upwardClosure h𝒢int hXup hci_mem
  rw [disjoint_left] at hint_ci
  push Not at hint_ci
  obtain ⟨y, hyX, hyci⟩ := hint_ci
  have hyi : y = i := by
    rcases mem_insert.mp hyci with rfl | hy'
    · exact (hcX hyX).elim
    · exact mem_singleton.mp hy'
  subst hyi
  exact hcX (hmem_pair X hXup (h𝒢sub X hX𝒢) hyX (h𝒢card X hX𝒢))

private lemma exists_shift_sdiff_subset_of_isLShifted {n k ℓ : ℕ}
    {ℱ : Finset (Finset (Fin n))} (hsh : IsLShifted ℓ ℱ) (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    {A T : Finset (Fin n)} (hA : A ∈ ℱ) (hTP : T ⊆ finInitialSegment n ℓ) (hTk : #T = k)
    (hAT : A ∩ finInitialSegment n ℓ ⊆ T) :
    T ∈ ℱ := by
  set P := finInitialSegment n ℓ
  set C := A \ P
  set D := T \ A
  have hCD : #C = #D := by
    have hspA : #(A ∩ P) + #C = #A := card_inter_add_card_sdiff A P
    have hspT : #D + #(T ∩ A) = #T := card_sdiff_add_card_inter T A
    have hTA : T ∩ A = A ∩ P := by
      ext x
      simp only [mem_inter]
      exact ⟨fun ⟨hxT, hxA⟩ ↦ ⟨hxA, hTP hxT⟩, fun hx ↦ ⟨hAT (mem_inter.mpr hx), hx.1⟩⟩
    rw [hsz hA] at hspA
    rw [hTk, hTA] at hspT
    omega
  have hstep : ∀ (r : ℕ) (B C' D' : Finset (Fin n)), B ∈ ℱ → C' ⊆ B → Disjoint C' P →
      D' ⊆ P → Disjoint D' B → #C' = r → #D' = r → (B \ C') ∪ D' ∈ ℱ := by
    intro r
    induction r with
    | zero =>
      intro B C' D' hB _ _ _ _ hC' hD'
      rw [card_eq_zero.mp hC', card_eq_zero.mp hD', sdiff_empty, union_empty]
      exact hB
    | succ r ih =>
      intro B C' D' hB hC'B hC'P hD'P hD'B hC'r hD'r
      obtain ⟨i, hiC'⟩ := card_pos.mp (by omega : 0 < #C')
      obtain ⟨j, hjD'⟩ := card_pos.mp (by omega : 0 < #D')
      have hiP : i ∉ P := disjoint_left.mp hC'P hiC'
      have hjP : j ∈ P := hD'P hjD'
      have hiB : i ∈ B := hC'B hiC'
      have hjB : j ∉ B := disjoint_left.mp hD'B hjD'
      have hB₁ : insert j (B.erase i) ∈ ℱ :=
        insert_erase_mem_of_isLShifted hsh hB hjP hiP hiB hjB
      set B₁ := insert j (B.erase i)
      set C₁ := C'.erase i
      set D₁ := D'.erase j
      have hC₁B₁ : C₁ ⊆ B₁ := fun x hx ↦
        mem_insert_of_mem (mem_erase.mpr ⟨(mem_erase.mp hx).1, hC'B (mem_erase.mp hx).2⟩)
      have hD₁B₁ : Disjoint D₁ B₁ := by
        rw [disjoint_left]
        intro x hx hxB₁
        rcases mem_erase.mp hx with ⟨hxj, hxD'⟩
        rcases mem_insert.mp hxB₁ with rfl | hx_er
        · exact hxj rfl
        · exact disjoint_left.mp hD'B hxD' (mem_of_mem_erase hx_er)
      have hmem := ih B₁ C₁ D₁ hB₁ hC₁B₁ (hC'P.mono_left (erase_subset i C'))
        ((erase_subset j D').trans hD'P) hD₁B₁
        (by rw [card_erase_of_mem hiC', hC'r]; omega)
        (by rw [card_erase_of_mem hjD', hD'r]; omega)
      have heq : (B₁ \ C₁) ∪ D₁ = (B \ C') ∪ D' := by
        have hjC' : j ∉ C' := fun h ↦ disjoint_left.mp hC'P h hjP
        have hiD' : i ∉ D' := fun h ↦ hiP (hD'P h)
        have hij_ne : i ≠ j := fun h ↦ hiP (h ▸ hjP)
        ext x
        simp only [B₁, C₁, D₁, mem_union, mem_sdiff, mem_insert, mem_erase]
        by_cases hxj : x = j
        · rw [hxj]; simp [hjD', hjB, hjC']
        · by_cases hxi : x = i
          · rw [hxi]; simp [hiC', hiD', hij_ne]
          · simp [hxj, hxi]
      rwa [← heq]
  have heqT : (A \ C) ∪ D = T := by
    ext x
    simp only [C, D, mem_union, mem_sdiff]
    constructor
    · rintro (⟨hxA, hnotC⟩ | ⟨hxT, _⟩)
      · have hxP : x ∈ P := by
          by_contra hxnot
          exact hnotC ⟨hxA, hxnot⟩
        exact hAT (mem_inter.mpr ⟨hxA, hxP⟩)
      · exact hxT
    · intro hxT
      by_cases hxA : x ∈ A
      · exact Or.inl ⟨hxA, fun h ↦ h.2 (hTP hxT)⟩
      · exact Or.inr ⟨hxT, hxA⟩
  have hmem := hstep (#C) A C D hA sdiff_subset disjoint_sdiff_self_left (sdiff_subset.trans hTP)
    disjoint_sdiff_self_left rfl hCD.symm
  rwa [heqT] at hmem

/-- Upper bound `≤ 1` on the 2-degree of `i` in `upwardClosure 𝒢`. -/
lemma pair_mem_upwardClosure_mDegree_eq_one_pair_bound {m ℓ n : ℕ}
    (hm : 2 ≤ m) {𝒢 : Finset (Finset (Fin n))} {i : Fin n}
    (hdeg : ∀ j ∈ Icc 2 m,
      #{Z ∈ upwardClosure 𝒢 | Z ⊆ finInitialSegment n ℓ ∧ i ∈ Z ∧ #Z = j} ≤
        (ℓ - 2).choose (j - 2)) :
    #{Z ∈ upwardClosure 𝒢 | Z ⊆ finInitialSegment n ℓ ∧ i ∈ Z ∧ #Z = 2} ≤ 1 := by
  have h2 : 2 ∈ Icc 2 m := mem_Icc.mpr ⟨le_rfl, hm⟩
  simpa using hdeg 2 h2

/-- Propagation of the binomial `m`-degree bound to every `j ∈ [ℓ] \ {c}` when `{c, i}` belongs
to `upwardClosure 𝒢`. -/
lemma all_prefix_not_single_element_deg_bound {n ℓ m : ℕ} (hℓ : 3 ≤ ℓ) (hℓn : ℓ ≤ n)
    (hm : 2 ≤ m) {𝒢 : Finset (Finset (Fin n))}
    (h𝒢sub : ∀ X ∈ 𝒢, X ⊆ finInitialSegment n ℓ)
    (h𝒢card : ∀ X ∈ 𝒢, #X ≤ m)
    (h𝒢int : (𝒢 : Set (Finset (Fin n))).Intersecting)
    {i c : Fin n} (hiP : i ∈ finInitialSegment n ℓ) (hcP : c ∈ finInitialSegment n ℓ)
    (hci : c ≠ i)
    (hdeg : ∀ j ∈ Icc 2 m,
      #{Z ∈ upwardClosure 𝒢 | Z ⊆ finInitialSegment n ℓ ∧ i ∈ Z ∧ #Z = j} ≤
        (ℓ - 2).choose (j - 2))
    (hci_mem : ({c, i} : Finset (Fin n)) ∈ upwardClosure 𝒢)
    (j : Fin n) (hjP : j ∈ finInitialSegment n ℓ) (hjc : j ≠ c) :
    ∀ u ∈ Icc 2 m,
      #{Z ∈ upwardClosure 𝒢 | Z ⊆ finInitialSegment n ℓ ∧ j ∈ Z ∧ #Z = u} ≤
        (ℓ - 2).choose (u - 2) := by
  set P := finInitialSegment n ℓ
  have hall_c : ∀ X ∈ 𝒢, c ∈ X :=
    all_mem_pair_of_upwardClosure_mDegree_eq_one hℓ hℓn hm h𝒢sub h𝒢card h𝒢int hiP hcP hci
      hdeg hci_mem
  intro u hu
  have hu2 : 2 ≤ u := (mem_Icc.mp hu).1
  set 𝒜u : Finset (Finset (Fin n)) :=
    (P.powersetCard u).filter fun W ↦ ({c, j} : Finset (Fin n)) ⊆ W
  have hsub : {Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ j ∈ Z ∧ #Z = u} ⊆ 𝒜u := by
    intro Z hZ
    rcases mem_filter.mp hZ with ⟨hZup, hZP, hjZ, hZu⟩
    rcases mem_upwardClosure.mp hZup with ⟨X, hX𝒢, hXZ⟩
    have hcZ : c ∈ Z := hXZ (hall_c X hX𝒢)
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨hZP, hZu⟩,
      insert_subset_iff.mpr ⟨hcZ, singleton_subset_iff.mpr hjZ⟩⟩
  have hsubP : ({c, j} : Finset (Fin n)) ⊆ P :=
    insert_subset_iff.mpr ⟨hcP, singleton_subset_iff.mpr hjP⟩
  have hcard : #𝒜u = (ℓ - 2).choose (u - 2) := by
    rw [Johnson.card_powersetCard_filter_subset hsubP u, card_pair hjc.symm,
      card_finInitialSegment_of_le hℓn, ite_eq_left hu2]
  exact (card_le_card hsub).trans_eq hcard

/-- If `i ∈ [ℓ]` has zero 2-degree in `upwardClosure 𝒢`, no set in `ℱ` containing `i` has prefix
trace in `𝒢` of size `≤ 2`. -/
lemma card_pair_le_zero_of_upwardClosure_mDegree_zero {n ℓ : ℕ} (hℓ2 : 2 ≤ ℓ) (hℓn : ℓ ≤ n)
    {ℱ 𝒢 : Finset (Finset (Fin n))} {i : Fin n} (hi : i ∈ finInitialSegment n ℓ)
    (h0 : #{Z ∈ upwardClosure 𝒢 | Z ⊆ finInitialSegment n ℓ ∧ i ∈ Z ∧ #Z = 2} = 0) :
    #{A ∈ ℱ | A ∩ finInitialSegment n ℓ ∈ 𝒢 ∧ #(A ∩ finInitialSegment n ℓ) ≤ 2 ∧ i ∈ A} = 0 := by
  rw [card_eq_zero, filter_eq_empty_iff]
  intro A _ hcond
  rcases hcond with ⟨hAP𝒢, hle2, hiA⟩
  set P := finInitialSegment n ℓ
  set X := A ∩ P
  have hiX : i ∈ X := mem_inter.mpr ⟨hiA, hi⟩
  have hXP : X ⊆ P := inter_subset_right
  have hXup : X ∈ upwardClosure 𝒢 := subset_upwardClosure 𝒢 hAP𝒢
  have hcard2 : #X = 2 ∨ #X = 1 := by
    have hpos : 0 < #X := card_pos.mpr ⟨i, hiX⟩
    omega
  rcases hcard2 with h2 | h1
  · have hm : X ∈ {Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ i ∈ Z ∧ #Z = 2} :=
      mem_filter.mpr ⟨hXup, hXP, hiX, h2⟩
    rw [card_eq_zero] at h0
    rw [h0] at hm
    exact notMem_empty X hm
  · have hP_card : #P = ℓ := card_finInitialSegment_of_le hℓn
    have hPe : (P.erase i).Nonempty := by
      rw [← card_pos, card_erase_of_mem hi, hP_card]
      omega
    obtain ⟨y, hy⟩ := hPe
    have hyi : y ≠ i := (mem_erase.mp hy).1
    have hyP : y ∈ P := mem_of_mem_erase hy
    set Z : Finset (Fin n) := insert y X
    have hyX : y ∉ X := fun h ↦ by
      have hcard_eq := card_eq_one.mp h1
      obtain ⟨w, hw⟩ := hcard_eq
      rw [hw] at hiX h
      exact hyi ((mem_singleton.mp h).trans (mem_singleton.mp hiX).symm)
    have hZ_mem : Z ∈ {Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ i ∈ Z ∧ #Z = 2} :=
      mem_filter.mpr ⟨mem_upwardClosure_of_subset hXup (subset_insert y X),
        insert_subset_iff.mpr ⟨hyP, hXP⟩, mem_insert_of_mem hiX, by
          rw [card_insert_of_notMem hyX, h1]⟩
    rw [card_eq_zero] at h0
    rw [h0] at hZ_mem
    exact notMem_empty Z hZ_mem

/-- Bound on `{X ∈ 𝒢 | i ∈ X ∧ #X = u}` for `u ≥ 3` from the `upwardClosure 𝒢` `m`-degree
bound. -/
lemma filter_upwardClosure_card_eq_le_choose {n ℓ m u : ℕ}
    {𝒢 : Finset (Finset (Fin n))} (h𝒢sub : ∀ X ∈ 𝒢, X ⊆ finInitialSegment n ℓ)
    (h𝒢card : ∀ X ∈ 𝒢, #X ≤ m) {i : Fin n}
    (hdeg : ∀ j ∈ Icc 2 m,
      #{Z ∈ upwardClosure 𝒢 | Z ⊆ finInitialSegment n ℓ ∧ i ∈ Z ∧ #Z = j} ≤
        (ℓ - 2).choose (j - 2))
    (hu3 : 3 ≤ u) :
    #{X ∈ 𝒢 | i ∈ X ∧ #X = u} ≤ (ℓ - 2).choose (u - 2) := by
  by_cases hum : u ≤ m
  · refine le_trans (card_le_card fun X hX ↦ ?_) (hdeg u (mem_Icc.mpr ⟨by omega, hum⟩))
    rcases mem_filter.mp hX with ⟨hX𝒢, hiX, hXu⟩
    exact mem_filter.mpr ⟨subset_upwardClosure 𝒢 hX𝒢, h𝒢sub X hX𝒢, hiX, hXu⟩
  · have hemp : {X ∈ 𝒢 | i ∈ X ∧ #X = u} = ∅ := by
      rw [filter_eq_empty_iff]
      intro X hX𝒢 ⟨_, hXu⟩
      have := h𝒢card X hX𝒢
      omega
    rw [hemp, card_empty]
    exact Nat.zero_le _

private lemma two_pow_two_mul_add_two_sub_le_ten_pow {k : ℕ} (hk : 54 ≤ k) :
    2 ^ (2 * k + 2 - (k + 1) / 2) ≤ 10 ^ ((k + 1) / 2 - 2) := by
  have hk_step : ∀ t : ℕ, 256 * 8 ^ (25 + t) ≤ 10 ^ (25 + t) := by
    intro t
    induction t with
    | zero =>
      have h8 : 256 * 8 ^ 25 ≤ 10 ^ 25 := by decide
      exact h8
    | succ t ih =>
      calc
        256 * 8 ^ (25 + (t + 1)) = 8 * (256 * 8 ^ (25 + t)) := by
          rw [show 25 + (t + 1) = (25 + t) + 1 by omega, pow_succ]; ring
        _ ≤ 10 * 10 ^ (25 + t) := Nat.mul_le_mul (by omega) ih
        _ = 10 ^ (25 + (t + 1)) := by
          rw [show 25 + (t + 1) = (25 + t) + 1 by omega, pow_succ']
  set m := (k + 1) / 2
  have hm_ge : 27 ≤ m := by omega
  have h1 : 2 ^ (2 * k + 2 - m) ≤ 256 * 8 ^ (m - 2) := by
    have hexp : 2 * k + 2 - m ≤ 2 + 3 * m := by omega
    calc
      2 ^ (2 * k + 2 - m) ≤ 2 ^ (2 + 3 * m) := Nat.pow_le_pow_right (by omega) hexp
      _ = 2 ^ 8 * (2 ^ 3) ^ (m - 2) := by
        rw [← pow_mul, ← pow_add]
        congr 1
        omega
      _ = 256 * 8 ^ (m - 2) := by norm_num
  have h2 : 256 * 8 ^ (m - 2) ≤ 10 ^ (m - 2) := by
    obtain ⟨t, ht⟩ : ∃ t, m - 2 = 25 + t := ⟨m - 27, by omega⟩
    rw [ht]
    exact hk_step t
  exact h1.trans h2

end SharedPrefixHelpers

/-! ### 2. The $(k+2)$-th largest degree bound -/

section AddTwoDegree

/-- **The $(k+2)$-th Largest Degree Bound (Explicit Quantitative Form)**: for `54 ≤ k` and
`12 * k < n`, every `k`-uniform intersecting family `ℱ` on `Fin n` satisfies
`nthLargestDegree ℱ (k + 2) ≤ (n - 2).choose (k - 2)`. -/
theorem degree_add_two_le_of_ge {n k : ℕ} (hk : 54 ≤ k) (hn : 12 * k < n)
    {ℱ : Finset (Finset (Fin n))} (hsz : (ℱ : Set (Finset (Fin n))).Sized k)
    (hint : (ℱ : Set (Finset (Fin n))).Intersecting) :
    nthLargestDegree ℱ (k + 2) ≤ (n - 2).choose (k - 2) := by
  set ℓ := k + 2
  have hℓn : ℓ ≤ n := by omega
  have hℓ2 : 2 ≤ ℓ := by omega
  have hℓ3 : 3 ≤ ℓ := by omega
  have hk2 : 2 ≤ k := by omega
  have hk3 : 3 ≤ k := by omega
  have ht1 : (ℱ : Set (Finset (Fin n))).IsTIntersecting 1 :=
    (Set.isTIntersecting_one_iff.mpr hint)
  obtain ⟨ℱ', hsh, hsz', ht', -, hant, hnth⟩ :=
    exists_isLShifted_and_antitone (t := 1) (ℓ := ℓ) hsz ht1
  rw [Set.isTIntersecting_one_iff] at ht'
  have hnth_le : nthLargestDegree ℱ' ℓ ≤ (n - 2).choose (k - 2) := by
    set P := finInitialSegment n ℓ
    set m := (k + 1) / 2
    have hm_eq : (ℓ - 1) / 2 = m := by omega
    have hm2 : 2 ≤ m := by omega
    have hmk : m ≤ k := by omega
    have h2mℓ : 2 * m < ℓ := by omega
    have hℓ_rep : ℓ ≤ k + (ℓ - 1) / 2 := by omega
    have h4kℓ : 4 * k + ℓ ≤ n := by omega
    set 𝒢 := largeDegreePrefixFamily k ℓ ℱ'
    have h𝒢sub : ∀ X ∈ 𝒢, X ⊆ P := fun X hX ↦ (mem_largeDegreePrefixFamily.mp hX).1
    have h𝒢card : ∀ X ∈ 𝒢, #X ≤ m := fun X hX ↦ by
      have := (mem_largeDegreePrefixFamily.mp hX).2.1
      omega
    have h𝒢int : (𝒢 : Set (Finset (Fin n))).Intersecting :=
      intersecting_largeDegreePrefixFamily h4kℓ hℓ_rep hsh hsz' ht'
    have hX_not : ∀ X ⊆ P, X ∉ 𝒢 →
        prefixSetDegree ℓ ℱ' X ≤ 2 ^ (k - m) * (n - k - 2).choose (k - m) := by
      intro X hXP hXnot
      by_cases hXm : #X ≤ m
      · rw [mem_largeDegreePrefixFamily] at hXnot
        push Not at hXnot
        have hlt := hXnot hXP (by omega)
        rw [hm_eq, show n - k - ℓ + m = n - 2 * k - 2 + m by omega,
          show (k : ℤ) - (ℓ : ℤ) + (m : ℤ) = ((m - 2 : ℕ) : ℤ) by omega, binom_natCast] at hlt
        have hle_choose : (n - 2 * k - 2 + m).choose (m - 2) ≤ (n - k - 2).choose (k - m) := by
          have hd : n - 2 * k - 2 + m ≤ n - k - 2 := by omega
          have hm_le_km : m - 2 ≤ k - m := by omega
          exact (Nat.choose_le_choose (m - 2) hd).trans
            (choose_le_choose_of_two_mul_le hm_le_km (by omega))
        exact hlt.le.trans (Nat.mul_le_mul_left _ hle_choose)
      · have hle := prefixSetDegree_le_choose hℓn hsz' X
        have hchoose_le : (n - k - 2).choose (k - #X) ≤ (n - k - 2).choose (k - m) :=
          choose_le_choose_of_two_mul_le (by omega) (by omega)
        have h1 : (n - k - 2).choose (k - m) ≤ 2 ^ (k - m) * (n - k - 2).choose (k - m) :=
          Nat.le_mul_of_pos_left _ (pow_pos (by omega) _)
        simpa [ℓ] using hle.trans (hchoose_le.trans h1)
    have hB_le : 2 ^ ℓ * (2 ^ (k - m) * (n - k - 2).choose (k - m)) ≤
        (n - k - 2).choose (k - 2) := by
      have hpow_eq : 2 ^ ℓ * 2 ^ (k - m) = 2 ^ (2 * k + 2 - m) := by
        rw [← pow_add]
        congr 1
        omega
      have h10 : 2 ^ (2 * k + 2 - m) ≤ 10 ^ (m - 2) := two_pow_two_mul_add_two_sub_le_ten_pow hk
      have h2 := pow_mul_choose_le_choose_sub_two (M₀ := 10) hk3 hm2 hmk (by omega)
      calc
        2 ^ ℓ * (2 ^ (k - m) * (n - k - 2).choose (k - m))
            = 2 ^ (2 * k + 2 - m) * (n - k - 2).choose (k - m) := by rw [← mul_assoc, hpow_eq]
        _ ≤ 10 ^ (m - 2) * (n - k - 2).choose (k - m) := Nat.mul_le_mul_right _ h10
        _ ≤ (n - k - 2).choose (k - 2) := h2
    have hsub_add : ((n - 2).choose (k - 2) - (n - k - 2).choose (k - 2)) +
        2 ^ ℓ * (2 ^ (k - m) * (n - k - 2).choose (k - m)) ≤ (n - 2).choose (k - 2) := by
      have hle_top : (n - k - 2).choose (k - 2) ≤ (n - 2).choose (k - 2) :=
        Nat.choose_le_choose (k - 2) (by omega)
      omega
    have hfrom_zero : ∀ j ∈ P,
        (∀ u ∈ Icc 2 m,
          #{Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ j ∈ Z ∧ #Z = u} ≤ (ℓ - 2).choose (u - 2)) →
        #{Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ j ∈ Z ∧ #Z = 2} = 0 →
        elemDegree ℱ' j ≤ (n - 2).choose (k - 2) := by
      intro j hjP hdeg_j h0
      set D₁_hi : Finset (Finset (Fin n)) := {A ∈ ℱ' | j ∈ A ∧ A ∩ P ∈ 𝒢 ∧ 3 ≤ #(A ∩ P)}
      set D₂ : Finset (Finset (Fin n)) := {A ∈ ℱ' | j ∈ A ∧ A ∩ P ∉ 𝒢}
      have hpair0 := card_pair_le_zero_of_upwardClosure_mDegree_zero hℓ2 hℓn (ℱ := ℱ') hjP h0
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
          #D₁_hi ≤ ∑ u ∈ Icc 3 k, (ℓ - 2).choose (u - 2) * (n - ℓ).choose (k - u) := by
        rw [hD₁_hi_eq, card_biUnion hdisj_X, sum_biUnion hdisj_u]
        calc
          ∑ u ∈ Icc 3 k, ∑ X ∈ {X ∈ 𝒢 | j ∈ X ∧ #X = u}, #{A ∈ ℱ' | A ∩ P = X}
              ≤ ∑ u ∈ Icc 3 k, ∑ _X ∈ {X ∈ 𝒢 | j ∈ X ∧ #X = u}, (n - ℓ).choose (k - u) := by
                refine sum_le_sum fun u _ ↦ sum_le_sum fun X hX ↦ ?_
                have hXu : #X = u := (mem_filter.mp hX).2.2
                rw [← hXu]
                exact prefixSetDegree_le_choose hℓn hsz' X
          _ = ∑ u ∈ Icc 3 k, #{X ∈ 𝒢 | j ∈ X ∧ #X = u} * (n - ℓ).choose (k - u) := by
                refine sum_congr rfl fun u _ ↦ ?_
                rw [sum_const, smul_eq_mul]
          _ ≤ ∑ u ∈ Icc 3 k, (ℓ - 2).choose (u - 2) * (n - ℓ).choose (k - u) := by
                refine sum_le_sum fun u hu ↦ Nat.mul_le_mul_right _ ?_
                exact filter_upwardClosure_card_eq_le_choose h𝒢sub h𝒢card hdeg_j (mem_Icc.mp hu).1
      have hD₂_sub : D₂ ⊆ (P.powerset.filter (fun X ↦ j ∈ X ∧ X ∉ 𝒢)).biUnion
          (fun X ↦ {A ∈ ℱ' | A ∩ P = X}) := by
        intro A hA
        rcases mem_filter.mp hA with ⟨hAℱ', hjA, hAPnot⟩
        exact mem_biUnion.mpr ⟨A ∩ P, mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
          mem_inter.mpr ⟨hjA, hjP⟩, hAPnot⟩, mem_filter.mpr ⟨hAℱ', rfl⟩⟩
      have hD₂_bound : #D₂ ≤ 2 ^ ℓ * (2 ^ (k - m) * (n - k - 2).choose (k - m)) := by
        calc
          #D₂ ≤ #((P.powerset.filter (fun X ↦ j ∈ X ∧ X ∉ 𝒢)).biUnion
                (fun X ↦ {A ∈ ℱ' | A ∩ P = X})) := card_le_card hD₂_sub
          _ ≤ ∑ X ∈ P.powerset.filter (fun X ↦ j ∈ X ∧ X ∉ 𝒢), #{A ∈ ℱ' | A ∩ P = X} :=
                card_biUnion_le
          _ ≤ ∑ _X ∈ P.powerset.filter (fun X ↦ j ∈ X ∧ X ∉ 𝒢),
                2 ^ (k - m) * (n - k - 2).choose (k - m) := by
                refine sum_le_sum fun X hX ↦ ?_
                rcases mem_filter.mp hX with ⟨hXP, _, hXnot⟩
                exact hX_not X (mem_powerset.mp hXP) hXnot
          _ = #(P.powerset.filter (fun X ↦ j ∈ X ∧ X ∉ 𝒢)) *
                (2 ^ (k - m) * (n - k - 2).choose (k - m)) := by
                rw [sum_const, smul_eq_mul]
          _ ≤ #P.powerset * (2 ^ (k - m) * (n - k - 2).choose (k - m)) :=
                Nat.mul_le_mul_right _ (card_le_card (filter_subset _ _))
          _ = 2 ^ ℓ * (2 ^ (k - m) * (n - k - 2).choose (k - m)) := by
                rw [card_powerset, card_finInitialSegment_of_le hℓn]
      have hsum := sum_binom_prefix_shift_eq hk2 hℓ2 hℓn
      rw [show (n - ℓ).choose (k - 2) = (n - k - 2).choose (k - 2) by rfl] at hsum
      have hdeg_le : elemDegree ℱ' j ≤
          ({A ∈ ℱ' | A ∩ P ∈ 𝒢 ∧ #(A ∩ P) ≤ 2 ∧ j ∈ A}).card + #D₁_hi + #D₂ := by
        rw [elemDegree_def, hpart]
        exact (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
      have hD₁_hi_le_sub : #D₁_hi ≤ (n - 2).choose (k - 2) - (n - k - 2).choose (k - 2) := by
        omega
      calc
        elemDegree ℱ' j
            ≤ ({A ∈ ℱ' | A ∩ P ∈ 𝒢 ∧ #(A ∩ P) ≤ 2 ∧ j ∈ A}).card + #D₁_hi + #D₂ := hdeg_le
        _ ≤ 0 + ((n - 2).choose (k - 2) - (n - k - 2).choose (k - 2)) +
              2 ^ ℓ * (2 ^ (k - m) * (n - k - 2).choose (k - m)) := by
              rw [hpair0]
              exact Nat.add_le_add (Nat.add_le_add_left hD₁_hi_le_sub 0) hD₂_bound
        _ ≤ (n - 2).choose (k - 2) := by omega
    obtain ⟨i, hiP, hi_mdeg⟩ :=
      prefix_upwardClosure_mDegree_le (n := n) (ℓ := ℓ) (m := m) h2mℓ hℓn h𝒢sub h𝒢int
    have hi_deg : ∀ u ∈ Icc 2 m,
        #{Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ i ∈ Z ∧ #Z = u} ≤ (ℓ - 2).choose (u - 2) := by
      intro u hu
      have h2u : 2 ≤ u := (mem_Icc.mp hu).1
      have hum : u ≤ m := (mem_Icc.mp hu).2
      have hres := hi_mdeg u hum
      have hcast : (u : ℤ) - 2 = (u : ℤ) - ((2 : ℕ) : ℤ) := rfl
      rwa [hcast, binom_sub_nat_of_le h2u] at hres
    have hpair_le : #{Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ i ∈ Z ∧ #Z = 2} ≤ 1 :=
      pair_mem_upwardClosure_mDegree_eq_one_pair_bound hm2 hi_deg
    have hnth_ant : nthLargestDegree ℱ' ℓ = elemDegree ℱ' ⟨ℓ - 1, by omega⟩ :=
      nthLargestDegree_eq_of_antitone hant (by omega : 1 ≤ ℓ) hℓn
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hpair_le with h0 | h1
    · have hle_i := hfrom_zero i hiP hi_deg h0
      rw [hnth_ant]
      have hlast_le_i : elemDegree ℱ' ⟨ℓ - 1, by omega⟩ ≤ elemDegree ℱ' i :=
        hant (Nat.le_sub_one_of_lt (mem_finInitialSegment.mp hiP))
      exact hlast_le_i.trans hle_i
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
      by_cases hex_zero : ∃ j ∈ P, j ≠ c ∧
          #{Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ j ∈ Z ∧ #Z = 2} = 0
      · obtain ⟨j, hjP, hjc, hj0⟩ := hex_zero
        have hj_deg := all_prefix_not_single_element_deg_bound hℓ3 hℓn hm2 h𝒢sub h𝒢card
          h𝒢int hiP hcP hci hi_deg hW₀up j hjP hjc
        have hle_j := hfrom_zero j hjP hj_deg hj0
        rw [hnth_ant]
        exact (hant (Nat.le_sub_one_of_lt (mem_finInitialSegment.mp hjP))).trans hle_j
      · push Not at hex_zero
        have hall_c : ∀ A ∈ ℱ', c ∈ A := by
          intro A hA
          by_contra hcA
          have hP_card : #P = ℓ := card_finInitialSegment_of_le hℓn
          have hsub_ne : ∃ j ∈ P, j ≠ c ∧ j ∉ A := by
            by_contra hnot
            push Not at hnot
            have hsub_erase : P.erase c ⊆ A := fun x hx ↦
              hnot x (mem_of_mem_erase hx) (mem_erase.mp hx).1
            have hc1 : ℓ - 1 ≤ k := by
              have hcard := card_le_card hsub_erase
              rw [card_erase_of_mem hcP, hP_card, hsz' hA] at hcard
              exact hcard
            omega
          obtain ⟨j, hjP, hjc, hjA⟩ := hsub_ne
          have hj_pos : 0 < #{Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ j ∈ Z ∧ #Z = 2} :=
            Nat.pos_of_ne_zero (hex_zero j hjP hjc)
          have hj_deg := all_prefix_not_single_element_deg_bound hℓ3 hℓn hm2 h𝒢sub h𝒢card
            h𝒢int hiP hcP hci hi_deg hW₀up j hjP hjc
          have hj_le1 : #{Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ j ∈ Z ∧ #Z = 2} ≤ 1 :=
            pair_mem_upwardClosure_mDegree_eq_one_pair_bound hm2 hj_deg
          have hj1 : #{Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ j ∈ Z ∧ #Z = 2} = 1 := by omega
          obtain ⟨Z₀, hZ₀⟩ := card_eq_one.mp hj1
          have hZ₀_mem : Z₀ ∈ {Z ∈ upwardClosure 𝒢 | Z ⊆ P ∧ j ∈ Z ∧ #Z = 2} :=
            hZ₀ ▸ mem_singleton_self Z₀
          rcases mem_filter.mp hZ₀_mem with ⟨hZ₀up, hZ₀P, hjZ₀, hZ₀2⟩
          rcases mem_upwardClosure.mp hZ₀up with ⟨X, hX𝒢, hXZ₀⟩
          have hallX := all_mem_pair_of_upwardClosure_mDegree_eq_one hℓ3 hℓn hm2 h𝒢sub h𝒢card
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
          subst hZ₀_eq
          have hX_sub : X = {c} ∨ X = {c, j} := by
            have hXne : X.Nonempty := ⟨c, hallX⟩
            have hXcard : #X ≤ 2 := (card_le_card hXZ₀).trans (by rw [card_pair hjc.symm])
            by_cases h2 : #X = 2
            · exact Or.inr (eq_of_subset_of_card_le hXZ₀ (by rw [card_pair hjc.symm, h2]))
            · have hX1 : #X = 1 := by
                have := card_pos.mpr hXne
                omega
              obtain ⟨w, hw⟩ := card_eq_one.mp hX1
              rw [hw] at hallX
              rw [← mem_singleton.mp hallX] at hw
              exact Or.inl hw
          have hB_ex : ∃ B ∈ ℱ', B ∩ P = {c} ∨ B ∩ P = {c, j} := by
            have hdeg_pos : 0 < prefixSetDegree ℓ ℱ' X := by
              have hXdeg := (mem_largeDegreePrefixFamily.mp hX𝒢).2.2
              have hpos : 0 < 2 ^ (k - (ℓ - 1) / 2) *
                  binom (n - k - ℓ + (ℓ - 1) / 2)
                    ((k : ℤ) - (ℓ : ℤ) + (((ℓ - 1) / 2 : ℕ) : ℤ)) := by
                rw [hm_eq, show n - k - ℓ + m = n - 2 * k - 2 + m by omega,
                  show (k : ℤ) - (ℓ : ℤ) + (m : ℤ) = ((m - 2 : ℕ) : ℤ) by omega, binom_natCast]
                exact Nat.mul_pos (pow_pos (by omega) _) (Nat.choose_pos (by omega))
              exact lt_of_lt_of_le hpos hXdeg
            obtain ⟨B, hBℱ', hBP⟩ := mem_prefixTrace.mp
              (prefixSetDegree_pos_iff_mem_prefixTrace.mp hdeg_pos)
            exact ⟨B, hBℱ', hX_sub.imp (fun h ↦ hBP.trans h) (fun h ↦ hBP.trans h)⟩
          obtain ⟨B, hBℱ', hB_inter⟩ := hB_ex
          set T : Finset (Fin n) := (P.erase c).erase j
          have hjPe : j ∈ P.erase c := mem_erase.mpr ⟨hjc, hjP⟩
          have hT_card : #T = k := by
            rw [card_erase_of_mem hjPe, card_erase_of_mem hcP, hP_card]
            omega
          have hAT : A ∩ P ⊆ T := by
            intro x hx
            rcases mem_inter.mp hx with ⟨hxA, hxP⟩
            exact mem_erase.mpr ⟨fun h ↦ hjA (h ▸ hxA), mem_erase.mpr ⟨fun h ↦ hcA (h ▸ hxA), hxP⟩⟩
          have hT_mem : T ∈ ℱ' :=
            exists_shift_sdiff_subset_of_isLShifted hsh hsz' hA
              ((erase_subset _ _).trans (erase_subset _ _)) hT_card hAT
          refine ht' hT_mem hBℱ' (disjoint_left.mpr fun x hxT hxB ↦ ?_)
          have hxP : x ∈ P := (erase_subset _ _ (erase_subset _ _ hxT))
          have hxc : x ≠ c := (mem_erase.mp (mem_erase.mp hxT).2).1
          have hxj : x ≠ j := (mem_erase.mp hxT).1
          have hxBP : x ∈ B ∩ P := mem_inter.mpr ⟨hxB, hxP⟩
          rcases hB_inter with hBc | hBcj
          · rw [hBc, mem_singleton] at hxBP
            exact hxc hxBP
          · rw [hBcj, mem_insert, mem_singleton] at hxBP
            rcases hxBP with rfl | rfl
            · exact hxc rfl
            · exact hxj rfl
        have hi_deg_star : elemDegree ℱ' i ≤ (n - 2).choose (k - 2) := by
          rw [elemDegree_def]
          have hsub_star : {A ∈ ℱ' | i ∈ A} ⊆
              ((univ : Finset (Fin n)).powersetCard k).filter ({c, i} ⊆ ·) := by
            intro A hA
            rcases mem_filter.mp hA with ⟨hAℱ', hiA⟩
            exact mem_filter.mpr ⟨mem_powersetCard_univ.mpr (hsz' hAℱ'),
              insert_subset_iff.mpr ⟨hall_c A hAℱ', singleton_subset_iff.mpr hiA⟩⟩
          exact (card_le_card hsub_star).trans_eq <| by
            rw [Johnson.card_powersetCard_filter_subset (subset_univ {c, i}) k,
              card_pair hci, card_univ, Fintype.card_fin, ite_eq_left hk2]
        rw [hnth_ant]
        exact (hant (Nat.le_sub_one_of_lt (mem_finInitialSegment.mp hiP))).trans hi_deg_star
  exact hnth.trans hnth_le

/-- **The $(k+2)$-th Largest Degree Bound (`binom` Form, )**: there exists
an absolute threshold $K_0 \in \mathbb{N}$ such that for every $k \ge K_0$ and $n > 12k$, any
$k$-uniform intersecting family $\mathcal{F}$ on `Fin n` satisfies
`nthLargestDegree ℱ (k + 2) ≤ binom (n - 2) ((k : ℤ) - 2)`. -/
theorem exists_threshold_degree_add_two_le :
    ∃ K₀ : ℕ, ∀ ⦃k n : ℕ⦄, K₀ ≤ k → 12 * k < n →
      ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
        (ℱ : Set (Finset (Fin n))).Sized k →
        (ℱ : Set (Finset (Fin n))).Intersecting →
        nthLargestDegree ℱ (k + 2) ≤ binom (n - 2) ((k : ℤ) - 2) := by
  refine ⟨54, fun k n hk hn ℱ hsz hint ↦ ?_⟩
  have h2 : (k : ℤ) - 2 = (k : ℤ) - ((2 : ℕ) : ℤ) := rfl
  rw [h2, binom_sub_nat_of_le (by omega : 2 ≤ k)]
  exact degree_add_two_le_of_ge hk hn hsz hint

/-- **The $(k+2)$-th Largest Degree Bound (`Nat.choose` Form)**: there exists $K_0 \in \mathbb{N}$
such that for every $k \ge K_0$ and $n > 12k$, any $k$-uniform intersecting family $\mathcal{F}$ on
`Fin n` satisfies `nthLargestDegree ℱ (k + 2) ≤ (n - 2).choose (k - 2)`. -/
theorem exists_threshold_degree_add_two_le_choose :
    ∃ K₀ : ℕ, ∀ ⦃k n : ℕ⦄, K₀ ≤ k → 12 * k < n →
      ∀ ⦃ℱ : Finset (Finset (Fin n))⦄,
        (ℱ : Set (Finset (Fin n))).Sized k →
        (ℱ : Set (Finset (Fin n))).Intersecting →
        nthLargestDegree ℱ (k + 2) ≤ (n - 2).choose (k - 2) :=
  ⟨54, fun _ _ hk hn _ hsz hint ↦ degree_add_two_le_of_ge hk hn hsz hint⟩

/-- **Sharpness of the $(k+2)$-th Largest Degree Bound**: for `2 ≤ k` and `k + 2 ≤ n`,
`oneStarFamily n k x₀` attains
`nthLargestDegree (oneStarFamily n k x₀) (k + 2) = (n - 2).choose (k - 2)`. -/
theorem nthLargestDegree_oneStarFamily_add_two {n k : ℕ} (hk : 2 ≤ k) (hn : k + 2 ≤ n)
    (x₀ : Fin n) :
    nthLargestDegree (oneStarFamily n k x₀) (k + 2) = (n - 2).choose (k - 2) :=
  nthLargestDegree_oneStarFamily_of_mem_Icc hk (by omega) hn x₀

end AddTwoDegree

end Papers.arxiv_2602_01692
