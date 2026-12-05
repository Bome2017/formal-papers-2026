module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Azenhas, "The inverse reduction map of
   a symplectic column by decreasing the rank by one", arXiv:2607.25976,
   https://arxiv.org/abs/2607.25976. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Young.ReductionComposition

/-!
# Symplectic Columns, Reduction Map, and Combinatorial R-Matrices

This module formalizes single-column King symplectic tableaux, Watanabe's removal and reduction
maps, Nakayashiki–Yamada single-column combinatorial $R$-matrices, and the inductive decomposition
of single-column symplectic reduction on canonical `TauCeti.BoundedSSYT` and `SymplecticTableau`
carriers under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_25976

open Finset
open SymplecticTableau
open TauCeti (BoundedSSYT)
open YoungDiagram (vertical)

private theorem redColLen_eq_card {n l : ℕ} (T : BoundedSSYT (2 * n) (vertical l)) :
    redColLen T = (redFinset (toColFinset T)).card := by
  rw [← card_toColFinset (redCol T), toColFinset_redCol]

private theorem sigma_col_eq_of_toColFinset_eq {m t₁ t₂ : ℕ}
    {A : BoundedSSYT m (vertical t₁)} {B : BoundedSSYT m (vertical t₂)}
    (h : toColFinset A = toColFinset B) :
    (⟨t₁, A⟩ : Σ t, BoundedSSYT m (vertical t)) = ⟨t₂, B⟩ := by
  have ht : t₁ = t₂ := by rw [← card_toColFinset A, h, card_toColFinset B]
  subst ht
  congr 1
  exact toColFinset_injective m t₁ h

private theorem toColFinset_eq_of_sigma_eq {m t₁ t₂ : ℕ}
    {A : BoundedSSYT m (vertical t₁)} {B : BoundedSSYT m (vertical t₂)}
    (h : (⟨t₁, A⟩ : Σ t, BoundedSSYT m (vertical t)) = ⟨t₂, B⟩) :
    toColFinset A = toColFinset B := by
  rcases Sigma.ext_iff.mp h with ⟨ht, he⟩
  dsimp only at ht he
  subst ht
  exact congrArg toColFinset (eq_of_heq he)

private theorem paritySwap_of_even {x : ℕ} (hx : Even x) : paritySwap x = x + 1 := by
  rw [paritySwap_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))]

private theorem paritySwap_of_odd {x : ℕ} (hx : ¬ Even x) : paritySwap x = x - 1 := by
  rw [paritySwap_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx h))]

private theorem eq_of_perm_pairwise_gt {xs ys : List ℕ} (hp : xs.Perm ys)
    (hx : xs.Pairwise (· > ·)) (hy : ys.Pairwise (· > ·)) : xs = ys := by
  induction xs generalizing ys with
  | nil => exact hp.nil_eq
  | cons x xs ih =>
    rcases ys with _ | ⟨y, ys⟩
    · exact absurd hp.symm (by simp)
    · have hxy : x = y := by
        rcases List.mem_cons.mp (hp.subset List.mem_cons_self) with rfl | hxs
        · rfl
        · rcases List.mem_cons.mp (hp.symm.subset List.mem_cons_self) with h1 | hys
          · exact h1.symm
          · exact absurd (((List.pairwise_cons.mp hx).1 y hys).trans
              ((List.pairwise_cons.mp hy).1 x hxs)) (lt_irrefl y)
      subst hxy
      exact congrArg (x :: ·) (ih ((List.perm_cons x).mp hp)
        (List.pairwise_cons.mp hx).2 (List.pairwise_cons.mp hy).2)

private theorem toColList_reverse_eq_sort_ge {m l : ℕ} (G : BoundedSSYT m (vertical l)) :
    (toColList G).reverse = (toColFinset G).sort (· ≥ ·) := by
  rw [toColList_eq_sort]
  have hpw1 : ((toColFinset G).sort (· ≤ ·)).reverse.Pairwise (· > ·) := by
    rw [List.pairwise_reverse]
    exact (((toColFinset G).pairwise_sort (· ≤ ·)).and
      ((toColFinset G).sort_nodup (· ≤ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2
  have hpw2 : ((toColFinset G).sort (· ≥ ·)).Pairwise (· > ·) :=
    (((toColFinset G).pairwise_sort (· ≥ ·)).and
      ((toColFinset G).sort_nodup (· ≥ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2.symm
  have hperm : ((toColFinset G).sort (· ≤ ·)).reverse.Perm ((toColFinset G).sort (· ≥ ·)) := by
    refine List.perm_of_nodup_nodup_toFinset_eq hpw1.nodup ((toColFinset G).sort_nodup _) ?_
    ext z; simp
  exact eq_of_perm_pairwise_gt hperm hpw1 hpw2

private theorem toColFinset_filter_lt_eq_image {m l i : ℕ}
    (G : BoundedSSYT m (vertical l)) (hi : i < l) :
    (toColFinset G).filter (· < G.1 i 0) = (Finset.range i).image (fun j ↦ G.1 j 0) := by
  ext z
  simp only [mem_filter, mem_image, mem_range, mem_toColFinset]
  constructor
  · rintro ⟨⟨j, hj, rfl⟩, hlt⟩
    have hji : j < i := by
      by_contra! hij
      rcases eq_or_lt_of_le hij with rfl | hgt
      · exact lt_irrefl _ hlt
      · exact absurd (G.strictMono_colZero hgt hj) (not_lt.mpr hlt.le)
    exact ⟨j, hji, rfl⟩
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, hj.trans hi, rfl⟩, G.strictMono_colZero hj hi⟩

private theorem card_toColFinset_filter_lt {m l i : ℕ}
    (G : BoundedSSYT m (vertical l)) (hi : i < l) :
    ((toColFinset G).filter (· < G.1 i 0)).card = i := by
  rw [toColFinset_filter_lt_eq_image G hi, card_image_of_injOn, card_range]
  intro a ha b hb hab
  rw [coe_range, Set.mem_Iio] at ha hb
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact (G.strictMono_colZero hlt (hb.trans hi)).ne hab
  · exact (G.strictMono_colZero hgt (ha.trans hi)).ne hab.symm

/-! ### King Symplectic Tableaux and Symplectic Columns -/

/-- The 1-indexed parity-swapping involution sends odd integers `x` to `x + 1`. -/
theorem paritySwapInt_spec_odd {x : ℤ} (hx : ¬ Even x) : paritySwapInt x = x + 1 := by
  rw [paritySwapInt_def, ite_eq_right_iff.mpr (fun h ↦ False.elim (hx h))]

/-- The 1-indexed parity-swapping involution sends even integers `x` to `x - 1`. -/
theorem paritySwapInt_spec_even {x : ℤ} (hx : Even x) : paritySwapInt x = x - 1 := by
  rw [paritySwapInt_def, ite_eq_left_iff.mpr (fun h ↦ False.elim (h hx))]

/-- The 1-indexed parity-swapping involution on `ℤ` is involutive and intertwines with
0-indexed `SymplecticTableau.paritySwap` via `+ 1`. -/
theorem paritySwapInt_involution :
    Function.Involutive paritySwapInt ∧
      ∀ x : ℕ, (paritySwap x : ℤ) + 1 = paritySwapInt ((x : ℤ) + 1) :=
  ⟨paritySwapInt_involutive, coe_paritySwap_add_one⟩

/-- A bounded semistandard Young tableau over `2 * n` is King symplectic if and only if its
1-indexed column-0 entries satisfy `G(k, 1) ≥ 2k - 1` for every `1 ≤ k ≤ μ.colLen 0`. -/
theorem isSymplectic_oneIndexed_iff {n : ℕ} {μ : YoungDiagram} (T : BoundedSSYT (2 * n) μ) :
    IsSymplectic T ↔ ∀ k, 1 ≤ k → k ≤ μ.colLen 0 → 2 * k - 1 ≤ T.1 (k - 1) 0 + 1 :=
  isSymplectic_iff_oneIndexed T

/-- Nonemptiness of the set of symplectic tableaux of shape `μ` over `2 * n` implies
`μ.colLen 0 ≤ n`. -/
theorem prop_symplectic1_1 {n : ℕ} {μ : YoungDiagram}
    (hne : Nonempty {G : BoundedSSYT (2 * n) μ // IsSymplectic G}) :
    μ.colLen 0 ≤ n :=
  hne.elim fun G ↦ colLen_le_of_isSymplectic G.2

/-- A nonempty symplectic single-column tableau of height `t` satisfies `t ≤ n` and
`t ≤ ⌊(a_t + 1) / 2⌋` in 1-indexed notation. -/
theorem prop_symplectic1_2 {n t : ℕ} (ht : 0 < t)
    {G : BoundedSSYT (2 * n) (vertical t)} (hG : IsSymplectic G) :
    t ≤ n ∧ t ≤ (G.1 (t - 1) 0 + 1 + 1) / 2 :=
  two_mul_pred_le_last_of_isSymplectic ht hG

/-- Every non-symplectic bounded tableau over `2 * n` has a unique minimal 1-indexed violating
row `k ∈ [2, 2n]` with `G(k, 1) < 2k - 1` and `G(j, 1) ≥ 2j - 1` for `1 ≤ j < k`. -/
theorem prop_symplectic1_3 {n : ℕ} {μ : YoungDiagram} (G : BoundedSSYT (2 * n) μ)
    (hnot : ¬ IsSymplectic G) :
    ∃! k, 2 ≤ k ∧ k ≤ 2 * n ∧ k ≤ μ.colLen 0 ∧
      G.1 (k - 1) 0 + 1 < 2 * k - 1 ∧
      (∀ j, 1 ≤ j → j < k → 2 * j - 1 ≤ G.1 (j - 1) 0 + 1) := by
  obtain ⟨i, ⟨hi1, hi2, hviol, hprev⟩, huniq⟩ := existsUnique_min_not_isSymplectic G hnot
  obtain ⟨hi_lt, _, _⟩ := minViolation_eq G hi1 hi2 hviol (hprev (i - 1) (by omega))
  refine ⟨i + 1, ⟨by omega, by omega, by omega, ?_, fun j hj1 hjk ↦ ?_⟩, ?_⟩
  · simp only [Nat.add_sub_cancel]; omega
  · have hpr := hprev (j - 1) (by omega); omega
  · rintro k ⟨hk2, _, hklen, hkviol, hkprev⟩
    have heq : k - 1 = i := huniq (k - 1) ⟨by omega, by omega, by omega, fun r hr ↦ ?_⟩
    · omega
    · have hkr := hkprev (r + 1) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at hkr
      omega

/-- At the minimal 1-indexed violating row `k` of a non-symplectic tableau, the preceding and
violating entries equal `2k - 3` and `2k - 2` respectively. -/
theorem prop_symplectic1_3_eq {n : ℕ} {μ : YoungDiagram} (G : BoundedSSYT (2 * n) μ)
    {k : ℕ} (hk2 : 2 ≤ k) (hklen : k ≤ μ.colLen 0)
    (hviol : G.1 (k - 1) 0 + 1 < 2 * k - 1)
    (hprev : ∀ j, 1 ≤ j → j < k → 2 * j - 1 ≤ G.1 (j - 1) 0 + 1) :
    G.1 (k - 2) 0 + 1 = 2 * k - 3 ∧ G.1 (k - 1) 0 + 1 = 2 * k - 2 := by
  have hp := hprev (k - 1) (by omega) (by omega)
  have hprev' : 2 * (k - 1 - 1) ≤ G.1 (k - 1 - 1) 0 := by
    rw [show k - 1 - 1 = k - 2 by omega] at *; omega
  obtain ⟨_, h1, h2⟩ := minViolation_eq G (i := k - 1) (by omega) (by omega) (by omega) hprev'
  rw [show k - 1 - 1 = k - 2 by omega] at h1
  omega

/-- If no two adjacent entries in column 0 form a consecutive parity pair `(x, paritySwap x)`
with `x < paritySwap x`, then the tableau is King symplectic. -/
theorem prop_symplectic1_4 {n : ℕ} {μ : YoungDiagram} (G : BoundedSSYT (2 * n) μ)
    (h : ∀ i, i + 1 < μ.colLen 0 →
      ¬ (G.1 i 0 < paritySwap (G.1 i 0) ∧ G.1 (i + 1) 0 = paritySwap (G.1 i 0))) :
    IsSymplectic G := by
  refine isSymplectic_of_no_consecutive_parityPair G fun i hi ⟨hev, hsucc⟩ ↦ ?_
  have hps : paritySwap (G.1 i 0) = G.1 i 0 + 1 := paritySwap_of_even hev
  exact h i hi ⟨by omega, hsucc.trans hps.symm⟩

/-- Every height-1 column tableau is symplectic, and a height-2 column tableau is symplectic
if and only if it is not `(0, 1)`. -/
theorem prop_symplectic1_5 (n : ℕ) :
    (∀ G : BoundedSSYT (2 * n) (vertical 1), IsSymplectic G) ∧
    (∀ G : BoundedSSYT (2 * n) (vertical 2),
      IsSymplectic G ↔ ¬ (G.1 0 0 = 0 ∧ G.1 1 0 = 1)) :=
  ⟨isSymplectic_vertical_one, isSymplectic_vertical_two_iff⟩

/-- For `t ≤ n`, the set of symplectic columns of height `t` over `2 * n` is nonempty,
witnessed explicitly by the odd-indexed `2 * i` (1-indexed `2i + 1`) and even-indexed
`2 * i + 1` (1-indexed `2i + 2`) columns. -/
theorem cor_symplecticcolumn_a {n t : ℕ} (ht : t ≤ n) :
    Nonempty {G : BoundedSSYT (2 * n) (vertical t) // IsSymplectic G} ∧
    (∃ G : BoundedSSYT (2 * n) (vertical t), IsSymplectic G ∧ ∀ i < t, G.1 i 0 = 2 * i) ∧
    (∃ H : BoundedSSYT (2 * n) (vertical t),
      IsSymplectic H ∧ ∀ i < t, H.1 i 0 = 2 * i + 1) := by
  have hle : (vertical t).colLen 0 ≤ n := by simpa using ht
  refine ⟨nonempty_symplectic_iff.mpr hle,
    ⟨canonicalEvenSymplectic n (vertical t) hle,
      isSymplectic_canonicalEvenSymplectic n (vertical t) hle, fun i hi ↦ ?_⟩,
    ⟨canonicalOddSymplecticCol n t ht, isSymplectic_canonicalOddSymplecticCol n t ht,
      fun i hi ↦ ?_⟩⟩
  · rw [canonicalEvenSymplectic_apply,
      ite_eq_left_iff.mpr (fun h ↦ False.elim (h (YoungDiagram.mem_vertical.mpr ⟨hi, rfl⟩)))]
  · rw [canonicalOddSymplecticCol_apply, ite_eq_left_iff.mpr (fun h ↦ False.elim (h ⟨hi, rfl⟩))]

/-- A Young diagram admits a King symplectic tableau over `2 * n` if and only if its first
column has length at most `n`. -/
theorem cor_symplecticcolumn_b (n : ℕ) (μ : YoungDiagram) :
    Nonempty {G : BoundedSSYT (2 * n) μ // IsSymplectic G} ↔ μ.colLen 0 ≤ n :=
  nonempty_symplectic_iff

/-- Removing any subset of entries of cardinality `t₀` from a symplectic column of height `t`
leaves both the remaining height-`(t - t₀)` column and the suppressed height-`t₀` column
symplectic. -/
theorem cor_symplecticcolumn_c {n t t₀ : ℕ} {G : BoundedSSYT (2 * n) (vertical t)}
    (hG : IsSymplectic G) {s : Finset ℕ} (hs : s ⊆ toColFinset G) (hc : s.card = t₀) :
    IsSymplectic (ofColFinset (toColFinset G \ s)
      (sdiff_subset.trans (toColFinset_subset_range G))
      (by rw [card_sdiff_of_subset hs, card_toColFinset, hc] :
        (toColFinset G \ s).card = t - t₀)) ∧
    IsSymplectic (ofColFinset s (hs.trans (toColFinset_subset_range G)) hc) :=
  ⟨isSymplectic_of_subCol hG sdiff_subset _, isSymplectic_of_subCol hG hs hc⟩

/-- A bounded tableau over `2 * n` is King symplectic if and only if its first column is
symplectic. -/
theorem cor_symplecticcolumn_d {n : ℕ} {μ : YoungDiagram} (G : BoundedSSYT (2 * n) μ) :
    IsSymplectic G ↔ IsSymplectic G.firstCol :=
  isSymplectic_iff_firstCol G

/-! ### Removal Subword and Reduction Map -/

/-- Recursive formula for `remFinset` matching Watanabe's top-down removal recursion:
empty when `s.card ≤ 1`, and for `2 ≤ s.card` determined by the top two elements `x > y`
of `s` and the remaining subset `u = (s.erase x).erase y`. -/
theorem remFinset_recursion_eq (s : Finset ℕ) :
    (s.card ≤ 1 → remFinset s = ∅) ∧
    (∀ h2 : 2 ≤ s.card,
      let hs : s.Nonempty := card_pos.mp (by omega)
      let x := s.max' hs
      let s' := s.erase x
      let hs' : s'.Nonempty := card_pos.mp (by rw [card_erase_of_mem (max'_mem s hs)]; omega)
      let y := s'.max' hs'
      let u := s'.erase y
      remFinset s =
        if ¬ Even x ∧ y + 1 = x ∧ x < 2 * (u.card + 1) - (remFinset u).card then
          insert y (insert x (remFinset u))
        else
          remFinset s') := by
  constructor
  · intro hle
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · rw [card_eq_zero.mp h0, remFinset_def, sort_empty, remRevList_nil]
    · obtain ⟨x, rfl⟩ := card_eq_one.mp h1
      rw [remFinset_def, sort_singleton, remRevList_singleton]
  · intro h2 hs x s' hs' y u
    have hx_mem : x ∈ s := max'_mem s hs
    have hy_mem : y ∈ s' := max'_mem s' hs'
    have hs'_lt : ∀ z ∈ s', z < x := fun z hz ↦
      lt_of_le_of_ne (le_max' s z (mem_of_mem_erase hz)) (mem_erase.mp hz).1
    have hu_lt : ∀ z ∈ u, z < y := fun z hz ↦
      lt_of_le_of_ne (le_max' s' z (mem_of_mem_erase hz)) (mem_erase.mp hz).1
    by_cases hx_ev : Even x
    · rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (h.1 hx_ev)), ← insert_erase hx_mem]
      exact remFinset_insert_gt_even hs'_lt hx_ev
    · by_cases hyx : y + 1 = x
      · have hs'eq : insert y u = s' := insert_erase hy_mem
        have hseq : insert x (insert y u) = s := by
          rw [hs'eq]; exact insert_erase hx_mem
        have hrem_s' : remFinset s' = remFinset u := by
          rw [← hs'eq]
          exact remFinset_insert_gt_even hu_lt (by rw [Nat.even_iff] at hx_ev ⊢; omega)
        conv_lhs => rw [← hseq]
        rw [remFinset_insert_pair hu_lt hx_ev hyx, hrem_s']
        simp only [hx_ev, hyx, not_false_eq_true, true_and]
      · have hpred : x - 1 ∉ s' := fun hm ↦ by
          have hle := le_max' s' (x - 1) hm
          have hlt := hs'_lt y hy_mem
          omega
        rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hyx h.2.1)), ← insert_erase hx_mem]
        exact remFinset_insert_gt_not_pred hs'_lt hpred

/-- The removal set `remCol G` coincides with `remFinset (toColFinset G)`. -/
theorem remCol_eq {n l : ℕ} (G : BoundedSSYT (2 * n) (vertical l)) :
    remCol G = remFinset (toColFinset G) :=
  remCol_def G

/-- The reduced column `redCol G` has entry set `toColFinset G \ remCol G` and height
`l - (remCol G).card`. -/
theorem redCol_toColFinset_sdiff {n l : ℕ} (G : BoundedSSYT (2 * n) (vertical l)) :
    toColFinset (redCol G) = toColFinset G \ remCol G ∧ redColLen G = l - (remCol G).card := by
  rw [toColFinset_redCol, redFinset_def, remCol_eq, redColLen_eq_card, card_redFinset,
    card_toColFinset]
  exact ⟨rfl, rfl⟩

/-- Unremoved suffix truncation: if no entry from row `i` onward lies in `remCol G`, then
`remCol G` equals `remFinset` of the prefix of entries strictly below `G.1 i 0`. -/
theorem prop_rem_1 {n l i : ℕ} (G : BoundedSSYT (2 * n) (vertical l)) (hi : i < l)
    (hnot : ∀ j, i ≤ j → j < l → G.1 j 0 ∉ remCol G) :
    remCol G = remFinset ((toColFinset G).filter (· < G.1 i 0)) := by
  rw [remCol_eq]
  refine remFinset_eq_prefix_of_forall_notMem fun z hz hle ↦ ?_
  obtain ⟨j, hj, rfl⟩ := (mem_toColFinset G).mp hz
  have hij : i ≤ j := by
    by_contra! hji
    exact absurd (G.strictMono_colZero hji hi) (not_lt.mpr hle)
  rw [← remCol_eq]
  exact hnot j hij hj

/-- Index-wise characterization of membership in `remCol G` along column 0. -/
theorem prop_rem_2 {n l i : ℕ} (G : BoundedSSYT (2 * n) (vertical l)) (hi : i < l) :
    G.1 i 0 ∈ remCol G ↔
      (Even (G.1 i 0) ∧ ∃ _ : i + 1 < l, G.1 (i + 1) 0 = G.1 i 0 + 1 ∧
        G.1 i 0 + 1 <
          2 * (i + 1) - (remFinset ((toColFinset G).filter (· < G.1 i 0))).card) ∨
      (¬ Even (G.1 i 0) ∧ 0 < i ∧ G.1 i 0 = G.1 (i - 1) 0 + 1 ∧
        G.1 i 0 <
          2 * i - (remFinset ((toColFinset G).filter (· < G.1 (i - 1) 0))).card) := by
  let xs := (toColList G).reverse
  have hxs_eq : xs = (toColFinset G).sort (· ≥ ·) := toColList_reverse_eq_sort_ge G
  have hpw : xs.Pairwise (· > ·) := by
    rw [hxs_eq]
    exact (((toColFinset G).pairwise_sort (· ≥ ·)).and
      ((toColFinset G).sort_nodup (· ≥ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2.symm
  have hlen : xs.length = l := by simp [xs, length_toColList]
  obtain ⟨k, hk_eq⟩ : ∃ k, k = l - 1 - i := ⟨_, rfl⟩
  have hk : k < xs.length := by rw [hlen, hk_eq]; omega
  have hxs_sub : xs.length - k - 1 = i := by rw [hlen, hk_eq]; omega
  have hxs_sub' : xs.length - k = i + 1 := by rw [hlen, hk_eq]; omega
  have hk1_lt_iff : k + 1 < xs.length ↔ 0 < i := by rw [hlen, hk_eq]; omega
  have hk_pos_iff : 0 < k ↔ i + 1 < l := by rw [hk_eq]; omega
  have hk1_eq : k + 1 = l - i := by rw [hk_eq]; omega
  have hk2_eq : 0 < i → k + 2 = l - (i - 1) := fun _ ↦ by rw [hk_eq]; omega
  have hk_sub1_eq : i + 1 < l → k - 1 = l - 1 - (i + 1) := fun _ ↦ by rw [hk_eq]; omega
  have hk_add1_eq : 0 < i → k + 1 = l - 1 - (i - 1) := fun _ ↦ by rw [hk_eq]; omega
  have hk_sub1_lt : 0 < k → k - 1 < xs.length := fun _ ↦ by rw [hlen, hk_eq]; omega
  have hlen_list : (toColList G).length = l := length_toColList G
  have hcol? : ∀ j (hj : j < l), (toColList G)[j]? = some (G.1 j 0) := fun j hj ↦ by
    have hj_sort : j < ((toColFinset G).sort (· ≤ ·)).length := by
      rw [Finset.length_sort, card_toColFinset]; exact hj
    rw [toColList_eq_sort, List.getElem?_eq_getElem hj_sort]
    exact congrArg some (by
      have h := orderEmbOfFin_toColFinset G ⟨j, hj⟩
      simpa [Finset.orderEmbOfFin_apply] using h)
  have hget : ∀ j (hj : j < l), xs[l - 1 - j] = G.1 j 0 := fun j hj ↦ by
    have hidx : l - 1 - j < xs.length := by rw [hlen]; omega
    have hidx' : (toColList G).length - 1 - (l - 1 - j) < (toColList G).length := by
      rw [hlen_list]; omega
    have hrev : xs[l - 1 - j] = (toColList G)[(toColList G).length - 1 - (l - 1 - j)] :=
      List.getElem_reverse hidx
    have h1 : (toColList G)[(toColList G).length - 1 - (l - 1 - j)]? = (toColList G)[j]? := by
      rw [show (toColList G).length - 1 - (l - 1 - j) = j by rw [hlen_list]; omega]
    exact Option.some.inj (by rw [hrev, ← List.getElem?_eq_getElem hidx', h1, hcol? j hj])
  have hget_k : xs[k] = G.1 i 0 := Option.some.inj (by
    rw [← List.getElem?_eq_getElem hk, hk_eq,
      List.getElem?_eq_getElem (by rw [hlen]; omega), hget i hi])
  have hdrop_rem : ∀ j (hj : j < l),
      remRevList (xs.drop (l - j)) = remFinset ((toColFinset G).filter (· < G.1 j 0)) := by
    intro j hj
    rw [remFinset_def]; congr 1
    have hpw_d : (xs.drop (l - j)).Pairwise (· > ·) := hpw.drop
    have hpw_s : (((toColFinset G).filter (· < G.1 j 0)).sort (· ≥ ·)).Pairwise (· > ·) :=
      ((((toColFinset G).filter _).pairwise_sort (· ≥ ·)).and
        (((toColFinset G).filter _).sort_nodup (· ≥ ·))).imp fun h ↦ lt_of_le_of_ne h.1 h.2.symm
    refine eq_of_perm_pairwise_gt (List.perm_of_nodup_nodup_toFinset_eq hpw_d.nodup
      (sort_nodup _ _) ?_) hpw_d hpw_s
    ext z
    rw [List.mem_toFinset, List.mem_toFinset, mem_sort (· ≥ ·)]
    have htake_drop : xs.drop (l - j) = ((toColList G).take j).reverse := by
      simp [xs, List.reverse_take, length_toColList]
    simp only [htake_drop, List.mem_reverse, toColFinset_filter_lt_eq_image G hj,
      mem_image, mem_range]
    constructor
    · intro hz
      obtain ⟨r, hr, hzr⟩ := List.mem_iff_getElem.mp hz
      rw [List.length_take, hlen_list] at hr
      have hrj : r < j := lt_of_lt_of_le hr (Nat.min_le_left _ _)
      have hz_some : some z = some (G.1 r 0) := by
        rw [← hzr, List.getElem_take,
          ← List.getElem?_eq_getElem (by rw [hlen_list]; exact hrj.trans hj),
          hcol? r (hrj.trans hj)]
      exact ⟨r, hrj, (Option.some.inj hz_some).symm⟩
    · rintro ⟨r, hrj, rfl⟩
      have hr : r < ((toColList G).take j).length := by
        rw [List.length_take, hlen_list]; exact lt_min hrj (hrj.trans hj)
      refine List.mem_iff_getElem.mpr ⟨r, hr, Option.some.inj ?_⟩
      rw [List.getElem_take, ← List.getElem?_eq_getElem (by rw [hlen_list]; exact hrj.trans hj),
        hcol? r (hrj.trans hj)]
  have hmem := mem_remRevList_iff xs hpw hk
  have hrem_eq : remCol G = remRevList xs := by rw [remCol_eq, remFinset_def, hxs_eq]
  rw [← hrem_eq, hget_k, hxs_sub, hxs_sub'] at hmem
  have hget? : ∀ j (hj : j < l), xs[l - 1 - j]? = some (G.1 j 0) := fun j hj ↦ by
    rw [List.getElem?_eq_getElem (by rw [hlen]; omega), hget j hj]
  rcases Nat.eq_zero_or_pos i with rfl | hi_pos
  · have hk1 : ¬ k + 1 < xs.length := by rw [hk1_lt_iff]; exact Nat.not_lt_zero 0
    have hdrop_k1 : remRevList (xs.drop (k + 1)) =
        remFinset ((toColFinset G).filter (· < G.1 0 0)) := by
      rw [hk1_eq, hdrop_rem 0 hi]
    rw [hdrop_k1] at hmem
    rw [hmem]
    have hrem_le : (remFinset ((toColFinset G).filter (· < G.1 0 0))).card ≤ 0 := by
      have hle := card_le_card (remFinset_subset ((toColFinset G).filter (· < G.1 0 0)))
      rwa [card_toColFinset_filter_lt G hi] at hle
    constructor
    · rintro (⟨_, hk1', _⟩ | ⟨hev, hkpos, hsuc, hlt⟩)
      · exact absurd hk1' hk1
      · have hi1 : 0 + 1 < l := hk_pos_iff.mp hkpos
        have hk1eq : xs[k - 1] = G.1 1 0 := Option.some.inj (by
          rw [← List.getElem?_eq_getElem (hk_sub1_lt hkpos), hk_sub1_eq hi1, hget? 1 hi1])
        refine Or.inl ⟨hev, hi1, hk1eq.symm.trans hsuc.symm, by omega⟩
    · rintro (⟨hev, hi1, hsuc, hlt⟩ | ⟨_, hpos, _⟩)
      · have hkpos : 0 < k := hk_pos_iff.mpr hi1
        have hk1eq : xs[k - 1] = G.1 1 0 := Option.some.inj (by
          rw [← List.getElem?_eq_getElem (hk_sub1_lt hkpos), hk_sub1_eq hi1, hget? 1 hi1])
        refine Or.inr ⟨hev, hkpos, hsuc.symm.trans hk1eq.symm, by omega⟩
      · exact absurd hpos (Nat.not_lt_zero 0)
  · have hdrop_k1 : remRevList (xs.drop (k + 1)) =
        remFinset ((toColFinset G).filter (· < G.1 i 0)) := by
      rw [hk1_eq, hdrop_rem i hi]
    have hdrop_k2 : remRevList (xs.drop (k + 2)) =
        remFinset ((toColFinset G).filter (· < G.1 (i - 1) 0)) := by
      rw [hk2_eq hi_pos, hdrop_rem (i - 1) (by omega)]
    rw [hdrop_k1, hdrop_k2] at hmem
    rw [hmem]
    have hle_i : (remFinset ((toColFinset G).filter (· < G.1 i 0))).card ≤ i := by
      have hle := card_le_card (remFinset_subset ((toColFinset G).filter (· < G.1 i 0)))
      rwa [card_toColFinset_filter_lt G hi] at hle
    have hle_i1 : (remFinset ((toColFinset G).filter (· < G.1 (i - 1) 0))).card ≤ i - 1 := by
      have hle := card_le_card (remFinset_subset ((toColFinset G).filter (· < G.1 (i - 1) 0)))
      rwa [card_toColFinset_filter_lt G (by omega)] at hle
    constructor
    · rintro (⟨hodd, hk1, hsuc, hlt⟩ | ⟨hev, hkpos, hsuc, hlt⟩)
      · have hkpeq : xs[k + 1] = G.1 (i - 1) 0 := Option.some.inj (by
          rw [← List.getElem?_eq_getElem hk1, hk_add1_eq hi_pos, hget? (i - 1) (by omega)])
        refine Or.inr ⟨hodd, hi_pos, hsuc.symm.trans (congrArg (· + 1) hkpeq), by omega⟩
      · have hi1 : i + 1 < l := hk_pos_iff.mp hkpos
        have hkmeq : xs[k - 1] = G.1 (i + 1) 0 := Option.some.inj (by
          rw [← List.getElem?_eq_getElem (hk_sub1_lt hkpos), hk_sub1_eq hi1, hget? (i + 1) hi1])
        refine Or.inl ⟨hev, hi1, hkmeq.symm.trans hsuc.symm, by omega⟩
    · rintro (⟨hev, hi1, hsuc, hlt⟩ | ⟨hodd, _, hsuc, hlt⟩)
      · have hkpos : 0 < k := hk_pos_iff.mpr hi1
        have hkmeq : xs[k - 1] = G.1 (i + 1) 0 := Option.some.inj (by
          rw [← List.getElem?_eq_getElem (hk_sub1_lt hkpos), hk_sub1_eq hi1, hget? (i + 1) hi1])
        refine Or.inr ⟨hev, hkpos, hsuc.symm.trans hkmeq.symm, by omega⟩
      · have hk1 : k + 1 < xs.length := hk1_lt_iff.mpr hi_pos
        have hkpeq : xs[k + 1] = G.1 (i - 1) 0 := Option.some.inj (by
          rw [← List.getElem?_eq_getElem hk1, hk_add1_eq hi_pos, hget? (i - 1) (by omega)])
        refine Or.inl ⟨hodd, hk1, (congrArg (· + 1) hkpeq).trans hsuc.symm, by omega⟩

/-- `remCol G` is invariant under `paritySwap` and has even cardinality. -/
theorem prop_rem_3 {n l : ℕ} (G : BoundedSSYT (2 * n) (vertical l)) :
    (∀ z : ℕ, z ∈ remCol G ↔ paritySwap z ∈ remCol G) ∧ Even (remCol G).card :=
  ⟨fun z ↦ by rw [remCol_eq, paritySwap_mem_remFinset_iff],
    by rw [remCol_eq]; exact even_card_remFinset _⟩

/-- For even `l ≤ 2 * n`, all entries of `(0, ..., l - 1)` are removed and its reduction is
empty. -/
theorem cor_empty0_1 {n l : ℕ} (hl : l ≤ 2 * n) (heven : Even l) :
    let G := ofColFinset (range l) (range_mono hl) (card_range l)
    remCol G = range l ∧ toColFinset (redCol G) = ∅ := by
  intro G
  rw [remCol_eq, toColFinset_redCol, toColFinset_ofColFinset, remFinset_range_of_even heven,
    redFinset_range_of_even heven]
  exact ⟨rfl, rfl⟩

/-- For odd `l ≤ 2 * n`, the removal set of `(0, ..., l - 1)` equals that of `(0, ..., l - 2)`
and removes `range (l - 1)`, leaving `{l - 1}`. -/
theorem cor_empty0_2 {n l : ℕ} (hl : l ≤ 2 * n) (hodd : ¬ Even l) :
    let G := ofColFinset (range l) (range_mono hl) (card_range l)
    let G' := ofColFinset (range (l - 1)) (range_mono (by omega : l - 1 ≤ 2 * n))
      (card_range (l - 1))
    remCol G = remCol G' ∧ remCol G' = range (l - 1) ∧ toColFinset (redCol G) = {l - 1} := by
  intro G G'
  have hev : Even (l - 1) := by rw [Nat.even_iff] at hodd ⊢; omega
  rw [remCol_eq, remCol_eq, toColFinset_redCol, toColFinset_ofColFinset, toColFinset_ofColFinset,
    remFinset_range_of_odd hodd, remFinset_range_of_even hev, redFinset_range_of_odd hodd]
  exact ⟨rfl, rfl, rfl⟩

/-- All entries of `G` are removed if and only if `l` is even and `G` fills `range l`. -/
theorem cor_empty0_3 {n l : ℕ} (G : BoundedSSYT (2 * n) (vertical l)) :
    remCol G = toColFinset G ↔ Even l ∧ toColFinset G = range l := by
  rw [remCol_eq, remFinset_eq_self_iff, card_toColFinset]

/-- The reduction of `G` is empty if and only if `l` is even and `G` fills `range l`. -/
theorem cor_empty0_4 {n l : ℕ} (G : BoundedSSYT (2 * n) (vertical l)) :
    toColFinset (redCol G) = ∅ ↔ Even l ∧ toColFinset G = range l := by
  rw [toColFinset_redCol, redFinset_eq_empty_iff, card_toColFinset]

/-- Reduction example on `(6, 7, 8, 9, 10, 11, 12)` (0-indexed `{5, 6, 7, 8, 9, 10, 11}`). -/
theorem ex_rem_6_to_12 :
    remFinset {5, 6, 7, 8, 9, 10, 11} = {10, 11} ∧
    redFinset {5, 6, 7, 8, 9, 10, 11} = {5, 6, 7, 8, 9} := by
  have heq : ({5, 6, 7, 8, 9, 10, 11} : Finset ℕ) = ∅ ∪ Icc 5 11 := by decide
  have hrem := remFinset_union_Icc (u := ∅) (L := 5) (R := 11) (by simp) (by omega) (by decide)
  have hred := redFinset_union_Icc (u := ∅) (L := 5) (R := 11) (by simp) (by omega) (by decide)
  have hrem0 : remFinset (∅ : Finset ℕ) = ∅ := by
    rw [remFinset_def, sort_empty, remRevList_nil]
  have hred0 : redFinset (∅ : Finset ℕ) = ∅ := by
    rw [redFinset_def, hrem0, sdiff_empty]
  rw [heq, hrem, hred, hrem0, hred0]
  refine ⟨by decide, by decide⟩

/-- Reduction example on `(1, 2, 3, 4, 5)` (0-indexed `{0, 1, 2, 3, 4}`). -/
theorem ex_rem_1_to_5 :
    remFinset {0, 1, 2, 3, 4} = {0, 1, 2, 3} ∧ redFinset {0, 1, 2, 3, 4} = {4} := by
  have heq : ({0, 1, 2, 3, 4} : Finset ℕ) = range 5 := by decide
  rw [heq, remFinset_range_of_odd (by decide), redFinset_range_of_odd (by decide)]
  exact ⟨by decide, by decide⟩

/-- The reduced column `redCol G` is always King symplectic. -/
theorem prop_redu_1 {n l : ℕ} (G : BoundedSSYT (2 * n) (vertical l)) :
    IsSymplectic (redCol G) :=
  isSymplectic_redCol G

/-- Reduction fixes `G` if and only if `G` is King symplectic. -/
theorem prop_redu_2 {n l : ℕ} (G : BoundedSSYT (2 * n) (vertical l)) :
    (⟨redColLen G, redCol G⟩ : Σ t, BoundedSSYT (2 * n) (vertical t)) = ⟨l, G⟩ ↔
      IsSymplectic G :=
  ⟨fun h ↦ (redCol_eq_self_iff G).mp (toColFinset_eq_of_sigma_eq h),
   fun h ↦ sigma_col_eq_of_toColFinset_eq ((redCol_eq_self_iff G).mpr h)⟩

/-- Single-column symplectic reduction injects `BoundedSSYT (2 * n) (vertical l)` into
symplectic columns of height `t ≤ min l (2 * n - l)` with `Even (l - t)`. -/
theorem prop_redu_3 (n l : ℕ) :
    Function.Injective (fun T : BoundedSSYT (2 * n) (vertical l) ↦
      (⟨⟨redColLen T, redCol T⟩,
        ⟨redColLen_le_min T, even_sub_redColLen T, isSymplectic_redCol T⟩⟩ :
        {p : Σ t, BoundedSSYT (2 * n) (vertical t) //
          p.1 ≤ min l (2 * n - l) ∧ Even (l - p.1) ∧ IsSymplectic p.2})) :=
  redCol_sigma_injective n l

/-! ### Combinatorial R-Matrices and Inductive Reduction Decomposition -/

/-- `columnRMatrix` on `(k, l)` and `(l, k)` columns are mutual two-sided inverses, matching
`columnRMatrixEquiv`. -/
theorem columnRMatrix_involutive_pair (m k l : ℕ) :
    (columnRMatrix (m := m) (k := l) (l := k) ∘
      columnRMatrix (m := m) (k := k) (l := l) = id) ∧
    (columnRMatrix (m := m) (k := k) (l := l) ∘
      columnRMatrix (m := m) (k := l) (l := k) = id) ∧
    (columnRMatrixEquiv m k l).symm = columnRMatrixEquiv m l k :=
  ⟨funext columnRMatrix_involutive, funext columnRMatrix_involutive, Equiv.ext fun _ ↦ rfl⟩

/-- First combinatorial `R`-matrix example at `n = 4`: `R_{7,3}(5^∨, (3,4,5)) = ((2,3,4), 2^∨)`. -/
theorem ex_rmatrix_4_1 :
    columnRMatrix (colComplement (m := 8) 4 (by decide),
      ofColFinset {2, 3, 4} (by decide) (by decide : ({2, 3, 4} : Finset ℕ).card = 3)) =
      (ofColFinset {1, 2, 3} (by decide) (by decide : ({1, 2, 3} : Finset ℕ).card = 3),
        colComplement (m := 8) 1 (by decide)) := by
  have hcam := columnRMatrixFinset_camel (m := 8) (r := 2) (s := 4) (a := ∅)
    (by decide) (by decide) (by decide) (by simp)
  have h24 : (∅ : Finset ℕ) ∪ Icc 2 4 = {2, 3, 4} := by decide
  have h13 : (∅ : Finset ℕ) ∪ Icc 1 3 = {1, 2, 3} := by decide
  rw [h24, h13] at hcam
  ext1 <;> apply toColFinset_injective <;>
    simp [toColFinset_columnRMatrix_fst, toColFinset_columnRMatrix_snd, hcam]

/-- Second combinatorial `R`-matrix example at `n = 4`: `R_{1,7}((2), 2^∨) = (3^∨, (3))`. -/
theorem ex_rmatrix_4_2 :
    columnRMatrix (ofColFinset {1} (by decide) (by decide : ({1} : Finset ℕ).card = 1),
      colComplement (m := 8) 1 (by decide)) =
      (colComplement (m := 8) 2 (by decide),
        ofColFinset {2} (by decide) (by decide : ({2} : Finset ℕ).card = 1)) := by
  have hcam := columnRMatrixFinset_camel_inv (m := 8) (r := 2) (s := 2) (a := ∅)
    (by decide) (by decide) (by decide) (by simp)
  have h11 : (∅ : Finset ℕ) ∪ Icc 1 1 = {1} := by decide
  have h22 : (∅ : Finset ℕ) ∪ Icc 2 2 = {2} := by decide
  rw [h11, h22] at hcam
  ext1 <;> apply toColFinset_injective <;>
    simp [toColFinset_columnRMatrix_fst, toColFinset_columnRMatrix_snd, hcam]

/-- Third combinatorial `R`-matrix example at `n = 4`: `R((3), (1, 2)) = ((2, 3), (1))` and
its inverse. -/
theorem ex_rmatrix_4_3 :
    let a : BoundedSSYT 8 (vertical 1) := ofColFinset {2} (by decide) (by decide)
    let b : BoundedSSYT 8 (vertical 2) := ofColFinset {0, 1} (by decide) (by decide)
    let c : BoundedSSYT 8 (vertical 2) := ofColFinset {1, 2} (by decide) (by decide)
    let d : BoundedSSYT 8 (vertical 1) := ofColFinset {0} (by decide) (by decide)
    columnRMatrix (a, b) = (c, d) ∧ columnRMatrix (c, d) = (a, b) := by
  intro a b c d
  have hcmax := columnRMatrixFinset_complement_max (m := 3) (by decide)
  have he2 : (range 3).erase 2 = {0, 1} := by decide
  have he0 : (range 3).erase 0 = {1, 2} := by decide
  change columnRMatrixFinset ({2} : Finset ℕ) ((range 3).erase 2) = ((range 3).erase 0, {0})
    at hcmax
  rw [he2, he0] at hcmax
  have h1 : columnRMatrix (a, b) = (c, d) := by
    ext1 <;> apply toColFinset_injective <;>
      simp [a, b, c, d, toColFinset_columnRMatrix_fst, toColFinset_columnRMatrix_snd, hcmax]
  exact ⟨h1, h1 ▸ columnRMatrix_involutive (a, b)⟩

/-- If `T₁ ⊆ T₂` as entry finsets, then `columnRMatrix` simply swaps `(T₁, T₂)` and `(T₂, T₁)`.
-/
theorem prop_collect_1 {m k l : ℕ} {T₁ : BoundedSSYT m (vertical k)}
    {T₂ : BoundedSSYT m (vertical l)} (h : toColFinset T₁ ⊆ toColFinset T₂) :
    columnRMatrix (T₁, T₂) = (T₂, T₁) ∧ columnRMatrix (T₂, T₁) = (T₁, T₂) :=
  columnRMatrix_eq_swap_of_subset h

/-- Complementary maximum-letter rule `R({m - 1}, (m - 1)^∨) = (0^∨, {0})`. -/
theorem prop_collect_2a {m : ℕ} (hm : 1 ≤ m) :
    columnRMatrix (ofColFinset {m - 1} (by simp [singleton_subset_iff]; omega) (card_singleton _),
      colComplement (m - 1) (by omega)) =
      (colComplement 0 hm,
        ofColFinset {0} (by simp [singleton_subset_iff]; omega) (card_singleton _)) :=
  columnRMatrix_complement_max hm

/-- Complementary prefix rule `R((t - 1)^∨, range t) = (insert (m - 1) (range (t - 1)), (m - 1)^∨)`.
-/
theorem prop_collect_2b {m t : ℕ} (ht : 0 < t) (htm : t < m) :
    columnRMatrix (colComplement (t - 1) (by omega),
      ofColFinset (range t) (range_mono htm.le) (card_range t)) =
      (ofColFinset (insert (m - 1) (range (t - 1)))
        (insert_subset (mem_range.mpr (by omega)) (range_mono (by omega)))
        (by rw [card_insert_of_notMem (by simp; omega), card_range]; omega),
        colComplement (m - 1) (by omega)) :=
  columnRMatrix_complement_prefix ht htm

/-- Forward camel identity for `columnRMatrix`. -/
theorem prop_collect_3_camel {m r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsm : s < m)
    {a : Finset ℕ} (ha : a ⊆ range (r - 1)) :
    columnRMatrix (colComplement s hsm, ofColFinset (a ∪ Icc r s)
      (union_subset (ha.trans (range_mono (by omega))) fun _ h ↦ mem_range.mpr
        (by have := mem_Icc.mp h; omega)) rfl) =
      (ofColFinset (a ∪ Icc (r - 1) (s - 1))
        (union_subset (ha.trans (range_mono (by omega))) fun _ h ↦ mem_range.mpr
          (by have := mem_Icc.mp h; omega)) (card_union_Icc_eq hr hrs ha),
        colComplement (r - 1) (by omega)) :=
  columnRMatrix_camel hr hrs hsm ha

/-- Inverse camel identity for `columnRMatrix`. -/
theorem prop_collect_3_camel_inv {m r s : ℕ} (hr : 1 ≤ r) (hrs : r ≤ s) (hsm : s < m)
    {a : Finset ℕ} (ha : a ⊆ range (r - 1)) :
    columnRMatrix (ofColFinset (a ∪ Icc (r - 1) (s - 1))
      (union_subset (ha.trans (range_mono (by omega))) fun _ h ↦ mem_range.mpr
        (by have := mem_Icc.mp h; omega)) rfl, colComplement (r - 1) (by omega)) =
      (colComplement s hsm, ofColFinset (a ∪ Icc r s)
        (union_subset (ha.trans (range_mono (by omega)))
          fun _ h ↦ mem_range.mpr (by have := mem_Icc.mp h; omega))
        (card_union_Icc_eq hr hrs ha).symm) :=
  columnRMatrix_camel_inv hr hrs hsm ha

private theorem sdiff_union_Icc_eq_self {u rem : Finset ℕ} {L R K : ℕ}
    (hrem : rem ⊆ u) (hu : ∀ z ∈ u, z < L) (hK : R < K) :
    (u ∪ Icc L R) \ (rem ∪ Icc K R) = (u \ rem) ∪ Icc L R := by
  have hI : Icc K R = ∅ := Icc_eq_empty_of_lt hK
  rw [hI, union_empty]
  ext z; simp only [mem_sdiff, mem_union]
  constructor
  · rintro ⟨h1, h2⟩
    exact h1.elim (fun hz ↦ Or.inl ⟨hz, h2⟩) Or.inr
  · rintro (⟨h1, h2⟩ | hI)
    · exact ⟨Or.inl h1, h2⟩
    · refine ⟨Or.inr hI, fun hr ↦ ?_⟩
      have := hu z (hrem hr)
      have := (mem_Icc.mp hI).1
      omega

private theorem sdiff_union_Icc_truncate {u rem : Finset ℕ} {L R K : ℕ}
    (hrem : rem ⊆ u) (hu : ∀ z ∈ u, z < L) (hK1 : 1 ≤ K) (hLK : L ≤ K) (hKR : K ≤ R) :
    (u ∪ Icc L R) \ (rem ∪ Icc K R) = (u \ rem) ∪ Icc L (K - 1) := by
  ext z; simp only [mem_sdiff, mem_union, mem_Icc]
  constructor
  · rintro ⟨hzu | hzI, hnr⟩
    · exact Or.inl ⟨hzu, fun h ↦ hnr (Or.inl h)⟩
    · exact Or.inr ⟨hzI.1, by omega⟩
  · rintro (⟨hzu, hnr⟩ | hzI)
    · have hzL := hu z hzu
      exact ⟨Or.inl hzu, fun h ↦ h.elim hnr fun hI ↦ by omega⟩
    · exact ⟨Or.inr ⟨hzI.1, by omega⟩, fun h ↦ h.elim
        (fun hr ↦ by have := hu z (hrem hr); omega) (fun hI ↦ by omega)⟩

private theorem sevenStepFinset_eq {n : ℕ} {s : Finset ℕ} (hs : s.Nonempty)
    (hs_sub : s ⊆ range (2 * n)) (hs_card : 2 ≤ s.card) :
    let a := s.max' hs
    let s' := s.erase a
    let cd := columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) s'
    let kb := columnRMatrixFinset (redFinset cd.1) cd.2
    ∃ x < 2 * n, kb = ((range (2 * n)).erase x, kb.2) ∧
      (∀ z ∈ kb.2, z < paritySwap x) ∧
      insert (paritySwap x) kb.2 =
        if Even s.card ∧ s = range s.card then {0, 1} else redFinset s := by
  intro a s' cd kb
  have ha_mem : a ∈ s := max'_mem s hs
  have ha_lt : a < 2 * n := mem_range.mp (hs_sub ha_mem)
  have hs'_lt : ∀ z ∈ s', z < a := fun z hz ↦
    lt_of_le_of_ne (le_max' s z (mem_of_mem_erase hz)) (mem_erase.mp hz).1
  have hs'_sub : s' ⊆ range (2 * n) := (erase_subset _ _).trans hs_sub
  by_cases hpa : paritySwap a ∉ s'
  · have hpa_lt : paritySwap a < 2 * n := (paritySwap_lt_two_mul_iff _ _).mpr ha_lt
    have hs'_k0 : s' ⊆ (range (2 * n)).erase (paritySwap a) := subset_erase.mpr ⟨hs'_sub, hpa⟩
    have hrem_s : remFinset s = remFinset s' := by
      rw [← insert_erase ha_mem]
      by_cases ha_ev : Even a
      · exact remFinset_insert_gt_even hs'_lt ha_ev
      · exact remFinset_insert_gt_not_pred hs'_lt (paritySwap_of_odd ha_ev ▸ hpa)
    have hred_s : redFinset s = insert a (redFinset s') := by
      rw [redFinset_def, hrem_s, redFinset_def]
      ext z; simp only [mem_insert, mem_sdiff]
      constructor
      · rintro ⟨hz, hnr⟩
        by_cases hza : z = a
        · exact Or.inl hza
        · exact Or.inr ⟨mem_erase.mpr ⟨hza, hz⟩, hnr⟩
      · rintro (rfl | ⟨hz, hnr⟩)
        · exact ⟨ha_mem, fun h ↦ absurd rfl (mem_erase.mp (remFinset_subset s' h)).1⟩
        · exact ⟨mem_of_mem_erase hz, hnr⟩
    have hnot_rg : ¬ (Even s.card ∧ s = range s.card) := by
      rintro ⟨hev, hrg⟩
      have h1 : s.card - 1 ∈ s := by
        have hm : s.card - 1 ∈ range s.card := mem_range.mpr (by omega)
        rwa [← hrg] at hm
      have hle := le_max' s (s.card - 1) h1
      have hlt : a < s.card := by
        have hm : a ∈ range s.card := by rw [← hrg]; exact ha_mem
        exact mem_range.mp hm
      have ha_eq : a = s.card - 1 := by omega
      have ha_odd : ¬ Even a := by rw [ha_eq, Nat.even_iff] at *; omega
      rw [paritySwap_of_odd ha_odd] at hpa
      have ha1_s : a - 1 ∈ s := by
        have hm : a - 1 ∈ range s.card := mem_range.mpr (by omega)
        rwa [← hrg] at hm
      exact hpa (mem_erase.mpr ⟨by omega, ha1_s⟩)
    have hkb : kb = ((range (2 * n)).erase (paritySwap a), redFinset s') := by
      dsimp only [kb, cd]
      rw [(columnRMatrixFinset_eq_swap_of_subset hs'_k0).2]
      exact (columnRMatrixFinset_eq_swap_of_subset ((redFinset_subset s').trans hs'_k0)).1
    refine ⟨paritySwap a, hpa_lt, by rw [hkb], ?_, ?_⟩
    · rw [hkb, paritySwap_paritySwap]; exact fun z hz ↦ hs'_lt z (redFinset_subset s' hz)
    · rw [hkb, paritySwap_paritySwap, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_rg), hred_s]
  · push Not at hpa
    have ha_odd : ¬ Even a := fun hev ↦ by
      have := hs'_lt _ hpa; rw [paritySwap_of_even hev] at *; omega
    have ha_pos : 0 < a := Nat.pos_of_ne_zero fun h0 ↦ ha_odd (h0 ▸ Even.zero)
    have hpa_eq : paritySwap a = a - 1 := paritySwap_of_odd ha_odd
    have ha1_mem : a - 1 ∈ s' := hpa_eq ▸ hpa
    let S := (range a).filter fun z ↦ Icc z (a - 1) ⊆ s'
    have hS_ne : S.Nonempty := ⟨a - 1, mem_filter.mpr ⟨mem_range.mpr (by omega), fun z hz ↦ by
      have := mem_Icc.mp hz; rwa [show z = a - 1 by omega]⟩⟩
    let r := S.min' hS_ne
    have hr_mem := mem_filter.mp (S.min'_mem hS_ne)
    have hr_lt : r < a := mem_range.mp hr_mem.1
    have hr_sub : Icc r (a - 1) ⊆ s' := hr_mem.2
    by_cases hr0 : r = 0
    · have hs'_eq : s' = range a := by
        ext z; exact ⟨fun hz ↦ mem_range.mpr (hs'_lt z hz), fun hz ↦ hr_sub (mem_Icc.mpr
          ⟨by omega, by have := mem_range.mp hz; omega⟩)⟩
      have hs_eq : s = range (a + 1) := by
        rw [← insert_erase ha_mem]; change insert a s' = range (a + 1)
        rw [hs'_eq]; ext z; simp only [mem_insert, mem_range]; omega
      have hboth : Even s.card ∧ s = range s.card := by
        have hc : s.card = a + 1 := by rw [hs_eq, card_range]
        exact ⟨by rw [hc, Nat.even_iff] at *; omega, by rw [hc, hs_eq]⟩
      have hcd : cd = (insert (2 * n - 1) (range (a - 1)), (range (2 * n)).erase (2 * n - 1)) := by
        dsimp only [cd]; rw [hpa_eq, hs'_eq]
        exact columnRMatrixFinset_complement_prefix ha_pos ha_lt
      have hred_cd : redFinset cd.1 = {2 * n - 1} := by
        rw [hcd]; dsimp only
        have hrem : remFinset (insert (2 * n - 1) (range (a - 1))) = range (a - 1) := by
          rw [remFinset_insert_gt_not_pred (fun z hz ↦ by rw [mem_range] at hz; omega)
            (by rw [mem_range]; omega)]
          exact remFinset_range_of_even (by rw [Nat.even_iff] at ha_odd ⊢; omega)
        rw [redFinset_def, hrem]
        ext z; simp only [mem_sdiff, mem_insert, mem_range, mem_singleton]; omega
      have hkb : kb = ((range (2 * n)).erase 0, {0}) := by
        dsimp only [kb]; rw [hred_cd, hcd]; dsimp only
        exact columnRMatrixFinset_complement_max (by omega)
      refine ⟨0, by omega, by rw [hkb], ?_, ?_⟩
      · rw [hkb, paritySwap_of_even Even.zero]; simp
      · rw [hkb, paritySwap_of_even Even.zero, ite_eq_left_iff.mpr (fun h ↦ absurd hboth h)]
        ext z; simp; tauto
    · have hr_pos : 1 ≤ r := Nat.pos_of_ne_zero hr0
      have ha_ge3 : 3 ≤ a := by rw [Nat.even_iff] at ha_odd; omega
      have hr1_not : r - 1 ∉ s' := fun hm ↦ by
        have hle := S.min'_le (r - 1) (mem_filter.mpr ⟨mem_range.mpr (by omega), fun z hz ↦ by
          rcases eq_or_lt_of_le (mem_Icc.mp hz).1 with rfl | hlt
          · exact hm
          · exact hr_sub (mem_Icc.mpr ⟨by omega, (mem_Icc.mp hz).2⟩)⟩)
        omega
      let u := s'.filter (· < r - 1)
      have hu_sub : u ⊆ range (r - 1) := fun _ hz ↦ mem_range.mpr (mem_filter.mp hz).2
      have hs'_eq : s' = u ∪ Icc r (a - 1) := by
        ext z; simp only [u, mem_union, mem_filter, mem_Icc]
        constructor
        · intro hz
          by_cases hzr : z < r - 1
          · exact Or.inl ⟨hz, hzr⟩
          · have := hs'_lt z hz
            have hne : z ≠ r - 1 := fun h ↦ hr1_not (h ▸ hz)
            exact Or.inr ⟨by omega, by omega⟩
        · exact fun h ↦ h.elim And.left fun hI ↦ hr_sub (mem_Icc.mpr hI)
      have hs_eq : s = u ∪ Icc r a := by
        rw [← insert_erase ha_mem]; change insert a s' = u ∪ Icc r a; rw [hs'_eq]
        ext z; by_cases hzu : z ∈ u
        · have := mem_range.mp (hu_sub hzu); simp [mem_insert, mem_union, hzu]
        · simp only [mem_insert, mem_union, mem_Icc, hzu, false_or]; omega
      have hnot_rg : ¬ (Even s.card ∧ s = range s.card) := by
        rintro ⟨_, hrg⟩
        have h1 : r - 1 ∈ s := by
          have := mem_range.mp (hrg ▸ ha_mem); rw [hrg, mem_range]; omega
        exact hr1_not (mem_erase.mpr ⟨by omega, h1⟩)
      have hcd : cd = (u ∪ Icc (r - 1) (a - 2), (range (2 * n)).erase (r - 1)) := by
        dsimp only [cd]; rw [hpa_eq, hs'_eq]
        exact columnRMatrixFinset_camel hr_pos (by omega) (by omega) hu_sub
      let c := u ∪ Icc (r - 1) (a - 2)
      let d := (redFinset u).card + u.card
      let K := 2 * r - d
      have hd_bound : (Even r → d ≤ r) ∧ (¬ Even r → d ≤ r - 1) :=
        ⟨fun hr ↦ redFinset_add_card_le_of_subset_range_even
          (hu_sub.trans (range_mono (by omega))) hr,
         fun hr ↦ redFinset_add_card_le_of_subset_range_even hu_sub
          (by rw [Nat.even_iff] at hr ⊢; omega)⟩
      have hd_le_r : d ≤ r := by
        by_cases hr : Even r
        · exact hd_bound.1 hr
        · exact (hd_bound.2 hr).trans (by omega)
      have hd_even : Even d := even_card_redFinset_add_card u
      have hK_ge2 : 2 ≤ K := by
        rcases eq_or_lt_of_le hr_pos with hr1 | _
        · have := hd_bound.2 (by rw [← hr1]; decide); omega
        · omega
      have hK_even : Even K := by rcases hd_even with ⟨m, hm⟩; exact ⟨r - m, by omega⟩
      have hrem_c : remFinset c = remFinset u ∪ Icc (K - 2) (a - 2) := by
        have h1 := remFinset_union_Icc hu_sub (by omega : r - 1 ≤ a - 2)
          (by rw [Nat.even_iff] at ha_odd ⊢; omega)
        rwa [show 2 * (r - 1) - d = K - 2 by omega] at h1
      have hrem_s : remFinset s = remFinset u ∪ Icc K a := by
        rw [hs_eq]
        exact remFinset_union_Icc (hu_sub.trans (range_mono (by omega))) (by omega) ha_odd
      have hrem_u_sub : remFinset u ⊆ u := remFinset_subset u
      have hu_lt_r1 : ∀ z ∈ u, z < r - 1 := fun z hz ↦ mem_range.mp (hu_sub hz)
      have hu_lt_r : ∀ z ∈ u, z < r := fun z hz ↦ (hu_lt_r1 z hz).trans (by omega)
      have hu_red_sub : redFinset u ⊆ range (r - 1) := (redFinset_subset u).trans hu_sub
      by_cases hKa : a < K
      · have hred_c : redFinset c = redFinset u ∪ Icc (r - 1) (a - 2) := by
          rw [redFinset_def, hrem_c, redFinset_def]
          exact sdiff_union_Icc_eq_self hrem_u_sub hu_lt_r1 (by omega)
        have hred_s : redFinset s = redFinset u ∪ Icc r a := by
          rw [redFinset_def, hrem_s, hs_eq, redFinset_def]
          exact sdiff_union_Icc_eq_self hrem_u_sub hu_lt_r hKa
        have hstep2 := columnRMatrixFinset_camel_inv (m := 2 * n) hr_pos (by omega : r ≤ a - 1)
          (by omega : a - 1 < 2 * n) hu_red_sub
        rw [show a - 1 - 1 = a - 2 by omega] at hstep2
        have hkb : kb = ((range (2 * n)).erase (a - 1), redFinset u ∪ Icc r (a - 1)) := by
          dsimp only [kb]; rw [hcd]; dsimp only
          change columnRMatrixFinset (redFinset c) ((range (2 * n)).erase (r - 1)) = _
          rwa [hred_c]
        have hp_a1 : paritySwap (a - 1) = a := by
          rw [paritySwap_of_even (by rw [Nat.even_iff] at ha_odd ⊢; omega)]; omega
        refine ⟨a - 1, by omega, by rw [hkb], ?_, ?_⟩
        · rw [hkb, hp_a1]; intro z hz
          rcases mem_union.mp hz with hzu | hzI
          · exact (mem_range.mp (hu_red_sub hzu)).trans (by omega)
          · have := mem_Icc.mp hzI; omega
        · rw [hkb, hp_a1, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_rg), hred_s]
          ext z; by_cases hzu : z ∈ redFinset u
          · have := mem_range.mp (hu_red_sub hzu); simp [mem_insert, mem_union, hzu]
          · simp only [mem_insert, mem_union, mem_Icc, hzu, false_or]; omega
      · have hKa_le : K ≤ a := not_lt.mp hKa
        have hKa_odd : K + 1 ≤ a := by rw [Nat.even_iff] at hK_even ha_odd; omega
        by_cases hKr : K = r
        · have hr_even : Even r := hKr ▸ hK_even
          have hr_ge2 : 2 ≤ r := by rw [Nat.even_iff] at hr_even; omega
          have hr2_mem : r - 2 ∈ redFinset u := by
            have hr2_u : r - 2 ∈ u := by
              by_contra hnot
              have hle := redFinset_add_card_le_of_subset_range_even (L := r - 2) (fun z hz ↦
                mem_range.mpr (by
                  have := hu_lt_r1 z hz; have : z ≠ r - 2 := fun h ↦ hnot (h ▸ hz); omega))
                (by rw [Nat.even_iff] at hr_even ⊢; omega)
              omega
            have hr2_nr : r - 2 ∉ remFinset u := fun h ↦ by
              rw [← paritySwap_mem_remFinset_iff,
                paritySwap_of_even (by rw [Nat.even_iff] at hr_even ⊢; omega),
                show r - 2 + 1 = r - 1 by omega] at h
              exact absurd (hu_lt_r1 (r - 1) (hrem_u_sub h)) (lt_irrefl _)
            exact mem_sdiff.mpr ⟨hr2_u, hr2_nr⟩
          have hred_c : redFinset c = (redFinset u).erase (r - 2) := by
            rw [redFinset_def, hrem_c, hKr, redFinset_def]
            ext z; simp only [c, mem_sdiff, mem_union, mem_Icc, mem_erase]
            constructor
            · rintro ⟨hzu | hzI, hnr⟩
              · exact ⟨fun h ↦ hnr (Or.inr ⟨by omega, by omega⟩), hzu, fun h ↦ hnr (Or.inl h)⟩
              · exact absurd (Or.inr ⟨by omega, hzI.2⟩) hnr
            · rintro ⟨hne, hzu, hnr⟩
              have := hu_lt_r1 z hzu
              exact ⟨Or.inl hzu, fun h ↦ h.elim hnr fun hI ↦ hne (by omega)⟩
          have hred_s : redFinset s = redFinset u := by
            rw [redFinset_def, hrem_s, hKr, hs_eq, redFinset_def,
              sdiff_union_Icc_truncate hrem_u_sub hu_lt_r (by omega) le_rfl
                (by rw [← hKr]; exact hKa_le),
              Icc_eq_empty_of_lt (by omega), union_empty]
          have hred_sub_k : redFinset c ⊆ (range (2 * n)).erase (r - 1) := fun z hz ↦ by
            rw [hred_c] at hz
            have := mem_range.mp (hu_red_sub (mem_of_mem_erase hz))
            exact mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
          have hkb : kb = ((range (2 * n)).erase (r - 1), (redFinset u).erase (r - 2)) := by
            dsimp only [kb]; rw [hcd]; dsimp only
            change columnRMatrixFinset (redFinset c) ((range (2 * n)).erase (r - 1)) = _
            rw [(columnRMatrixFinset_eq_swap_of_subset hred_sub_k).1, hred_c]
          have hp_r1 : paritySwap (r - 1) = r - 2 :=
            paritySwap_of_odd (by rw [Nat.even_iff] at hr_even ⊢; omega)
          refine ⟨r - 1, by omega, by rw [hkb], ?_, ?_⟩
          · rw [hkb, hp_r1]; intro z hz
            have := mem_range.mp (hu_red_sub (mem_of_mem_erase hz))
            have := (mem_erase.mp hz).1; omega
          · rw [hkb, hp_r1, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_rg), hred_s,
              insert_erase hr2_mem]
        · by_cases hKr1 : K = r + 1
          · have hr_odd : ¬ Even r := by
              rw [hKr1] at hK_even; rw [Nat.even_iff] at hK_even ⊢; omega
            have hred_c : redFinset c = redFinset u := by
              rw [redFinset_def, hrem_c, hKr1, show r + 1 - 2 = r - 1 by omega, redFinset_def]
              ext z; simp only [c, mem_sdiff, mem_union, mem_Icc]
              exact ⟨fun ⟨h1, h2⟩ ↦ h1.elim (fun h ↦ ⟨h, fun hi ↦ h2 (Or.inl hi)⟩)
                (fun hI ↦ absurd (Or.inr hI) h2),
                fun ⟨hzu, hnr⟩ ↦ ⟨Or.inl hzu, fun h ↦ h.elim hnr fun hI ↦
                  by have := hu_lt_r1 z hzu; omega⟩⟩
            have hred_s : redFinset s = insert r (redFinset u) := by
              rw [redFinset_def, hrem_s, hKr1, hs_eq, redFinset_def,
                sdiff_union_Icc_truncate hrem_u_sub hu_lt_r (by omega) (by omega)
                  (by rw [← hKr1]; exact hKa_le),
                show r + 1 - 1 = r by omega, Icc_self, union_comm, ← insert_eq]
            have hred_sub_k : redFinset c ⊆ (range (2 * n)).erase (r - 1) := fun z hz ↦ by
              rw [hred_c] at hz; have := mem_range.mp (hu_red_sub hz)
              exact mem_erase.mpr ⟨by omega, mem_range.mpr (by omega)⟩
            have hkb : kb = ((range (2 * n)).erase (r - 1), redFinset u) := by
              dsimp only [kb]; rw [hcd]; dsimp only
              change columnRMatrixFinset (redFinset c) ((range (2 * n)).erase (r - 1)) = _
              rw [(columnRMatrixFinset_eq_swap_of_subset hred_sub_k).1, hred_c]
            have hp_r1 : paritySwap (r - 1) = r := by
              rw [paritySwap_of_even (by rw [Nat.even_iff] at hr_odd ⊢; omega)]; omega
            refine ⟨r - 1, by omega, by rw [hkb], ?_, ?_⟩
            · rw [hkb, hp_r1]; exact fun z hz ↦ (mem_range.mp (hu_red_sub hz)).trans (by omega)
            · rw [hkb, hp_r1, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_rg), hred_s]
          · have hK_ge : r + 2 ≤ K := by omega
            have hred_c : redFinset c = redFinset u ∪ Icc (r - 1) (K - 3) := by
              rw [redFinset_def, hrem_c, redFinset_def,
                sdiff_union_Icc_truncate hrem_u_sub hu_lt_r1 (by omega) (by omega) (by omega),
                show K - 2 - 1 = K - 3 by omega]
            have hred_s : redFinset s = redFinset u ∪ Icc r (K - 1) := by
              rw [redFinset_def, hrem_s, hs_eq, redFinset_def,
                sdiff_union_Icc_truncate hrem_u_sub hu_lt_r (by omega) (by omega) hKa_le]
            have hstep2 := columnRMatrixFinset_camel_inv (m := 2 * n) hr_pos (by omega : r ≤ K - 2)
              (by omega : K - 2 < 2 * n) hu_red_sub
            rw [show K - 2 - 1 = K - 3 by omega] at hstep2
            have hkb : kb = ((range (2 * n)).erase (K - 2), redFinset u ∪ Icc r (K - 2)) := by
              dsimp only [kb]; rw [hcd]; dsimp only
              change columnRMatrixFinset (redFinset c) ((range (2 * n)).erase (r - 1)) = _
              rwa [hred_c]
            have hp_K2 : paritySwap (K - 2) = K - 1 := by
              rw [paritySwap_of_even (by rw [Nat.even_iff] at hK_even ⊢; omega)]; omega
            refine ⟨K - 2, by omega, by rw [hkb], ?_, ?_⟩
            · rw [hkb, hp_K2]; intro z hz
              rcases mem_union.mp hz with hzu | hzI
              · exact (mem_range.mp (hu_red_sub hzu)).trans (by omega)
              · have := mem_Icc.mp hzI; omega
            · rw [hkb, hp_K2, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_rg), hred_s]
              ext z; by_cases hzu : z ∈ redFinset u
              · have := mem_range.mp (hu_red_sub hzu); simp [mem_insert, mem_union, hzu]
              · simp only [mem_insert, mem_union, mem_Icc, hzu, false_or]; omega

/-- Pre-projection Watanabe inductive step: characterizes `watanabePreStepFinset` via
`watanabePreStepFinset_eq` and proves that the 7-step `BoundedSSYT` pipeline produces
`(b_top, b')` whose union `insert (b_top.1 0 0) (toColFinset b')` equals `{0, 1}` when `l` is
even and `T` fills `range l`, and equals `redFinset (toColFinset T)` otherwise. -/
theorem prop_mapsteps {n l : ℕ} (hl : 2 ≤ l) (hln : l ≤ 2 * n)
    (T : BoundedSSYT (2 * n) (vertical l)) :
    let hne : (toColFinset T).Nonempty := card_pos.mp (by rw [card_toColFinset]; omega)
    let pre := watanabePreStepFinset n (toColFinset T) hne
    let hn_pos : 0 < n := by omega
    let T₁ : BoundedSSYT (2 * n) (vertical ((l - 1) + 1)) :=
      ofColFinset (toColFinset T) (toColFinset_subset_range T) (by rw [card_toColFinset]; omega)
    let p := colSplitTop T₁
    let cd := columnRMatrix (colK p.1.1, p.1.2)
    let kb := columnRMatrix (redCol cd.1, cd.2)
    let b_top := colKInv hn_pos kb.1
    let b' := kb.2
    ((∀ z ∈ pre.2, z < pre.1) ∧
      insert pre.1 pre.2 =
        if Even l ∧ toColFinset T = range l then {0, 1} else redFinset (toColFinset T)) ∧
    ((∀ z ∈ toColFinset b', z < b_top.1 0 0) ∧
      insert (b_top.1 0 0) (toColFinset b') =
        if Even l ∧ toColFinset T = range l then {0, 1} else redFinset (toColFinset T)) := by
  intro hne pre hn_pos T₁ p cd kb b_top b'
  have hpre := watanabePreStepFinset_eq hne (toColFinset_subset_range T)
    (by rw [card_toColFinset]; exact hl)
  rw [card_toColFinset] at hpre
  refine ⟨hpre, ?_⟩
  have hT1 : toColFinset T₁ = toColFinset T := toColFinset_ofColFinset _ _ _
  have hmax : T₁.1 (l - 1) 0 = (toColFinset T).max' hne := by
    refine le_antisymm (le_max' _ _ ?_) (max'_le _ _ _ fun z hz ↦ ?_)
    · rw [← hT1]; exact (mem_toColFinset T₁).mpr ⟨l - 1, by omega, rfl⟩
    · rw [← hT1] at hz
      obtain ⟨i, hi, rfl⟩ := (mem_toColFinset T₁).mp hz
      rcases eq_or_lt_of_le (by omega : i ≤ l - 1) with rfl | hlt
      · exact le_rfl
      · exact (T₁.strictMono_colZero hlt (by omega)).le
  have hp1_val : p.1.1.1 0 0 = (toColFinset T).max' hne := by
    have hm : p.1.1.1 0 0 ∈ toColFinset p.1.1 :=
      (mem_toColFinset _).mpr ⟨0, by simp, rfl⟩
    rw [toColFinset_colSplitTop_fst, hmax, mem_singleton] at hm
    exact hm
  have hp2_set : toColFinset p.1.2 = (toColFinset T).erase ((toColFinset T).max' hne) := by
    rw [toColFinset_colSplitTop_snd, hT1, hmax]
  let a := (toColFinset T).max' hne
  let cd0 := columnRMatrixFinset ((range (2 * n)).erase (paritySwap a)) ((toColFinset T).erase a)
  have hcd_set : (toColFinset cd.1, toColFinset cd.2) = cd0 := by
    rw [Prod.ext_iff]
    exact ⟨by simp [cd, cd0, a, toColFinset_columnRMatrix_fst, toColFinset_colK, hp1_val, hp2_set],
      by simp [cd, cd0, a, toColFinset_columnRMatrix_snd, toColFinset_colK, hp1_val, hp2_set]⟩
  have hkb_set : (toColFinset kb.1, toColFinset kb.2) =
      columnRMatrixFinset (redFinset cd0.1) cd0.2 := by
    have hcd1 : toColFinset cd.1 = cd0.1 := congrArg Prod.fst hcd_set
    have hcd2 : toColFinset cd.2 = cd0.2 := congrArg Prod.snd hcd_set
    rw [Prod.ext_iff]
    exact ⟨by simp [kb, toColFinset_columnRMatrix_fst, toColFinset_redCol, hcd1, hcd2],
      by simp [kb, toColFinset_columnRMatrix_snd, toColFinset_redCol, hcd1, hcd2]⟩
  obtain ⟨x, hx_lt, hkb_er, hlt_z, hins⟩ := sevenStepFinset_eq hne (toColFinset_subset_range T)
    (by rw [card_toColFinset]; exact hl)
  have hkb1_er : toColFinset kb.1 = (range (2 * n)).erase x :=
    (congrArg Prod.fst hkb_set).trans (congrArg Prod.fst hkb_er)
  have hb2_eq : toColFinset b' = (columnRMatrixFinset (redFinset cd0.1) cd0.2).2 :=
    congrArg Prod.snd hkb_set
  have hbtop_val : b_top.1 0 0 = paritySwap x := by
    have hm : b_top.1 0 0 ∈ toColFinset b_top :=
      (mem_toColFinset _).mpr ⟨0, by simp, rfl⟩
    rw [toColFinset_colKInv hn_pos kb.1 hx_lt hkb1_er, mem_singleton] at hm
    exact hm
  rw [hbtop_val, hb2_eq, card_toColFinset] at *
  exact ⟨hlt_z, hins⟩

/-- For height `0`, the reduction map is the identity. -/
theorem thm_composition_zero {n : ℕ} (T : BoundedSSYT (2 * n) (vertical 0)) :
    redColLen T = 0 ∧
      (⟨redColLen T, redCol T⟩ : Σ t, BoundedSSYT (2 * n) (vertical t)) = ⟨0, T⟩ :=
  have hsym := isSymplectic_vertical_zero T
  ⟨(redColLen_eq_iff T).mpr hsym, sigma_col_eq_of_toColFinset_eq ((redCol_eq_self_iff T).mpr hsym)⟩

/-- For height `1`, the reduction map is the identity. -/
theorem thm_composition_one {n : ℕ} (T : BoundedSSYT (2 * n) (vertical 1)) :
    redColLen T = 1 ∧
      (⟨redColLen T, redCol T⟩ : Σ t, BoundedSSYT (2 * n) (vertical t)) = ⟨1, T⟩ :=
  have hsym := isSymplectic_vertical_one T
  ⟨(redColLen_eq_iff T).mpr hsym, sigma_col_eq_of_toColFinset_eq ((redCol_eq_self_iff T).mpr hsym)⟩

/-- For height `2`, the reduction map collapses `(0, 1)` to the empty column and fixes all
other height-2 columns. -/
theorem thm_composition_two {n : ℕ} (T : BoundedSSYT (2 * n) (vertical 2)) :
    (⟨redColLen T, redCol T⟩ : Σ t, BoundedSSYT (2 * n) (vertical t)) =
      if toColFinset T = {0, 1} then
        ⟨0, ofColFinset ∅ (empty_subset _) card_empty⟩
      else
        ⟨2, T⟩ := by
  by_cases h01 : toColFinset T = {0, 1}
  · rw [ite_eq_left_iff.mpr (fun h ↦ absurd h01 h)]
    refine sigma_col_eq_of_toColFinset_eq ?_
    rw [toColFinset_redCol, toColFinset_ofColFinset, h01,
      show ({0, 1} : Finset ℕ) = range 2 by decide, redFinset_range_of_even (by decide)]
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h01)]
    have hnot : ¬ (T.1 0 0 = 0 ∧ T.1 1 0 = 1) := by
      rintro ⟨h0, h1⟩
      apply h01
      ext z; simp only [mem_toColFinset, mem_insert, mem_singleton]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases i with _ | _ | i <;> [exact Or.inl h0; exact Or.inr h1; omega]
      · rintro (rfl | rfl)
        · exact ⟨0, by decide, h0⟩
        · exact ⟨1, by decide, h1⟩
    exact sigma_col_eq_of_toColFinset_eq
      ((redCol_eq_self_iff T).mpr ((isSymplectic_vertical_two_iff T).mpr hnot))

/-- For height `l ≥ 3`, Watanabe's inductive composition `watanabeStep` computes `redCol`. -/
theorem thm_composition_ge_three {n l : ℕ} (hl : 3 ≤ l) (T : BoundedSSYT (2 * n) (vertical l)) :
    let T' : BoundedSSYT (2 * n) (vertical ((l - 2) + 2)) :=
      ofColFinset (toColFinset T) (toColFinset_subset_range T) (by rw [card_toColFinset]; omega)
    watanabeStep n T' = ⟨redColLen T, redCol T⟩ := by
  intro T'
  rw [watanabeStep_eq_redCol T']
  exact sigma_col_eq_of_toColFinset_eq (by
    rw [toColFinset_redCol, toColFinset_redCol, toColFinset_ofColFinset])

/-- Injectivity of the reduction map on `BoundedSSYT (2 * n) (vertical l)`. -/
theorem thm_composition_injective (n l : ℕ) :
    Function.Injective (fun T : BoundedSSYT (2 * n) (vertical l) ↦
      (⟨⟨redColLen T, redCol T⟩,
        ⟨redColLen_le_min T, even_sub_redColLen T, isSymplectic_redCol T⟩⟩ :
        {p : Σ t, BoundedSSYT (2 * n) (vertical t) //
          p.1 ≤ min l (2 * n - l) ∧ Even (l - p.1) ∧ IsSymplectic p.2})) :=
  redCol_sigma_injective n l

/-- Inductive reduction example at `n = 4, l = 4`: `(3, 4, 5, 6)` (0-indexed `{2, 3, 4, 5}`)
reduces to `(3, 4)` (0-indexed `{2, 3}`). -/
theorem ex_watanabe_4_1 :
    let T : BoundedSSYT (2 * 4) (vertical 4) := ofColFinset {2, 3, 4, 5} (by decide) (by decide)
    let R : BoundedSSYT (2 * 4) (vertical 2) := ofColFinset {2, 3} (by decide) (by decide)
    redColLen T = 2 ∧ toColFinset (redCol T) = {2, 3} ∧ watanabeStep 4 T = ⟨2, R⟩ := by
  intro T R
  have heq : ({2, 3, 4, 5} : Finset ℕ) = ∅ ∪ Icc 2 5 := by decide
  have hred := redFinset_union_Icc (u := ∅) (L := 2) (R := 5) (by simp) (by omega) (by decide)
  have hrem0 : remFinset (∅ : Finset ℕ) = ∅ := by
    rw [remFinset_def, sort_empty, remRevList_nil]
  have hred0 : redFinset (∅ : Finset ℕ) = ∅ := by
    rw [redFinset_def, hrem0, sdiff_empty]
  have hset : redFinset {2, 3, 4, 5} = {2, 3} := by
    rw [heq, hred, hred0]; decide
  have hcol : toColFinset (redCol T) = {2, 3} := by
    rw [toColFinset_redCol]; simp only [T, toColFinset_ofColFinset]; exact hset
  have hlen : redColLen T = 2 := by
    rw [redColLen_eq_card, ← toColFinset_redCol, hcol]; decide
  have hstep : watanabeStep 4 T = ⟨2, R⟩ := by
    rw [watanabeStep_eq_redCol T]
    exact sigma_col_eq_of_toColFinset_eq (by rw [hcol]; simp [R])
  exact ⟨hlen, hcol, hstep⟩

/-- Inductive reduction example at `n = 4, l = 6`: `(3, 4, 5, 6, 7, 8)` (0-indexed
`{2, 3, 4, 5, 6, 7}`) reduces to `(3, 4)` (0-indexed `{2, 3}`). -/
theorem ex_watanabe_4_2 :
    let T : BoundedSSYT (2 * 4) (vertical 6) :=
      ofColFinset {2, 3, 4, 5, 6, 7} (by decide) (by decide)
    let R : BoundedSSYT (2 * 4) (vertical 2) := ofColFinset {2, 3} (by decide) (by decide)
    redColLen T = 2 ∧ toColFinset (redCol T) = {2, 3} ∧ watanabeStep 4 T = ⟨2, R⟩ := by
  intro T R
  have heq : ({2, 3, 4, 5, 6, 7} : Finset ℕ) = ∅ ∪ Icc 2 7 := by decide
  have hred := redFinset_union_Icc (u := ∅) (L := 2) (R := 7) (by simp) (by omega) (by decide)
  have hrem0 : remFinset (∅ : Finset ℕ) = ∅ := by
    rw [remFinset_def, sort_empty, remRevList_nil]
  have hred0 : redFinset (∅ : Finset ℕ) = ∅ := by
    rw [redFinset_def, hrem0, sdiff_empty]
  have hset : redFinset {2, 3, 4, 5, 6, 7} = {2, 3} := by
    rw [heq, hred, hred0]; decide
  have hcol : toColFinset (redCol T) = {2, 3} := by
    rw [toColFinset_redCol]; simp only [T, toColFinset_ofColFinset]; exact hset
  have hlen : redColLen T = 2 := by
    rw [redColLen_eq_card, ← toColFinset_redCol, hcol]; decide
  have hstep : watanabeStep 4 T = ⟨2, R⟩ := by
    rw [watanabeStep_eq_redCol T]
    exact sigma_col_eq_of_toColFinset_eq (by rw [hcol]; simp [R])
  exact ⟨hlen, hcol, hstep⟩

end Papers.arxiv_2607_25976
