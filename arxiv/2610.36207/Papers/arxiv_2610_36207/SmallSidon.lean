/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Carter, Kevin O'Bryant, Terence Tao,
   "On the diameter and distribution of Sidon sets", arXiv:2610.36207,
   https://arxiv.org/abs/2610.36207. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_36207.GapBounds

/-!
# Lindström's Boundary-Telescoping Inequality and Unconditional Small-Sidon Bounds

Unconditional finite-regime diameter and cardinality bounds for additive Sidon sets (`1`-Golomb
rulers) in `ℤ`, proved purely under standard Lean axioms without external optimal-Golomb-ruler
computational hypotheses:

1. **Lindström's boundary-telescoping inequality** `lindstrom_addDiam_bound` bounding the sum of
   differences of order `1 ≤ r ≤ m` from below via Sidon difference distinctness on both the main
   triangular window and the boundary deficit layers.
2. **Unconditional explicit Sidon diameter bound** `addDiam_ge_sidon_of_le_32` for `1 ≤ #A ≤ 32`,
   combining Caicedo--Martos--Trujillo for `2 ≤ #A ≤ 17` with `lindstrom_addDiam_bound` for
   `18 ≤ #A ≤ 32`.
3. **Unconditional explicit Sidon cardinality bound** `card_le_sidon_of_le_32` for `#A ≤ 32` in
   `{1, …, N}` (and `card_le_sidon_of_addDiam_lt_of_le_32` under `addDiam A + 1 ≤ N`).
4. **Unconditional weakened Sidon diameter bound** `addDiam_ge_sidon_weak_of_le_82` for
   `1 ≤ #A ≤ 82`.

## Main declarations

* `Papers.arxiv_2610_36207.lindstrom_addDiam_bound`: Lindström's boundary-telescoping diameter
  lower bound for finite Sidon sets in `ℤ`.
* `Papers.arxiv_2610_36207.addDiam_ge_sidon_of_le_32`,
  `Papers.arxiv_2610_36207.addDiam_ge_golomb_one_of_le_32`: unconditional Sidon diameter lower
  bound for `1 ≤ #A ≤ 32`.
* `Papers.arxiv_2610_36207.card_le_sidon_of_addDiam_lt_of_le_32`,
  `Papers.arxiv_2610_36207.card_le_sidon_of_le_32`,
  `Papers.arxiv_2610_36207.card_le_golomb_one_of_le_32`: unconditional Sidon cardinality upper
  bound for `#A ≤ 32`.
* `Papers.arxiv_2610_36207.addDiam_ge_sidon_weak_of_le_82`,
  `Papers.arxiv_2610_36207.addDiam_ge_golomb_one_weak_of_le_82`: unconditional weakened Sidon
  diameter lower bound for `1 ≤ #A ≤ 82`.

## Source correspondence

Corresponds to the small-cardinality Sidon regimes (`#A ≤ 32` and `#A ≤ 82`) of Corollary
`\label{cor:Sidon}`, Lemma `\label{lem:WT triples}`, and Claim `\label{claim:smallk0}` in
`main.tex` (`arXiv:2610.36207`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_36207

open Finset
open scoped Pointwise Finset

section LindstromTelescoping

private lemma two_mul_sum_range_succ (n : ℕ) :
    2 * ∑ i ∈ Finset.range n, (i + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, mul_add, ih]
    ring

private lemma sum_Ico_one_succ (m : ℕ) :
    ∑ r ∈ Finset.Ico 1 (m + 1), r = m * (m + 1) / 2 := by
  have h2 : 2 * ∑ r ∈ Finset.Ico 1 (m + 1), r = m * (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Finset.sum_Ico_succ_top (Nat.succ_le_succ (Nat.zero_le m)), mul_add, ih,
        Nat.succ_eq_add_one]
      ring
  set X := ∑ r ∈ Finset.Ico 1 (m + 1), r
  set Y := m * (m + 1)
  omega

private lemma sum_Ico_sub_eq (k m : ℕ) (hmk : m ≤ k) :
    ∑ r ∈ Finset.Ico 1 (m + 1), (k - r) = m * k - m * (m + 1) / 2 := by
  have hsum :
      (∑ r ∈ Finset.Ico 1 (m + 1), (k - r)) + ∑ r ∈ Finset.Ico 1 (m + 1), r = m * k := by
    rw [← Finset.sum_add_distrib]
    have hcongr : ∑ r ∈ Finset.Ico 1 (m + 1), (k - r + r) = ∑ _ ∈ Finset.Ico 1 (m + 1), k :=
      Finset.sum_congr rfl fun r hr ↦
        Nat.sub_add_cancel ((Nat.le_of_lt_succ (Finset.mem_Ico.mp hr).2).trans hmk)
    rw [hcongr, Finset.sum_const, Nat.card_Ico, Nat.add_sub_cancel, smul_eq_mul]
  rw [sum_Ico_one_succ] at hsum
  omega

private lemma card_mul_succ_div_two_le_sum {S : Finset ℕ} (hpos : ∀ x ∈ S, 1 ≤ x) :
    #S * (#S + 1) / 2 ≤ ∑ x ∈ S, x := by
  let e := S.orderEmbOfFin rfl
  have hlb : ∀ (i : ℕ) (hi : i < #S), i + 1 ≤ e ⟨i, hi⟩ := by
    intro i
    induction i with
    | zero =>
      intro hi
      exact hpos _ (orderEmbOfFin_mem S rfl ⟨0, hi⟩)
    | succ i ih =>
      intro hi
      have h1 := ih (Nat.lt_of_succ_lt hi)
      have hlt : e ⟨i, Nat.lt_of_succ_lt hi⟩ < e ⟨i + 1, hi⟩ :=
        e.strictMono (Fin.mk_lt_mk.mpr (Nat.lt_succ_self i))
      omega
  have himg : (Finset.univ : Finset (Fin #S)).image e = S := by
    ext x
    simp only [mem_image, mem_univ, true_and, ← Set.mem_range]
    rw [show (⇑e : Fin #S → ℕ) = ⇑(S.orderEmbOfFin rfl) from rfl, range_orderEmbOfFin]
    exact mem_coe
  have hsum_eq : ∑ x ∈ S, x = ∑ j : Fin #S, e j :=
    (congrArg (fun T : Finset ℕ ↦ ∑ x ∈ T, x) himg.symm).trans
      (Finset.sum_image fun _ _ _ _ h ↦ e.injective h)
  have hle : ∑ i ∈ Finset.range #S, (i + 1) ≤ ∑ j : Fin #S, e j := by
    rw [← Fin.sum_univ_eq_sum_range (fun i ↦ i + 1) #S]
    exact Finset.sum_le_sum fun j _ ↦ hlb j.1 j.2
  have h2 := two_mul_sum_range_succ #S
  rw [hsum_eq]
  set X := ∑ i ∈ Finset.range #S, (i + 1)
  set Y := #S * (#S + 1)
  omega

private lemma sidon_pair_sum_ge {A : Finset ℤ} (hS : Set.IsAddSidon (A : Set ℤ))
    {Q : Finset (ℕ × ℕ)} (hQ : ∀ p ∈ Q, p.1 < p.2 ∧ p.2 < #A) :
    let f : ℕ → ℤ := fun n ↦ if hn : n < #A then A.orderEmbOfFin rfl ⟨n, hn⟩ else 0
    ((#Q * (#Q + 1) / 2 : ℕ) : ℤ) ≤ ∑ p ∈ Q, (f p.2 - f p.1) := by
  intro f
  let d : ℕ × ℕ → ℕ := fun p ↦ (f p.2 - f p.1).toNat
  have hd_props (p : ℕ × ℕ) (hp : p ∈ Q) : 1 ≤ d p ∧ (d p : ℤ) = f p.2 - f p.1 := by
    obtain ⟨h12, h2k⟩ := hQ p hp
    have h1k : p.1 < #A := h12.trans h2k
    have hlt : f p.1 < f p.2 := by
      simp only [f, h1k, h2k, ↓reduceDIte]
      exact (A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr h12)
    dsimp [d]
    omega
  have hinj : Set.InjOn d (Q : Set (ℕ × ℕ)) := by
    intro p₁ hp₁ p₂ hp₂ hd_eq
    obtain ⟨h12₁, h2k₁⟩ := hQ p₁ hp₁
    obtain ⟨h12₂, h2k₂⟩ := hQ p₂ hp₂
    have h1k₁ : p₁.1 < #A := h12₁.trans h2k₁
    have h1k₂ : p₂.1 < #A := h12₂.trans h2k₂
    have hsub_eq : f p₁.2 - f p₁.1 = f p₂.2 - f p₂.1 := by
      rw [← (hd_props p₁ hp₁).2, ← (hd_props p₂ hp₂).2, hd_eq]
    simp only [f, h1k₁, h2k₁, h1k₂, h2k₂, ↓reduceDIte] at hsub_eq
    have hne : A.orderEmbOfFin rfl ⟨p₁.2, h2k₁⟩ ≠ A.orderEmbOfFin rfl ⟨p₁.1, h1k₁⟩ :=
      ((A.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr h12₁)).ne'
    obtain ⟨heq2, heq1⟩ := Set.isAddSidon_iff_sub_eq_sub.mp hS
      (orderEmbOfFin_mem A rfl _) (orderEmbOfFin_mem A rfl _)
      (orderEmbOfFin_mem A rfl _) (orderEmbOfFin_mem A rfl _) hne hsub_eq
    exact Prod.ext
      (congrArg Fin.val ((A.orderEmbOfFin rfl).injective heq1))
      (congrArg Fin.val ((A.orderEmbOfFin rfl).injective heq2))
  let S := Q.image d
  have hcard : #S = #Q := Finset.card_image_of_injOn hinj
  have hpos : ∀ x ∈ S, 1 ≤ x := by
    intro x hx
    rcases mem_image.mp hx with ⟨p, hp, rfl⟩
    exact (hd_props p hp).1
  have hlb := hcard ▸ card_mul_succ_div_two_le_sum hpos
  rw [Finset.sum_image hinj] at hlb
  have hcast : ((#Q * (#Q + 1) / 2 : ℕ) : ℤ) ≤ ∑ p ∈ Q, (d p : ℤ) := by exact_mod_cast hlb
  exact hcast.trans_eq (Finset.sum_congr rfl fun p hp ↦ (hd_props p hp).2)

private lemma sum_range_shift_sub (f : ℕ → ℤ) (n r : ℕ) :
    ∑ i ∈ Finset.range n, (f (i + r) - f i) =
      (∑ j ∈ Finset.Ico n (n + r), f j) - ∑ j ∈ Finset.range r, f j := by
  induction n with
  | zero =>
    rw [Finset.sum_range_zero, zero_add, ← Finset.range_eq_Ico, sub_self]
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    have htop := Finset.sum_Ico_succ_top (Nat.le_add_right n r) f
    have hbot := Finset.sum_eq_sum_Ico_succ_bot (by omega : n < n + r + 1) f
    rw [show n + 1 + r = n + r + 1 by omega]
    linarith

private lemma sum_range_rev_eq_Ico (f : ℕ → ℤ) {k r : ℕ} (hrk : r ≤ k) :
    ∑ t ∈ Finset.range r, f (k - 1 - t) = ∑ j ∈ Finset.Ico (k - r) k, f j := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.sum_range_succ, ih (by omega), show k - 1 - r = k - (r + 1) by omega]
    have hbot := Finset.sum_eq_sum_Ico_succ_bot (by omega : k - (r + 1) < k) f
    rw [show k - (r + 1) + 1 = k - r by omega] at hbot
    linarith

private lemma sum_shift_sub_eq_boundary (f : ℕ → ℤ) {k r : ℕ} (hr1 : 1 ≤ r) (hrk : r ≤ k) :
    ∑ i ∈ Finset.range (k - r), (f (i + r) - f i) =
      (r : ℤ) * (f (k - 1) - f 0) -
        ∑ t ∈ Finset.Ico 1 r, ((f t - f 0) + (f (k - 1) - f (k - 1 - t))) := by
  rw [sum_range_shift_sub f (k - r) r, Nat.sub_add_cancel hrk, ← sum_range_rev_eq_Ico f hrk,
    ← Finset.sum_sub_distrib]
  have hsplit : ∑ t ∈ Finset.range r, (f (k - 1 - t) - f t) =
      ∑ t ∈ Finset.range r,
        ((f (k - 1) - f 0) - ((f t - f 0) + (f (k - 1) - f (k - 1 - t)))) :=
    Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hsplit, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  congr 1
  rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < r)]
  simp

private lemma sum_Ico_Ico_shift (g : ℕ → ℤ) {m : ℕ} (hm : 1 ≤ m) :
    ∑ r ∈ Finset.Ico 1 (m + 1), ∑ t ∈ Finset.Ico 1 r, g t =
      ∑ s ∈ Finset.Ico 1 m, ∑ t ∈ Finset.Ico 1 (s + 1), g t := by
  induction m, hm using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
    rw [Finset.sum_Ico_succ_top (by omega : 1 ≤ m + 1) (fun r ↦ ∑ t ∈ Finset.Ico 1 r, g t),
      ih, Finset.sum_Ico_succ_top hm (fun s ↦ ∑ t ∈ Finset.Ico 1 (s + 1), g t)]

/-- **Lindström's boundary-telescoping inequality**: for any finite Sidon set `A : Finset ℤ` and
parameter `m : ℕ` with `1 ≤ m` and `2 * m ≤ #A`, setting `M = m * #A - m * (m + 1) / 2`,
`M * (M + 1) / 2 + ∑ s ∈ Finset.Ico 1 m, s * (2 * s + 1) ≤ (m * (m + 1) / 2) * addDiam A`. -/
theorem lindstrom_addDiam_bound {A : Finset ℤ} (hS : Set.IsAddSidon (A : Set ℤ))
    {m : ℕ} (hm : 1 ≤ m) (h2m : 2 * m ≤ #A) :
    (m * #A - m * (m + 1) / 2) * (m * #A - m * (m + 1) / 2 + 1) / 2 +
      ∑ s ∈ Finset.Ico 1 m, s * (2 * s + 1) ≤
      (m * (m + 1) / 2) * addDiam A := by
  set k := #A
  have hk_pos : 0 < k := by omega
  have hk1_lt : k - 1 < #A := Nat.sub_lt hk_pos zero_lt_one
  have hA_ne : A.Nonempty := Finset.card_pos.mp hk_pos
  have hmk : m ≤ k := by omega
  let f : ℕ → ℤ := fun n ↦ if hn : n < #A then A.orderEmbOfFin rfl ⟨n, hn⟩ else 0
  have hf_diam : f (k - 1) - f 0 = (addDiam A : ℤ) := by
    have hk0_lt : 0 < #A := hk_pos
    simp only [f, hk1_lt, hk0_lt, ↓reduceDIte]
    rw [orderEmbOfFin_last_eq_max' hA_ne, orderEmbOfFin_zero_eq_min' hA_ne, coe_addDiam hA_ne]
  let fiber (r : ℕ) : Finset (ℕ × ℕ) := (Finset.range (k - r)).image fun i ↦ (i, i + r)
  have hfib_disj : (↑(Finset.Ico 1 (m + 1)) : Set ℕ).PairwiseDisjoint fiber := by
    intro r₁ _ r₂ _ hne
    change Disjoint (fiber r₁) (fiber r₂)
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    rcases mem_image.mp hp₁ with ⟨i₁, _, rfl⟩
    rcases mem_image.mp hp₂ with ⟨i₂, _, heq⟩
    obtain ⟨rfl, h2⟩ := Prod.mk.inj heq
    exact hne (by omega)
  let P : Finset (ℕ × ℕ) := (Finset.Ico 1 (m + 1)).biUnion fiber
  have hP_card : #P = m * k - m * (m + 1) / 2 := by
    rw [Finset.card_biUnion hfib_disj]
    have hcongr : ∑ r ∈ Finset.Ico 1 (m + 1), #(fiber r) =
        ∑ r ∈ Finset.Ico 1 (m + 1), (k - r) := by
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).1), Finset.card_range]
    rw [hcongr, sum_Ico_sub_eq k m hmk]
  have hP_valid : ∀ p ∈ P, p.1 < p.2 ∧ p.2 < #A := by
    intro p hp
    rcases Finset.mem_biUnion.mp hp with ⟨r, hr, hpr⟩
    rcases mem_image.mp hpr with ⟨i, hi, rfl⟩
    have hr_mem := Finset.mem_Ico.mp hr
    have hi_lt := Finset.mem_range.mp hi
    exact ⟨by omega, by omega⟩
  have hP_lb := sidon_pair_sum_ge hS hP_valid
  dsimp only at hP_lb
  rw [hP_card] at hP_lb
  have hP_sum : ∑ p ∈ P, (f p.2 - f p.1) =
      ∑ r ∈ Finset.Ico 1 (m + 1), ∑ i ∈ Finset.range (k - r), (f (i + r) - f i) := by
    rw [Finset.sum_biUnion hfib_disj]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    exact Finset.sum_image fun _ _ _ _ h ↦ (Prod.mk.inj h).1
  have htele : ∑ r ∈ Finset.Ico 1 (m + 1), ∑ i ∈ Finset.range (k - r), (f (i + r) - f i) =
      ((m * (m + 1) / 2 : ℕ) : ℤ) * (addDiam A : ℤ) -
        ∑ s ∈ Finset.Ico 1 m,
          ∑ t ∈ Finset.Ico 1 (s + 1), ((f t - f 0) + (f (k - 1) - f (k - 1 - t))) := by
    have hcongr : ∑ r ∈ Finset.Ico 1 (m + 1), ∑ i ∈ Finset.range (k - r), (f (i + r) - f i) =
        ∑ r ∈ Finset.Ico 1 (m + 1),
          ((r : ℤ) * (f (k - 1) - f 0) -
            ∑ t ∈ Finset.Ico 1 r, ((f t - f 0) + (f (k - 1) - f (k - 1 - t)))) := by
      refine Finset.sum_congr rfl fun r hr ↦ ?_
      have hr_mem := Finset.mem_Ico.mp hr
      exact sum_shift_sub_eq_boundary f hr_mem.1 (by omega)
    rw [hcongr, Finset.sum_sub_distrib, ← Finset.sum_mul, hf_diam,
      sum_Ico_Ico_shift (fun t ↦ (f t - f 0) + (f (k - 1) - f (k - 1 - t))) hm]
    congr 2
    rw [← Nat.cast_sum, sum_Ico_one_succ]
  have hbdy_lb : ∀ s ∈ Finset.Ico 1 m,
      ((s * (2 * s + 1) : ℕ) : ℤ) ≤
        ∑ t ∈ Finset.Ico 1 (s + 1), ((f t - f 0) + (f (k - 1) - f (k - 1 - t))) := by
    intro s hs
    have hs_mem := Finset.mem_Ico.mp hs
    let L : Finset (ℕ × ℕ) := (Finset.Ico 1 (s + 1)).image fun t ↦ (0, t)
    let R : Finset (ℕ × ℕ) := (Finset.Ico 1 (s + 1)).image fun t ↦ (k - 1 - t, k - 1)
    have hL_inj : Set.InjOn (fun t : ℕ ↦ (0, t)) (Finset.Ico 1 (s + 1)) :=
      fun _ _ _ _ h ↦ (Prod.mk.inj h).2
    have hR_inj : Set.InjOn (fun t : ℕ ↦ (k - 1 - t, k - 1)) (Finset.Ico 1 (s + 1)) := by
      intro t₁ ht₁ t₂ ht₂ h
      have h1 := (Finset.mem_Ico.mp ht₁).2
      have h2 := (Finset.mem_Ico.mp ht₂).2
      have heq := (Prod.mk.inj h).1
      omega
    have hdisj : Disjoint L R := by
      rw [Finset.disjoint_left]
      intro p hpL hpR
      rcases mem_image.mp hpL with ⟨t₁, _, rfl⟩
      rcases mem_image.mp hpR with ⟨t₂, ht₂, heq⟩
      have ht₂_lt := (Finset.mem_Ico.mp ht₂).2
      have h0 := (Prod.mk.inj heq).1
      omega
    let Q := L ∪ R
    have hQ_card : #Q = 2 * s := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hL_inj,
        Finset.card_image_of_injOn hR_inj, Nat.card_Ico]
      omega
    have hQ_valid : ∀ p ∈ Q, p.1 < p.2 ∧ p.2 < #A := by
      intro p hp
      rcases mem_union.mp hp with hpL | hpR
      · rcases mem_image.mp hpL with ⟨t, ht, rfl⟩
        have ht_mem := Finset.mem_Ico.mp ht
        exact ⟨by omega, by omega⟩
      · rcases mem_image.mp hpR with ⟨t, ht, rfl⟩
        have ht_mem := Finset.mem_Ico.mp ht
        exact ⟨by omega, by omega⟩
    have hQ_lb := sidon_pair_sum_ge hS hQ_valid
    dsimp only at hQ_lb
    have h2s : 2 * s * (2 * s + 1) / 2 = s * (2 * s + 1) := by
      set Y := s * (2 * s + 1)
      have hmul : 2 * s * (2 * s + 1) = 2 * Y := by dsimp [Y]; ring
      omega
    rw [hQ_card, h2s] at hQ_lb
    have hQ_sum : ∑ p ∈ Q, (f p.2 - f p.1) =
        ∑ t ∈ Finset.Ico 1 (s + 1), ((f t - f 0) + (f (k - 1) - f (k - 1 - t))) := by
      rw [Finset.sum_union hdisj, Finset.sum_image hL_inj, Finset.sum_image hR_inj,
        ← Finset.sum_add_distrib]
    rwa [hQ_sum] at hQ_lb
  have hbdy_tot : ((∑ s ∈ Finset.Ico 1 m, s * (2 * s + 1) : ℕ) : ℤ) ≤
      ∑ s ∈ Finset.Ico 1 m,
        ∑ t ∈ Finset.Ico 1 (s + 1), ((f t - f 0) + (f (k - 1) - f (k - 1 - t))) := by
    rw [Nat.cast_sum]
    exact Finset.sum_le_sum hbdy_lb
  rw [hP_sum, htele] at hP_lb
  have htot_Z : (((m * k - m * (m + 1) / 2) * (m * k - m * (m + 1) / 2 + 1) / 2 +
      ∑ s ∈ Finset.Ico 1 m, s * (2 * s + 1) : ℕ) : ℤ) ≤
      (((m * (m + 1) / 2) * addDiam A : ℕ) : ℤ) := by
    rw [Nat.cast_add, Nat.cast_mul]
    linarith
  exact Int.ofNat_le.mp htot_Z

end LindstromTelescoping

section SmallSidonDiameter

private lemma sidon_rhs_le_of_sqrt_le {k : ℕ} {U D : ℝ} (hk : 1 ≤ k) (hU : 0 < U)
    (hsqrt : (k : ℝ) ≤ U ^ 2)
    (hle : (k : ℝ) ^ 2 * (1 / (1 + 0.945 / U) - 0.945 / U) - 1 ≤ D) :
    (k : ℝ) ^ 2 * (1 / (1 + 0.945 / Real.sqrt (k : ℝ)) - 0.945 / Real.sqrt (k : ℝ)) - 1 ≤ D := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hr_pos : 0 < Real.sqrt (k : ℝ) := Real.sqrt_pos.mpr hk_pos
  have hr_le : Real.sqrt (k : ℝ) ≤ U := Real.sqrt_le_iff.mpr ⟨hU.le, hsqrt⟩
  have hdiv : 0.945 / U ≤ 0.945 / Real.sqrt (k : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) hr_pos hr_le
  have hinv : 1 / (1 + 0.945 / Real.sqrt (k : ℝ)) ≤ 1 / (1 + 0.945 / U) :=
    one_div_le_one_div_of_le (by positivity) (by linarith)
  have hdiff : 1 / (1 + 0.945 / Real.sqrt (k : ℝ)) - 0.945 / Real.sqrt (k : ℝ) ≤
      1 / (1 + 0.945 / U) - 0.945 / U := by linarith
  have hmul :
      (k : ℝ) ^ 2 * (1 / (1 + 0.945 / Real.sqrt (k : ℝ)) - 0.945 / Real.sqrt (k : ℝ)) - 1 ≤
        (k : ℝ) ^ 2 * (1 / (1 + 0.945 / U) - 0.945 / U) - 1 := by gcongr
  exact hmul.trans hle

private lemma addDiam_ge_of_lindstrom {A : Finset ℤ} (hS : Set.IsAddSidon (A : Set ℤ))
    {k m D : ℕ} (hk : #A = k) (hm1 : 1 ≤ m) (h2m : 2 * m ≤ k)
    (hnat : (m * (m + 1) / 2) * (D - 1) <
      (m * k - m * (m + 1) / 2) * (m * k - m * (m + 1) / 2 + 1) / 2 +
        ∑ s ∈ Finset.Ico 1 m, s * (2 * s + 1)) :
    D ≤ addDiam A := by
  have hlind := lindstrom_addDiam_bound hS hm1 (hk ▸ h2m)
  rw [hk] at hlind
  by_contra! hlt
  have hle : addDiam A ≤ D - 1 := by omega
  have hmul : (m * (m + 1) / 2) * addDiam A ≤ (m * (m + 1) / 2) * (D - 1) :=
    Nat.mul_le_mul_left _ hle
  omega

private lemma sidon_lindstrom_diam_step {A : Finset ℤ} (hS : Set.IsAddSidon (A : Set ℤ))
    {k m D : ℕ} {U : ℝ} (hk : #A = k) (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (h2m : 2 * m ≤ k)
    (hU : 0 < U) (hsqrt : (k : ℝ) ≤ U ^ 2)
    (hnat : (m * (m + 1) / 2) * (D - 1) <
      (m * k - m * (m + 1) / 2) * (m * k - m * (m + 1) / 2 + 1) / 2 +
        ∑ s ∈ Finset.Ico 1 m, s * (2 * s + 1))
    (hreal : (k : ℝ) ^ 2 * (1 / (1 + 0.945 / U) - 0.945 / U) - 1 ≤ (D : ℝ)) :
    (k : ℝ) ^ 2 * (1 / (1 + 0.945 / Real.sqrt (k : ℝ)) - 0.945 / Real.sqrt (k : ℝ)) - 1 ≤
      (addDiam A : ℝ) := by
  have hD_le : D ≤ addDiam A := addDiam_ge_of_lindstrom hS hk hm1 h2m hnat
  have hD_real : (D : ℝ) ≤ (addDiam A : ℝ) := by exact_mod_cast hD_le
  exact (sidon_rhs_le_of_sqrt_le hk1 hU hsqrt hreal).trans hD_real

/-- Unconditional small-cardinality Sidon diameter lower bound: for any finite Sidon set
`A : Finset ℤ` with `1 ≤ #A ≤ 32`,
`(#A : ℝ) ^ 2 * (1 / (1 + 0.945 / √(#A)) - 0.945 / √(#A)) - 1 ≤ (addDiam A : ℝ)`. -/
theorem addDiam_ge_sidon_of_le_32 {A : Finset ℤ} (hA1 : 1 ≤ #A) (hA32 : #A ≤ 32)
    (hS : Set.IsAddSidon (A : Set ℤ)) :
    (#A : ℝ) ^ 2 * (1 / (1 + 0.945 / Real.sqrt (#A : ℝ)) - 0.945 / Real.sqrt (#A : ℝ)) - 1 ≤
      (addDiam A : ℝ) := by
  rcases eq_or_lt_of_le hA1 with h1 | h2
  · have hD0 : (0 : ℝ) ≤ (addDiam A : ℝ) := Nat.cast_nonneg _
    rw [← h1]; norm_num; linarith
  · rcases le_or_gt #A 17 with h17 | h18
    · have hG : IsAddGolomb 1 (A : Set ℤ) := (isAddGolomb_one_iff_isAddSidon _).mpr hS
      have hcmt := addDiam_ge_caicedoMartosTrujillo (γ := 1) le_rfl (by omega) hG
      set r : ℝ := Real.sqrt (#A : ℝ)
      have hr_ge : (7 / 5 : ℝ) ≤ r := Real.le_sqrt_of_sq_le
        (by linarith [show (2 : ℝ) ≤ (#A : ℝ) by exact_mod_cast h2,
          show ((7 / 5 : ℝ) ^ 2) ≤ 2 by norm_num])
      have hr_le : r ≤ 33 / 8 := Real.sqrt_le_iff.mpr
        ⟨by norm_num, by linarith [show (#A : ℝ) ≤ 17 by exact_mod_cast h17,
          show (17 : ℝ) ≤ (33 / 8 : ℝ) ^ 2 by norm_num]⟩
      have hr_pos : 0 < r := by linarith
      have hk_eq : (#A : ℝ) = r ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg #A)).symm
      have hkr_eq : (#A : ℝ) ^ (3 / 2 : ℝ) = r ^ 3 := rpow_three_halves (Nat.cast_nonneg #A)
      let u : ℝ := r - 7 / 5
      let v : ℝ := 33 / 8 - r
      have hu : 0 ≤ u := sub_nonneg.mpr hr_ge
      have hv : 0 ≤ v := sub_nonneg.mpr hr_le
      have hbern : (109 / 40 : ℝ) ^ 4 *
          ((r + 0.945) * (r ^ 2 + r - 1 - 0.11 * r ^ 3) - 0.945 ^ 2 * r ^ 3) =
          (11879623 / 5000000 : ℝ) * v ^ 4 + (838103479 / 40000000 : ℝ) * u * v ^ 3 +
            (3426150913 / 64000000 : ℝ) * u ^ 2 * v ^ 2 +
            (4230114277 / 102400000 : ℝ) * u ^ 3 * v + (5885427 / 20480000 : ℝ) * u ^ 4 := by
        dsimp [u, v]; ring
      have hpoly_nn : 0 ≤ (r + 0.945) * (r ^ 2 + r - 1 - 0.11 * r ^ 3) - 0.945 ^ 2 * r ^ 3 := by
        have hpos : 0 ≤ (109 / 40 : ℝ) ^ 4 *
            ((r + 0.945) * (r ^ 2 + r - 1 - 0.11 * r ^ 3) - 0.945 ^ 2 * r ^ 3) := by
          rw [hbern]; positivity
        nlinarith [show (0 : ℝ) < (109 / 40 : ℝ) ^ 4 by norm_num]
      have hrc_pos : 0 < r + 0.945 := by linarith
      have hdiff_id : r ^ 4 - 2 * r ^ 3 + r ^ 2 + r - 2 -
          (r ^ 4 * (1 / (1 + 0.945 / r) - 0.945 / r) - 1) =
          ((r + 0.945) * (r ^ 2 + r - 1 - 0.11 * r ^ 3) - 0.945 ^ 2 * r ^ 3) / (r + 0.945) := by
        field_simp [hr_pos.ne', hrc_pos.ne']; ring
      have hcmp : r ^ 4 * (1 / (1 + 0.945 / r) - 0.945 / r) - 1 ≤
          r ^ 4 - 2 * r ^ 3 + r ^ 2 + r - 2 := by
        linarith [div_nonneg hpoly_nn hrc_pos.le]
      rw [hkr_eq, hk_eq, Nat.cast_one, div_one] at hcmt
      have htarget : (#A : ℝ) ^ 2 * (1 / (1 + 0.945 / r) - 0.945 / r) - 1 =
          r ^ 4 * (1 / (1 + 0.945 / r) - 0.945 / r) - 1 := by rw [hk_eq]; ring
      rw [htarget]; linarith
    · generalize hk : #A = k at h18 hA32 ⊢
      interval_cases k
      · exact sidon_lindstrom_diam_step hS hk (by omega) (m := 3) (D := 199) (U := 17 / 4)
          (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by norm_num)
      · exact sidon_lindstrom_diam_step hS hk (by omega) (m := 4) (D := 225) (U := 9 / 2)
          (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by norm_num)
      · exact sidon_lindstrom_diam_step hS hk (by omega) (m := 4) (D := 252) (U := 9 / 2)
          (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by norm_num)
      · exact sidon_lindstrom_diam_step hS hk (by omega) (m := 4) (D := 281) (U := 19 / 4)
          (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by norm_num)
      · exact sidon_lindstrom_diam_step hS hk (by omega) (m := 4) (D := 312) (U := 19 / 4)
          (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by norm_num)
      · exact sidon_lindstrom_diam_step hS hk (by omega) (m := 4) (D := 344) (U := 5)
          (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by norm_num)
      · exact sidon_lindstrom_diam_step hS hk (by omega) (m := 4) (D := 378) (U := 5)
          (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by norm_num)
      · exact sidon_lindstrom_diam_step hS hk (by omega) (m := 4) (D := 413) (U := 5)
          (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by norm_num)
      · exact sidon_lindstrom_diam_step hS hk (by omega) (m := 4) (D := 450) (U := 26 / 5)
          (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by norm_num)
      · exact sidon_lindstrom_diam_step hS hk (by omega) (m := 4) (D := 489) (U := 21 / 4)
          (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by norm_num)
      · exact sidon_lindstrom_diam_step hS hk (by omega) (m := 5) (D := 530) (U := 27 / 5)
          (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by norm_num)
      · exact sidon_lindstrom_diam_step hS hk (by omega) (m := 5) (D := 573) (U := 11 / 2)
          (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by norm_num)
      · exact sidon_lindstrom_diam_step hS hk (by omega) (m := 5) (D := 617) (U := 11 / 2)
          (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by norm_num)
      · exact sidon_lindstrom_diam_step hS hk (by omega) (m := 5) (D := 663) (U := 28 / 5)
          (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by norm_num)
      · exact sidon_lindstrom_diam_step hS hk (by omega) (m := 5) (D := 711) (U := 23 / 4)
          (by omega) (by omega) (by norm_num) (by norm_num) (by decide) (by norm_num)

/-- Convenience `IsAddGolomb 1` form of `addDiam_ge_sidon_of_le_32`. -/
theorem addDiam_ge_golomb_one_of_le_32 {A : Finset ℤ} (hA1 : 1 ≤ #A) (hA32 : #A ≤ 32)
    (hG : IsAddGolomb 1 (A : Set ℤ)) :
    (#A : ℝ) ^ 2 * (1 / (1 + 0.945 / Real.sqrt (#A : ℝ)) - 0.945 / Real.sqrt (#A : ℝ)) - 1 ≤
      (addDiam A : ℝ) :=
  addDiam_ge_sidon_of_le_32 hA1 hA32 ((isAddGolomb_one_iff_isAddSidon _).mp hG)

end SmallSidonDiameter

section SmallSidonCardinality

private lemma sidon_card_lindstrom_step {A : Finset ℤ} {N : ℕ}
    (hS : Set.IsAddSidon (A : Set ℤ)) (hDN : addDiam A + 1 ≤ N)
    {k m D : ℕ} {L Q : ℝ} (hk : #A = k) (hm1 : 1 ≤ m) (h2m : 2 * m ≤ k)
    (hnat : (m * (m + 1) / 2) * (D - 1) <
      (m * k - m * (m + 1) / 2) * (m * k - m * (m + 1) / 2 + 1) / 2 +
        ∑ s ∈ Finset.Ico 1 m, s * (2 * s + 1))
    (hL2 : L ^ 2 ≤ (D : ℝ) + 1) (hQ0 : 0 ≤ Q) (hQ4 : Q ^ 4 ≤ (D : ℝ) + 1)
    (hsum : (k : ℝ) ≤ L + 0.945 * Q + 0.447) :
    (k : ℝ) ≤ Real.sqrt (N : ℝ) + 0.945 * (N : ℝ) ^ (1 / 4 : ℝ) + 0.447 := by
  have hD_le : D ≤ addDiam A := addDiam_ge_of_lindstrom hS hk hm1 h2m hnat
  have hDN_real : (D : ℝ) + 1 ≤ (N : ℝ) := by
    exact_mod_cast (Nat.add_le_add_right hD_le 1).trans hDN
  have hL_sqrt : L ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le (hL2.trans hDN_real)
  have hQ_rpow : Q ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
    have hQ_eq : Q = (Q ^ 4) ^ (1 / 4 : ℝ) := by
      rw [← Real.rpow_natCast Q 4, ← Real.rpow_mul hQ0]
      norm_num
    rw [hQ_eq]
    exact Real.rpow_le_rpow (pow_nonneg hQ0 4) (hQ4.trans hDN_real) (by norm_num)
  linarith

/-- Unconditional small-cardinality Sidon upper bound under `addDiam A + 1 ≤ N`: for any Sidon set
`A : Finset ℤ` with `1 ≤ #A ≤ 32` and `addDiam A + 1 ≤ N`,
`(#A : ℝ) ≤ √N + 0.945 * N ^ (1 / 4) + 0.447`. -/
theorem card_le_sidon_of_addDiam_lt_of_le_32 {A : Finset ℤ} {N : ℕ}
    (hA1 : 1 ≤ #A) (hA32 : #A ≤ 32) (hS : Set.IsAddSidon (A : Set ℤ))
    (hDN : addDiam A + 1 ≤ N) :
    (#A : ℝ) ≤ Real.sqrt (N : ℝ) + 0.945 * (N : ℝ) ^ (1 / 4 : ℝ) + 0.447 := by
  rcases eq_or_lt_of_le hA1 with h1 | h2
  · have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 1 ≤ N)
    have hsqrt1 : (1 : ℝ) ≤ Real.sqrt (N : ℝ) := Real.le_sqrt_of_sq_le (by linarith)
    have hrpow0 : (0 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    rw [← h1, Nat.cast_one]
    linarith
  · generalize hk : #A = k at h2 hA32 ⊢
    interval_cases k
    · exact sidon_card_lindstrom_step hS hDN (m := 1) (D := 1) (L := 1) (Q := 1)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 1) (D := 3) (L := 2) (Q := 1)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 1) (D := 6) (L := 5 / 2) (Q := 3 / 2)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 2) (D := 11) (L := 13 / 4) (Q := 7 / 4)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 2) (D := 16) (L := 4) (Q := 2)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 2) (D := 23) (L := 19 / 4) (Q := 2)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 2) (D := 32) (L := 11 / 2) (Q := 9 / 4)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 2) (D := 41) (L := 25 / 4) (Q := 5 / 2)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 3) (D := 53) (L := 29 / 4) (Q := 5 / 2)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 3) (D := 66) (L := 8) (Q := 11 / 4)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 3) (D := 80) (L := 9) (Q := 3)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 3) (D := 96) (L := 39 / 4) (Q := 3)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 3) (D := 114) (L := 21 / 2) (Q := 13 / 4)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 3) (D := 133) (L := 23 / 2) (Q := 13 / 4)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 3) (D := 153) (L := 49 / 4) (Q := 7 / 2)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 3) (D := 175) (L := 53 / 4) (Q := 7 / 2)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 3) (D := 199) (L := 113 / 8) (Q := 15 / 4)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 4) (D := 225) (L := 15) (Q := 19 / 5)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 4) (D := 252) (L := 159 / 10) (Q := 39 / 10)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 4) (D := 281) (L := 67 / 4) (Q := 81 / 20)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 4) (D := 312) (L := 88 / 5) (Q := 21 / 5)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 4) (D := 344) (L := 37 / 2) (Q := 43 / 10)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 4) (D := 378) (L := 97 / 5) (Q := 22 / 5)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 4) (D := 413) (L := 508 / 25) (Q := 112 / 25)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 4) (D := 450) (L := 849 / 40) (Q := 23 / 5)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 4) (D := 489) (L := 177 / 8) (Q := 47 / 10)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 5) (D := 530) (L := 576 / 25) (Q := 24 / 5)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 5) (D := 573) (L := 479 / 20) (Q := 39 / 8)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 5) (D := 617) (L := 497 / 20) (Q := 249 / 50)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 5) (D := 663) (L := 5153 / 200) (Q := 203 / 40)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    · exact sidon_card_lindstrom_step hS hDN (m := 5) (D := 711) (L := 667 / 25) (Q := 129 / 25)
        hk (by omega) (by omega) (by decide) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Unconditional small-cardinality Sidon upper bound in `{1, …, N}`: for any Sidon set
`A : Finset ℤ` with `#A ≤ 32` and `∀ a ∈ A, 1 ≤ a ∧ a ≤ (N : ℤ)`,
`(#A : ℝ) ≤ √N + 0.945 * N ^ (1 / 4) + 0.447`. -/
theorem card_le_sidon_of_le_32 {A : Finset ℤ} {N : ℕ} (hA32 : #A ≤ 32)
    (hS : Set.IsAddSidon (A : Set ℤ)) (hAN : ∀ a ∈ A, 1 ≤ a ∧ a ≤ (N : ℤ)) :
    (#A : ℝ) ≤ Real.sqrt (N : ℝ) + 0.945 * (N : ℝ) ^ (1 / 4 : ℝ) + 0.447 := by
  rcases Nat.eq_zero_or_pos #A with h0 | hpos
  · rw [h0, Nat.cast_zero]
    have hsqrt0 : 0 ≤ Real.sqrt (N : ℝ) := Real.sqrt_nonneg _
    have hrpow0 : 0 ≤ (N : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg (Nat.cast_nonneg N) _
    linarith
  · have hA_ne : A.Nonempty := Finset.card_pos.mp hpos
    have hmin : 1 ≤ A.min' hA_ne := (hAN _ (A.min'_mem hA_ne)).1
    have hmax : A.max' hA_ne ≤ (N : ℤ) := (hAN _ (A.max'_mem hA_ne)).2
    have hdiam := coe_addDiam hA_ne
    have hDN : addDiam A + 1 ≤ N := by omega
    exact card_le_sidon_of_addDiam_lt_of_le_32 hpos hA32 hS hDN

/-- Convenience `IsAddGolomb 1` form of `card_le_sidon_of_le_32`. -/
theorem card_le_golomb_one_of_le_32 {A : Finset ℤ} {N : ℕ} (hA32 : #A ≤ 32)
    (hG : IsAddGolomb 1 (A : Set ℤ)) (hAN : ∀ a ∈ A, 1 ≤ a ∧ a ≤ (N : ℤ)) :
    (#A : ℝ) ≤ Real.sqrt (N : ℝ) + 0.945 * (N : ℝ) ^ (1 / 4 : ℝ) + 0.447 :=
  card_le_sidon_of_le_32 hA32 ((isAddGolomb_one_iff_isAddSidon _).mp hG) hAN

end SmallSidonCardinality

section WeakSmallSidon

/-- Unconditional weakened small-cardinality Sidon diameter lower bound: for any finite Sidon set
`A : Finset ℤ` with `1 ≤ #A ≤ 82`, `(#A : ℝ) ^ 2 - 1.89 * (#A : ℝ) ^ (3 / 2 : ℝ) ≤ (addDiam A : ℝ)`.
-/
theorem addDiam_ge_sidon_weak_of_le_82 {A : Finset ℤ} (hA1 : 1 ≤ #A) (hA82 : #A ≤ 82)
    (hS : Set.IsAddSidon (A : Set ℤ)) :
    (#A : ℝ) ^ 2 - 1.89 * (#A : ℝ) ^ (3 / 2 : ℝ) ≤ (addDiam A : ℝ) := by
  rcases eq_or_lt_of_le hA1 with h1 | h2
  · have hD0 : (0 : ℝ) ≤ (addDiam A : ℝ) := Nat.cast_nonneg _
    rw [← h1]; norm_num; linarith
  · have hG : IsAddGolomb 1 (A : Set ℤ) := (isAddGolomb_one_iff_isAddSidon _).mpr hS
    have hcmt := addDiam_ge_caicedoMartosTrujillo (γ := 1) le_rfl (by omega) hG
    rw [Nat.cast_one, div_one] at hcmt
    set r : ℝ := Real.sqrt (#A : ℝ)
    have hr0 : 0 ≤ r := Real.sqrt_nonneg _
    have hk_eq : (#A : ℝ) = r ^ 2 := (Real.sq_sqrt (Nat.cast_nonneg #A)).symm
    have hkr_eq : (#A : ℝ) ^ (3 / 2 : ℝ) = r ^ 3 := rpow_three_halves (Nat.cast_nonneg #A)
    rw [hkr_eq, hk_eq] at hcmt ⊢
    have hdiff_nn : 0 ≤ r ^ 2 + r - 2 - 0.11 * r ^ 3 := by
      rcases lt_or_ge #A 4 with hlt4 | hge4
      · have h23 : #A = 2 ∨ #A = 3 := by omega
        rcases h23 with h_eq2 | h_eq3
        · have hr2 : r ^ 2 = 2 := by rw [← hk_eq, h_eq2]; norm_num
          have hr3 : r ^ 3 = 2 * r := by rw [pow_succ', hr2, mul_comm]
          rw [hr2, hr3]; nlinarith [hr0]
        · have hr2 : r ^ 2 = 3 := by rw [← hk_eq, h_eq3]; norm_num
          have hr_le2 : r ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by rw [h_eq3]; norm_num⟩
          have hr3 : r ^ 3 = 3 * r := by rw [pow_succ', hr2, mul_comm]
          rw [hr2, hr3]; nlinarith [hr0]
      · have hr_ge2 : 2 ≤ r := Real.le_sqrt_of_sq_le (by exact_mod_cast hge4)
        have hr_le : r ≤ 100 / 11 := Real.sqrt_le_iff.mpr
          ⟨by norm_num, by linarith [show (#A : ℝ) ≤ 82 by exact_mod_cast hA82,
            show (82 : ℝ) ≤ (100 / 11 : ℝ) ^ 2 by norm_num]⟩
        have hid : r ^ 2 + r - 2 - 0.11 * r ^ 3 = r ^ 2 * (1 - 0.11 * r) + (r - 2) := by ring
        rw [hid]
        have h1 : 0 ≤ 1 - 0.11 * r := by linarith
        nlinarith [sq_nonneg r]
    linarith

/-- Convenience `IsAddGolomb 1` form of `addDiam_ge_sidon_weak_of_le_82`. -/
theorem addDiam_ge_golomb_one_weak_of_le_82 {A : Finset ℤ} (hA1 : 1 ≤ #A) (hA82 : #A ≤ 82)
    (hG : IsAddGolomb 1 (A : Set ℤ)) :
    (#A : ℝ) ^ 2 - 1.89 * (#A : ℝ) ^ (3 / 2 : ℝ) ≤ (addDiam A : ℝ) :=
  addDiam_ge_sidon_weak_of_le_82 hA1 hA82 ((isAddGolomb_one_iff_isAddSidon _).mp hG)

end WeakSmallSidon

end Papers.arxiv_2610_36207
