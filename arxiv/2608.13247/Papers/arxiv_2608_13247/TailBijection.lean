module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishna Menon, "Gamma-positivity for
   octopuses: a bijective proof", arXiv:2608.13247, https://arxiv.org/abs/2608.13247v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Krishna Menon,
"Gamma-positivity for octopuses: a bijective proof", arXiv:2608.13247 (v1),
https://arxiv.org/abs/2608.13247v1. Original paper copyright (c) 2026 Krishna Menon,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2608_13247/README.md.
-/

public import PaperLib.Combinatorics.LatticePolytope.ArborPolytope

import Mathlib.Order.Interval.Finset.Nat

/-!
# Computable Cumulative Partial-Sum Tail Bijection

This module formalizes the cumulative partial-sum tail bijection from Sections 2 and 3 of Krishna
Menon, *"Gamma-positivity for octopuses: a bijective proof"*, `arXiv:2608.13247v1`:

* `Papers.arxiv_2608_13247.TailTuple n k M`: natural-number tuples $f : \mathrm{Fin}\, n \to
  \mathbb{N}$ vanishing on $\{i \in \mathrm{Fin}\, n \mid i < k\}$ with $\sum_i f_i \le M$.
* `Papers.arxiv_2608_13247.RedCirclePair n k A`: equinumerous pairs `(redDots, redLabels)` of
  subsets of `Fin n` with `redDots ⊆ A`, every label in `redLabels` satisfying `k ≤ i.1`, and
  `redLabels.card = redDots.card`.
* `Papers.arxiv_2608_13247.tailTupleEquivRedPairs`: explicit computable equivalence
  `TailTuple n k A.card ≃ RedCirclePair n k A` matching the 1-based rank of each red-circled dot in
  `A` with the cumulative partial sum $\sum_{j \le i} f_j$ at a nonzero tail index `i`.

## Main declarations

- `Papers.arxiv_2608_13247.TailTuple`, `Papers.arxiv_2608_13247.TailTuple.ext`,
  `Papers.arxiv_2608_13247.TailTuple.apply_eq_zero_of_lt`,
  `Papers.arxiv_2608_13247.TailTuple.sum_le`
- `Papers.arxiv_2608_13247.RedCirclePair`, `Papers.arxiv_2608_13247.RedCirclePair.ext`,
  `Papers.arxiv_2608_13247.RedCirclePair.fst_subset`,
  `Papers.arxiv_2608_13247.RedCirclePair.le_of_mem_snd`,
  `Papers.arxiv_2608_13247.RedCirclePair.card_snd_eq_card_fst`
- `Papers.arxiv_2608_13247.tailTupleEquivRedPairs`,
  `Papers.arxiv_2608_13247.snd_tailTupleEquivRedPairs`,
  `Papers.arxiv_2608_13247.card_fst_tailTupleEquivRedPairs`,
  `Papers.arxiv_2608_13247.mem_fst_tailTupleEquivRedPairs_iff`,
  `Papers.arxiv_2608_13247.symm_tailTupleEquivRedPairs_ne_zero_iff`,
  `Papers.arxiv_2608_13247.symm_tailTupleEquivRedPairs_eq_zero_iff`

## Source correspondence

- `arXiv:2608.13247v1`, Section 2 (`\label{proofsec}`, red-circle placement via
  cumulative sums) and Section 3 (`\label{lopsec}`, red-circle placement on unboxed/uncircled
  dots): `TailTuple`, `RedCirclePair`, `tailTupleEquivRedPairs`, and their API lemmas.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2608_13247

section TailBijection

/-- Tail tuple $(f_i)_{i \in \mathrm{Fin}\, n}$ of natural numbers vanishing on $\{i \mid i < k\}$
with total sum $\sum_i f_i \le M$. -/
abbrev TailTuple (n k M : ℕ) : Type :=
  {f : Fin n → ℕ // (∀ i : Fin n, i.1 < k → f i = 0) ∧ ∑ i : Fin n, f i ≤ M}

/-- Extensionality for `TailTuple`. -/
theorem TailTuple.ext {n k M : ℕ} {f g : TailTuple n k M} (h : ∀ i : Fin n, f.1 i = g.1 i) :
    f = g :=
  Subtype.ext (funext h)

/-- Every `TailTuple n k M` vanishes at indices `i.1 < k`. -/
theorem TailTuple.apply_eq_zero_of_lt {n k M : ℕ} (f : TailTuple n k M) {i : Fin n}
    (hi : i.1 < k) : f.1 i = 0 :=
  f.2.1 i hi

/-- The coordinate sum of any `TailTuple n k M` is bounded above by `M`. -/
theorem TailTuple.sum_le {n k M : ℕ} (f : TailTuple n k M) : ∑ i : Fin n, f.1 i ≤ M :=
  f.2.2

/-- Pair `(redDots, redLabels)` of subsets of `Fin n` with `redDots ⊆ A`, every label in
`redLabels` satisfying `k ≤ i.1`, and `redLabels.card = redDots.card`. -/
abbrev RedCirclePair (n k : ℕ) (A : Finset (Fin n)) : Type :=
  {p : Finset (Fin n) × Finset (Fin n) //
    p.1 ⊆ A ∧ (∀ i ∈ p.2, k ≤ i.1) ∧ p.2.card = p.1.card}

/-- Extensionality for `RedCirclePair`. -/
theorem RedCirclePair.ext {n k : ℕ} {A : Finset (Fin n)} {p q : RedCirclePair n k A}
    (h₁ : p.1.1 = q.1.1) (h₂ : p.1.2 = q.1.2) : p = q :=
  Subtype.ext (Prod.ext h₁ h₂)

/-- The red-circled dots of `p : RedCirclePair n k A` form a subset of `A`. -/
theorem RedCirclePair.fst_subset {n k : ℕ} {A : Finset (Fin n)} (p : RedCirclePair n k A) :
    p.1.1 ⊆ A :=
  p.2.1

/-- Every red-circled label `i ∈ p.1.2` satisfies `k ≤ i.1`. -/
theorem RedCirclePair.le_of_mem_snd {n k : ℕ} {A : Finset (Fin n)} (p : RedCirclePair n k A)
    {i : Fin n} (hi : i ∈ p.1.2) : k ≤ i.1 :=
  p.2.2.1 i hi

/-- The number of red-circled labels equals the number of red-circled dots. -/
theorem RedCirclePair.card_snd_eq_card_fst {n k : ℕ} {A : Finset (Fin n)}
    (p : RedCirclePair n k A) : p.1.2.card = p.1.1.card :=
  p.2.2.2

private def rankIn {n : ℕ} (S : Finset (Fin n)) (x : Fin n) : ℕ :=
  (S.filter (· ≤ x)).card

private lemma rankIn_pos {n : ℕ} {S : Finset (Fin n)} {x : Fin n} (hx : x ∈ S) :
    1 ≤ rankIn S x :=
  Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨hx, le_rfl⟩⟩

private lemma rankIn_le_card {n : ℕ} (S : Finset (Fin n)) (x : Fin n) :
    rankIn S x ≤ S.card :=
  Finset.card_filter_le S _

private lemma rankIn_strictMonoOn {n : ℕ} {S : Finset (Fin n)} {x y : Fin n}
    (hy : y ∈ S) (hxy : x < y) : rankIn S x < rankIn S y := by
  refine Finset.card_lt_card ⟨fun z hz ↦ ?_, fun hsub ↦ ?_⟩
  · rw [Finset.mem_filter] at hz ⊢
    exact ⟨hz.1, hz.2.trans hxy.le⟩
  · have hy_mem : y ∈ S.filter (· ≤ y) := Finset.mem_filter.mpr ⟨hy, le_rfl⟩
    have hy_le : y ≤ x := (Finset.mem_filter.mp (hsub hy_mem)).2
    exact not_lt_of_ge hy_le hxy

private lemma rankIn_injOn {n : ℕ} {S : Finset (Fin n)} {x y : Fin n}
    (hx : x ∈ S) (hy : y ∈ S) (heq : rankIn S x = rankIn S y) : x = y := by
  rcases lt_trichotomy x y with hlt | rfl | hgt
  · exact absurd heq (rankIn_strictMonoOn hy hlt).ne
  · rfl
  · exact absurd heq (rankIn_strictMonoOn hx hgt).ne'

private lemma image_rankIn {n : ℕ} (S : Finset (Fin n)) :
    S.image (rankIn S) = Finset.Icc 1 S.card := by
  refine Finset.eq_of_subset_of_card_le (fun q hq ↦ ?_) ?_
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    exact Finset.mem_Icc.mpr ⟨rankIn_pos hx, rankIn_le_card S x⟩
  · rw [Nat.card_Icc, Finset.card_image_of_injOn (fun x hx y hy h ↦ rankIn_injOn hx hy h)]
    omega

private lemma exists_mem_of_rankIn {n : ℕ} {S : Finset (Fin n)} {q : ℕ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ S.card) : ∃ x ∈ S, rankIn S x = q := by
  have hmem : q ∈ S.image (rankIn S) := by
    rw [image_rankIn]
    exact Finset.mem_Icc.mpr ⟨hq1, hq2⟩
  exact Finset.mem_image.mp hmem

private lemma filter_rankIn_eq_singleton {n : ℕ} {S : Finset (Fin n)} {d : Fin n} (hd : d ∈ S) :
    S.filter (fun x ↦ rankIn S x = rankIn S d) = {d} := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_singleton]
  exact ⟨fun ⟨hx, heq⟩ ↦ rankIn_injOn hx hd heq, fun h ↦ ⟨h ▸ hd, congrArg _ h⟩⟩

private def nthDotRank {n : ℕ} (A D : Finset (Fin n)) (q : ℕ) : ℕ :=
  ∑ d ∈ D.filter (fun d ↦ rankIn D d = q), rankIn A d

private lemma nthDotRank_zero {n : ℕ} (A D : Finset (Fin n)) : nthDotRank A D 0 = 0 := by
  have hempty : D.filter (fun d ↦ rankIn D d = 0) = ∅ := by
    rw [Finset.filter_eq_empty_iff]
    intro d hd h0
    exact absurd (h0 ▸ rankIn_pos hd) (by decide)
  simp [nthDotRank, hempty]

private lemma nthDotRank_of_mem {n : ℕ} (A : Finset (Fin n)) {D : Finset (Fin n)} {d : Fin n}
    (hd : d ∈ D) : nthDotRank A D (rankIn D d) = rankIn A d := by
  rw [nthDotRank, filter_rankIn_eq_singleton hd, Finset.sum_singleton]

private lemma nthDotRank_strict_step {n : ℕ} {A D : Finset (Fin n)} (hDA : D ⊆ A) {q : ℕ}
    (hq1 : 1 ≤ q) (hq2 : q ≤ D.card) : nthDotRank A D (q - 1) < nthDotRank A D q := by
  obtain ⟨dq, hdq, hrq⟩ := exists_mem_of_rankIn hq1 hq2
  rw [← hrq, nthDotRank_of_mem A hdq, hrq]
  rcases eq_or_lt_of_le hq1 with rfl | hq_gt
  · rw [Nat.sub_self, nthDotRank_zero]
    exact rankIn_pos (hDA hdq)
  · obtain ⟨dp, hdp, hrp⟩ :=
      exists_mem_of_rankIn (by omega : 1 ≤ q - 1) (by omega : q - 1 ≤ D.card)
    rw [← hrp, nthDotRank_of_mem A hdp]
    have hlt : dp < dq := by
      rcases lt_trichotomy dp dq with h | rfl | h
      · exact h
      · omega
      · have := rankIn_strictMonoOn hdp h
        omega
    exact rankIn_strictMonoOn (hDA hdq) hlt

private lemma nthDotRank_le_card {n : ℕ} (A D : Finset (Fin n)) (q : ℕ) :
    nthDotRank A D q ≤ A.card := by
  by_cases hq : 1 ≤ q ∧ q ≤ D.card
  · obtain ⟨d, hd, rfl⟩ := exists_mem_of_rankIn hq.1 hq.2
    rw [nthDotRank_of_mem A hd]
    exact rankIn_le_card A d
  · have hempty : D.filter (fun d ↦ rankIn D d = q) = ∅ := by
      rw [Finset.filter_eq_empty_iff]
      intro d hd heq
      exact hq ⟨heq ▸ rankIn_pos hd, heq ▸ rankIn_le_card D d⟩
    simp [nthDotRank, hempty]

private lemma sum_Icc_sub_pred (g : ℕ → ℕ) (m : ℕ) (hg0 : g 0 = 0)
    (hmono : ∀ q, 1 ≤ q → q ≤ m → g (q - 1) ≤ g q) :
    ∑ q ∈ Finset.Icc 1 m, (g q - g (q - 1)) = g m := by
  induction m with
  | zero =>
    have hempty : Finset.Icc 1 0 = ∅ := by decide
    rw [hempty, Finset.sum_empty, hg0]
  | succ m ih =>
    have hins : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext q
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by
      simp only [Finset.mem_Icc]
      omega
    rw [hins, Finset.sum_insert hnotmem, ih (fun q h1 h2 ↦ hmono q h1 (by omega)),
      Nat.add_sub_cancel]
    have hle : g m ≤ g (m + 1) := by simpa using hmono (m + 1) (by omega) le_rfl
    omega

private lemma partSum_strictMono_of_ne_zero {n : ℕ} (f : Fin n → ℕ) {i₁ i₂ : Fin n}
    (hlt : i₁ < i₂) (hne : f i₂ ≠ 0) :
    (∑ j : Fin n with j ≤ i₁, f j) < ∑ j : Fin n with j ≤ i₂, f j := by
  have hsub : Finset.univ.filter (· ≤ i₁) ⊆ Finset.univ.filter (· ≤ i₂) := by
    intro j hj
    rw [Finset.mem_filter] at hj ⊢
    exact ⟨hj.1, hj.2.trans hlt.le⟩
  have hi₂_mem : i₂ ∈ Finset.univ.filter (· ≤ i₂) \ Finset.univ.filter (· ≤ i₁) := by
    simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and, le_rfl, not_le]
    exact hlt
  have hle := Finset.sum_le_sum_of_subset (f := f) hsub
  have hdiff := Finset.sum_sdiff hsub (f := f)
  have hsingle :
      f i₂ ≤ ∑ j ∈ Finset.univ.filter (· ≤ i₂) \ Finset.univ.filter (· ≤ i₁), f j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₂_mem
  omega

private lemma partSum_pos_of_ne_zero {n : ℕ} (f : Fin n → ℕ) {i : Fin n} (hne : f i ≠ 0) :
    1 ≤ ∑ j : Fin n with j ≤ i, f j := by
  have hi : i ∈ Finset.univ.filter (· ≤ i) := by simp
  have hle : f i ≤ ∑ j : Fin n with j ≤ i, f j :=
    Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi
  omega

private lemma partSum_le_sum {n : ℕ} (f : Fin n → ℕ) (i : Fin n) :
    (∑ j : Fin n with j ≤ i, f j) ≤ ∑ j : Fin n, f j :=
  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _

private def tailToRedDots {n : ℕ} (A : Finset (Fin n)) (f : Fin n → ℕ) : Finset (Fin n) :=
  A.filter fun a ↦ ∃ i : Fin n, f i ≠ 0 ∧ rankIn A a = ∑ j : Fin n with j ≤ i, f j

private def tailToRedLabels {n : ℕ} (f : Fin n → ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n ↦ f i ≠ 0

private lemma card_tailToRedLabels_eq_card_tailToRedDots {n : ℕ} (A : Finset (Fin n))
    (f : Fin n → ℕ) (hsum : ∑ i : Fin n, f i ≤ A.card) :
    (tailToRedLabels f).card = (tailToRedDots A f).card := by
  let S : Fin n → ℕ := fun i ↦ ∑ j : Fin n with j ≤ i, f j
  have hinjS : Set.InjOn S (tailToRedLabels f) := by
    intro i₁ hi₁ i₂ hi₂ heq
    rw [Finset.mem_coe, tailToRedLabels, Finset.mem_filter] at hi₁ hi₂
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · exact absurd heq (partSum_strictMono_of_ne_zero f hlt hi₂.2).ne
    · rfl
    · exact absurd heq (partSum_strictMono_of_ne_zero f hgt hi₁.2).ne'
  have hinjR : Set.InjOn (rankIn A) (tailToRedDots A f) := by
    intro a₁ ha₁ a₂ ha₂ heq
    have hA₁ : a₁ ∈ A := (Finset.mem_filter.mp ha₁).1
    have hA₂ : a₂ ∈ A := (Finset.mem_filter.mp ha₂).1
    exact rankIn_injOn hA₁ hA₂ heq
  have himg : (tailToRedDots A f).image (rankIn A) = (tailToRedLabels f).image S := by
    ext m
    simp only [Finset.mem_image, tailToRedDots, tailToRedLabels, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨a, ⟨_, i, hfi, hr⟩, rfl⟩
      exact ⟨i, hfi, hr.symm⟩
    · rintro ⟨i, hfi, rfl⟩
      have h1 : 1 ≤ S i := partSum_pos_of_ne_zero f hfi
      have h2 : S i ≤ A.card := (partSum_le_sum f i).trans hsum
      obtain ⟨a, ha, hra⟩ := exists_mem_of_rankIn h1 h2
      exact ⟨a, ⟨ha, i, hfi, hra⟩, hra⟩
  rw [← Finset.card_image_of_injOn hinjS, ← himg, Finset.card_image_of_injOn hinjR]

private def redPairToTailFun {n : ℕ} (A D L : Finset (Fin n)) (i : Fin n) : ℕ :=
  if i ∈ L then nthDotRank A D (rankIn L i) - nthDotRank A D (rankIn L i - 1) else 0

private lemma sum_redPairToTailFun_over_initial {n : ℕ} {A D L : Finset (Fin n)}
    (hDA : D ⊆ A) (hcard : L.card = D.card) (S : Finset (Fin n))
    (hinit : ∀ x ∈ S, ∀ y ∈ L, y ≤ x → y ∈ S) (hSL : S ⊆ L) :
    ∑ j ∈ S, (nthDotRank A D (rankIn L j) - nthDotRank A D (rankIn L j - 1)) =
      nthDotRank A D S.card := by
  have hrank_eq : ∀ j ∈ S, rankIn L j = rankIn S j := by
    intro j hj
    have hfilt : L.filter (· ≤ j) = S.filter (· ≤ j) := by
      ext y
      simp only [Finset.mem_filter]
      exact ⟨fun ⟨hyL, hle⟩ ↦ ⟨hinit j hj y hyL hle, hle⟩, fun ⟨hyS, hle⟩ ↦ ⟨hSL hyS, hle⟩⟩
    exact congrArg Finset.card hfilt
  have hbij : ∑ j ∈ S, (nthDotRank A D (rankIn L j) - nthDotRank A D (rankIn L j - 1)) =
      ∑ q ∈ Finset.Icc 1 S.card, (nthDotRank A D q - nthDotRank A D (q - 1)) := by
    refine Finset.sum_bij (fun j _ ↦ rankIn S j) ?_ ?_ ?_ ?_
    · intro j hj
      exact Finset.mem_Icc.mpr ⟨rankIn_pos hj, rankIn_le_card S j⟩
    · intro j₁ hj₁ j₂ hj₂ heq
      exact rankIn_injOn hj₁ hj₂ heq
    · intro q hq
      rw [Finset.mem_Icc] at hq
      obtain ⟨x, hx, hrx⟩ := exists_mem_of_rankIn hq.1 hq.2
      exact ⟨x, hx, hrx⟩
    · intro j hj
      rw [hrank_eq j hj]
  have hScard : S.card ≤ D.card := hcard ▸ Finset.card_le_card hSL
  rw [hbij, sum_Icc_sub_pred (nthDotRank A D) S.card (nthDotRank_zero A D)]
  intro q hq1 hq2
  exact (nthDotRank_strict_step hDA hq1 (hq2.trans hScard)).le

private lemma partSum_redPairToTailFun {n : ℕ} {A D L : Finset (Fin n)}
    (hDA : D ⊆ A) (hcard : L.card = D.card) (i : Fin n) :
    (∑ j : Fin n with j ≤ i, redPairToTailFun A D L j) = nthDotRank A D (rankIn L i) := by
  have hfilt : (∑ j : Fin n with j ≤ i, redPairToTailFun A D L j) =
      ∑ j ∈ L.filter (· ≤ i),
        (nthDotRank A D (rankIn L j) - nthDotRank A D (rankIn L j - 1)) := by
    simp only [redPairToTailFun, Finset.sum_ite, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext j
    simp [and_comm]
  rw [hfilt, sum_redPairToTailFun_over_initial hDA hcard (L.filter (· ≤ i)) _
    (Finset.filter_subset _ L)]
  · rfl
  · intro x hx y hyL hyx
    rw [Finset.mem_filter] at hx ⊢
    exact ⟨hyL, hyx.trans hx.2⟩

private lemma sum_univ_redPairToTailFun {n : ℕ} {A D L : Finset (Fin n)}
    (hDA : D ⊆ A) (hcard : L.card = D.card) :
    (∑ j : Fin n, redPairToTailFun A D L j) = nthDotRank A D L.card := by
  have hfilt : (∑ j : Fin n, redPairToTailFun A D L j) =
      ∑ j ∈ L, (nthDotRank A D (rankIn L j) - nthDotRank A D (rankIn L j - 1)) := by
    simp only [redPairToTailFun, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [hfilt, sum_redPairToTailFun_over_initial hDA hcard L (fun _ _ _ hy _ ↦ hy)
    Finset.Subset.rfl]

private lemma redPairToTailFun_ne_zero_iff {n : ℕ} {A D L : Finset (Fin n)}
    (hDA : D ⊆ A) (hcard : L.card = D.card) (i : Fin n) :
    redPairToTailFun A D L i ≠ 0 ↔ i ∈ L := by
  by_cases hi : i ∈ L
  · simp only [redPairToTailFun, hi, ↓reduceIte, iff_true]
    have hlt := nthDotRank_strict_step hDA (rankIn_pos hi) (hcard ▸ rankIn_le_card L i)
    omega
  · simp [redPairToTailFun, hi]

private lemma tailToRedDots_eq_image_partSum {n : ℕ} (A : Finset (Fin n)) (f : Fin n → ℕ)
    (hsum : ∑ j : Fin n, f j ≤ A.card) :
    ∀ i ∈ tailToRedLabels f, ∃! d ∈ tailToRedDots A f,
      rankIn A d = ∑ j : Fin n with j ≤ i, f j := by
  intro i hi
  have hfi : f i ≠ 0 := (Finset.mem_filter.mp hi).2
  obtain ⟨di, hdiA, hrdi⟩ := exists_mem_of_rankIn (S := A) (partSum_pos_of_ne_zero f hfi)
    ((partSum_le_sum f i).trans hsum)
  refine ⟨di, ⟨Finset.mem_filter.mpr ⟨hdiA, i, hfi, hrdi⟩, hrdi⟩, fun d ⟨hdD, hrd⟩ ↦ ?_⟩
  exact rankIn_injOn (Finset.mem_filter.mp hdD).1 hdiA (hrd.trans hrdi.symm)

private lemma nthDotRank_tailToRedDots_eq_partSum {n : ℕ} (A : Finset (Fin n)) (f : Fin n → ℕ)
    (hsum : ∑ j : Fin n, f j ≤ A.card) {i : Fin n} (hi : i ∈ tailToRedLabels f) :
    nthDotRank A (tailToRedDots A f) (rankIn (tailToRedLabels f) i) =
      ∑ j : Fin n with j ≤ i, f j := by
  obtain ⟨di, ⟨hdiD, hrdi⟩, _⟩ := tailToRedDots_eq_image_partSum A f hsum i hi
  have hdiA : di ∈ A := (Finset.mem_filter.mp hdiD).1
  have hfi : f i ≠ 0 := (Finset.mem_filter.mp hi).2
  have hrankEq : rankIn (tailToRedLabels f) i = rankIn (tailToRedDots A f) di := by
    refine Finset.card_bij
      (fun (x : Fin n) (hx : x ∈ (tailToRedLabels f).filter (· ≤ i)) ↦
        (A.filter fun d ↦ rankIn A d = ∑ j : Fin n with j ≤ x, f j).min' (by
          have hfx : f x ≠ 0 := (Finset.mem_filter.mp (Finset.mem_filter.mp hx).1).2
          obtain ⟨d, hdA, hrd⟩ := exists_mem_of_rankIn (S := A) (partSum_pos_of_ne_zero f hfx)
            ((partSum_le_sum f x).trans hsum)
          exact ⟨d, Finset.mem_filter.mpr ⟨hdA, hrd⟩⟩))
      ?_ ?_ ?_
    · intro x hx
      have hx_pair := Finset.mem_filter.mp hx
      have hfx : f x ≠ 0 := (Finset.mem_filter.mp hx_pair.1).2
      have hne : (A.filter fun d ↦ rankIn A d = ∑ j : Fin n with j ≤ x, f j).Nonempty := by
        obtain ⟨d, hdA, hrd⟩ := exists_mem_of_rankIn (S := A) (partSum_pos_of_ne_zero f hfx)
          ((partSum_le_sum f x).trans hsum)
        exact ⟨d, Finset.mem_filter.mpr ⟨hdA, hrd⟩⟩
      obtain ⟨hdA, hrd⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hdA, x, hfx, hrd⟩, ?_⟩
      have hSle : (∑ j : Fin n with j ≤ x, f j) ≤ ∑ j : Fin n with j ≤ i, f j := by
        rcases eq_or_lt_of_le hx_pair.2 with rfl | hlt
        · exact le_rfl
        · exact (partSum_strictMono_of_ne_zero f hlt hfi).le
      by_contra hnotle
      have := rankIn_strictMonoOn hdA (not_le.mp hnotle); omega
    · intro x₁ hx₁ x₂ hx₂ heq
      have hx₁L := (Finset.mem_filter.mp hx₁).1
      have hx₂L := (Finset.mem_filter.mp hx₂).1
      have hfx₁ : f x₁ ≠ 0 := (Finset.mem_filter.mp hx₁L).2
      have hfx₂ : f x₂ ≠ 0 := (Finset.mem_filter.mp hx₂L).2
      have hm₁ := Finset.mem_filter.mp <| Finset.min'_mem
        (A.filter fun d ↦ rankIn A d = ∑ j : Fin n with j ≤ x₁, f j) (by
          obtain ⟨d, hdA, hrd⟩ := exists_mem_of_rankIn (S := A) (partSum_pos_of_ne_zero f hfx₁)
            ((partSum_le_sum f x₁).trans hsum)
          exact ⟨d, Finset.mem_filter.mpr ⟨hdA, hrd⟩⟩)
      have hm₂ := Finset.mem_filter.mp <| Finset.min'_mem
        (A.filter fun d ↦ rankIn A d = ∑ j : Fin n with j ≤ x₂, f j) (by
          obtain ⟨d, hdA, hrd⟩ := exists_mem_of_rankIn (S := A) (partSum_pos_of_ne_zero f hfx₂)
            ((partSum_le_sum f x₂).trans hsum)
          exact ⟨d, Finset.mem_filter.mpr ⟨hdA, hrd⟩⟩)
      have hSeq : (∑ j : Fin n with j ≤ x₁, f j) = ∑ j : Fin n with j ≤ x₂, f j := by
        rw [← hm₁.2, ← hm₂.2, heq]
      rcases lt_trichotomy x₁ x₂ with hlt | rfl | hgt
      · exact absurd hSeq (partSum_strictMono_of_ne_zero f hlt hfx₂).ne
      · rfl
      · exact absurd hSeq (partSum_strictMono_of_ne_zero f hgt hfx₁).ne'
    · intro d hd
      obtain ⟨hdD, hd_le⟩ := Finset.mem_filter.mp hd
      obtain ⟨hdA, x, hfx, hrd⟩ := Finset.mem_filter.mp hdD
      have hx_le : x ≤ i := by
        have hrd_le : rankIn A d ≤ rankIn A di := by
          rcases eq_or_lt_of_le hd_le with rfl | hlt
          · exact le_rfl
          · exact (rankIn_strictMonoOn hdiA hlt).le
        by_contra hnotle
        have := partSum_strictMono_of_ne_zero f (not_le.mp hnotle) hfx; omega
      refine ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ x, hfx⟩, hx_le⟩,
        ?_⟩
      have hne : (A.filter fun d' ↦ rankIn A d' = ∑ j : Fin n with j ≤ x, f j).Nonempty :=
        ⟨d, Finset.mem_filter.mpr ⟨hdA, hrd⟩⟩
      obtain ⟨hmA, hmr⟩ := Finset.mem_filter.mp (Finset.min'_mem _ hne)
      exact rankIn_injOn hmA hdA (hmr.trans hrd.symm)
  rw [hrankEq, nthDotRank_of_mem A hdiD, hrdi]

private lemma redPairToTailFun_left_inv {n : ℕ} (A : Finset (Fin n)) (f : Fin n → ℕ)
    (hsum : ∑ j : Fin n, f j ≤ A.card) (i : Fin n) :
    redPairToTailFun A (tailToRedDots A f) (tailToRedLabels f) i = f i := by
  by_cases hi : i ∈ tailToRedLabels f
  · simp only [redPairToTailFun, hi, ↓reduceIte]
    rw [nthDotRank_tailToRedDots_eq_partSum A f hsum hi]
    rcases eq_or_lt_of_le (rankIn_pos hi) with hq_eq | hq_gt
    · rw [← hq_eq, Nat.sub_self, nthDotRank_zero, Nat.sub_zero]
      have hsplit : Finset.univ.filter (· ≤ i) = insert i (Finset.univ.filter (· < i)) := by
        ext j; simp [le_iff_lt_or_eq, or_comm]
      have hsum0 : (∑ j : Fin n with j < i, f j) = 0 := Finset.sum_eq_zero fun j hj ↦ by
        by_contra hfj
        have hjL : j ∈ tailToRedLabels f := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj⟩
        have := rankIn_strictMonoOn hi (Finset.mem_filter.mp hj).2
        have := rankIn_pos hjL; omega
      rw [hsplit, Finset.sum_insert (by simp)]; omega
    · obtain ⟨i', hi'L, hri'⟩ := exists_mem_of_rankIn (S := tailToRedLabels f)
        (by omega : 1 ≤ rankIn (tailToRedLabels f) i - 1)
        (by have := rankIn_le_card (tailToRedLabels f) i; omega)
      rw [← hri', nthDotRank_tailToRedDots_eq_partSum A f hsum hi'L]
      have hi'_lt : i' < i := by
        rcases lt_trichotomy i' i with h | rfl | h
        · exact h
        · omega
        · have := rankIn_strictMonoOn hi'L h; omega
      have hsub : Finset.univ.filter (· ≤ i') ⊆ Finset.univ.filter (· ≤ i) := fun j hj ↦ by
        rw [Finset.mem_filter] at hj ⊢; exact ⟨hj.1, hj.2.trans hi'_lt.le⟩
      have hsdiff_eq : Finset.univ.filter (· ≤ i) \ Finset.univ.filter (· ≤ i') =
          insert i (Finset.univ.filter fun j ↦ i' < j ∧ j < i) := by
        ext j; simp only [Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
          not_le, Finset.mem_insert]; omega
      have hmid_sum : (∑ j : Fin n with i' < j ∧ j < i, f j) = 0 :=
        Finset.sum_eq_zero fun j hj ↦ by
          by_contra hfj
          have hjL : j ∈ tailToRedLabels f := Finset.mem_filter.mpr ⟨Finset.mem_univ j, hfj⟩
          have := rankIn_strictMonoOn hjL (Finset.mem_filter.mp hj).2.1
          have := rankIn_strictMonoOn hi (Finset.mem_filter.mp hj).2.2; omega
      rw [← Finset.sum_sdiff hsub (f := f), hsdiff_eq, Finset.sum_insert (by simp)]; omega
  · have hfi : f i = 0 := by simpa [tailToRedLabels] using hi
    simp [redPairToTailFun, hi, hfi]

/-- Computable bijection between `TailTuple n k A.card` and `RedCirclePair n k A`: given a tail
tuple $f$, `redLabels` is the support $\{i \mid f_i \neq 0\}$ and `redDots` consists of the
elements $a \in A$ whose 1-based rank `|(A.filter (· ≤ a))|` in $A$ equals a cumulative sum
$\sum_{j \le i} f_j$ at some nonzero index $i$. -/
def tailTupleEquivRedPairs (n k : ℕ) (A : Finset (Fin n)) :
    TailTuple n k A.card ≃ RedCirclePair n k A where
  toFun f :=
    ⟨(A.filter fun a ↦
        ∃ i : Fin n, f.1 i ≠ 0 ∧ (A.filter (· ≤ a)).card = ∑ j : Fin n with j ≤ i, f.1 j,
      Finset.univ.filter fun i : Fin n ↦ f.1 i ≠ 0),
      Finset.filter_subset _ A,
      fun i hi ↦ by
        have hfi : f.1 i ≠ 0 := (Finset.mem_filter.mp hi).2
        by_contra hlt
        exact hfi (f.2.1 i (not_le.mp hlt)),
      by exact card_tailToRedLabels_eq_card_tailToRedDots A f.1 f.2.2⟩
  invFun p :=
    ⟨fun i ↦
        if i ∈ p.1.2 then
          (∑ d ∈ p.1.1.filter (fun d ↦ (p.1.1.filter (· ≤ d)).card =
              (p.1.2.filter (· ≤ i)).card), (A.filter (· ≤ d)).card) -
            (∑ d ∈ p.1.1.filter (fun d ↦ (p.1.1.filter (· ≤ d)).card =
              (p.1.2.filter (· ≤ i)).card - 1), (A.filter (· ≤ d)).card)
        else 0,
      fun i hi ↦ by
        have hnotmem : i ∉ p.1.2 := fun hmem ↦ not_le_of_gt hi (p.2.2.1 i hmem)
        simp [hnotmem],
      by
        change (∑ j : Fin n, redPairToTailFun A p.1.1 p.1.2 j) ≤ A.card
        rw [sum_univ_redPairToTailFun p.2.1 p.2.2.2]
        exact nthDotRank_le_card A p.1.1 p.1.2.card⟩
  left_inv f := by
    apply TailTuple.ext
    intro i
    exact redPairToTailFun_left_inv A f.1 f.2.2 i
  right_inv p := by
    obtain ⟨⟨D, L⟩, hDA, hLk, hcard⟩ := p
    apply RedCirclePair.ext
    · ext a
      change a ∈ tailToRedDots A (redPairToTailFun A D L) ↔ a ∈ D
      simp only [tailToRedDots, Finset.mem_filter, redPairToTailFun_ne_zero_iff hDA hcard,
        partSum_redPairToTailFun hDA hcard]
      constructor
      · rintro ⟨haA, i, hiL, hra⟩
        obtain ⟨d, hdD, hrd⟩ :=
          exists_mem_of_rankIn (S := D) (rankIn_pos hiL) (hcard ▸ rankIn_le_card L i)
        have hnth : nthDotRank A D (rankIn L i) = rankIn A d := by
          rw [← hrd, nthDotRank_of_mem A hdD]
        have heq : a = d := rankIn_injOn haA (hDA hdD) (hra.trans hnth)
        exact heq ▸ hdD
      · intro haD
        obtain ⟨i, hiL, hri⟩ :=
          exists_mem_of_rankIn (S := L) (rankIn_pos haD) (hcard.symm ▸ rankIn_le_card D a)
        refine ⟨hDA haD, i, hiL, ?_⟩
        rw [hri, nthDotRank_of_mem A haD]
    · ext a
      change a ∈ tailToRedLabels (redPairToTailFun A D L) ↔ a ∈ L
      simp only [tailToRedLabels, Finset.mem_filter, Finset.mem_univ, true_and,
        redPairToTailFun_ne_zero_iff hDA hcard]

section TailBijectionAPI

variable {n k : ℕ} {A : Finset (Fin n)}

/-- The red-circled label set of `tailTupleEquivRedPairs n k A f` is the support
`{i : Fin n | f.1 i ≠ 0}`. -/
@[simp]
theorem snd_tailTupleEquivRedPairs (f : TailTuple n k A.card) :
    (tailTupleEquivRedPairs n k A f).1.2 = Finset.univ.filter (fun i : Fin n ↦ f.1 i ≠ 0) :=
  rfl

/-- The number of red-circled dots in `tailTupleEquivRedPairs n k A f` equals the support size
`{i : Fin n | f.1 i ≠ 0}.card`. -/
@[simp]
theorem card_fst_tailTupleEquivRedPairs (f : TailTuple n k A.card) :
    (tailTupleEquivRedPairs n k A f).1.1.card =
      (Finset.univ.filter (fun i : Fin n ↦ f.1 i ≠ 0)).card := by
  rw [← (tailTupleEquivRedPairs n k A f).2.2.2, snd_tailTupleEquivRedPairs]

/-- Membership in the red-circled dot set `(tailTupleEquivRedPairs n k A f).1.1`: an element
`a` belongs to `redDots` if and only if `a ∈ A` and its 1-based rank `(A.filter (· ≤ a)).card` in
`A` equals the cumulative sum `∑ j : Fin n with j ≤ i, f.1 j` at some nonzero index `f.1 i ≠ 0`. -/
theorem mem_fst_tailTupleEquivRedPairs_iff {f : TailTuple n k A.card} {a : Fin n} :
    a ∈ (tailTupleEquivRedPairs n k A f).1.1 ↔
      a ∈ A ∧ ∃ i : Fin n,
        f.1 i ≠ 0 ∧ (A.filter (· ≤ a)).card = ∑ j : Fin n with j ≤ i, f.1 j :=
  Finset.mem_filter

/-- Under the inverse bijection `(tailTupleEquivRedPairs n k A).symm`, coordinate `i` is nonzero
if and only if `i` is a red-circled label (`i ∈ p.1.2`). -/
theorem symm_tailTupleEquivRedPairs_ne_zero_iff (p : RedCirclePair n k A) (i : Fin n) :
    ((tailTupleEquivRedPairs n k A).symm p).1 i ≠ 0 ↔ i ∈ p.1.2 := by
  have h : (tailTupleEquivRedPairs n k A ((tailTupleEquivRedPairs n k A).symm p)).1.2 = p.1.2 :=
    congrArg (fun q ↦ q.1.2) ((tailTupleEquivRedPairs n k A).apply_symm_apply p)
  rw [snd_tailTupleEquivRedPairs] at h
  have hmem := Finset.ext_iff.mp h i
  simpa using hmem

/-- Under the inverse bijection `(tailTupleEquivRedPairs n k A).symm`, coordinate `i` equals `0`
if and only if `i ∉ p.1.2`. -/
@[simp]
theorem symm_tailTupleEquivRedPairs_eq_zero_iff (p : RedCirclePair n k A) (i : Fin n) :
    ((tailTupleEquivRedPairs n k A).symm p).1 i = 0 ↔ i ∉ p.1.2 :=
  (not_iff_comm.mp (symm_tailTupleEquivRedPairs_ne_zero_iff p i)).symm

/-- Computable benchmark check on `tailTupleEquivRedPairs` for $n = 9$, $k = 4$, available
uncircled dots $A = \{0, 3, 4, 5, 6, 7, 8\}$ (0-indexed $\{1, 4, 5, 6, 7, 8, 9\}$ after black
circles at $\{1, 2\}$), and tail $(0, 0, 0, 0, 1, 0, 3, 3, 0)$: `redDots = {0, 5, 8}` (0-indexed
$\{1, 6, 9\}$) and `redLabels = {4, 6, 7}` (0-indexed $\{5, 7, 8\}$). -/
theorem example23_tailTupleEquivRedPairs :
    let A : Finset (Fin 9) := {0, 3, 4, 5, 6, 7, 8}
    let f : TailTuple 9 4 A.card :=
      ⟨![0, 0, 0, 0, 1, 0, 3, 3, 0],
        ⟨fun i hi ↦ by fin_cases i <;> revert hi <;> decide, by decide⟩⟩
    (tailTupleEquivRedPairs 9 4 A f).1 = ({0, 5, 8}, {4, 6, 7}) := by
  decide

end TailBijectionAPI

end TailBijection

end Papers.arxiv_2608_13247
