module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi Wu, Yong Lu, "A Proof of the
   Chen--Raspaud Conjecture", arXiv:2608.15257, https://arxiv.org/abs/2608.15257. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2608_15257/README.md.
-/

public import Mathlib.InformationTheory.Hamming
import Mathlib.Algebra.BigOperators.Fin

/-!
# Hamming-Ball Common-Point Lemma and Indicator-Vector Bridges

This module formalizes Lemma 3.1 from Qi Wu and Yong Lu,
*A Proof of the Chen--Raspaud Conjecture* (`arXiv:2608.15257`), together with the Boolean
characteristic-vector (`indicatorBool`) and Hamming-distance bridges used in Sections 3 and 4.

## Main declarations

- `indicatorBool`: Boolean characteristic vector `fun a ↦ decide (a ∈ A)` of a finite set
  `A : Finset α`, with definitional and simp APIs `indicatorBool_def`, `indicatorBool_apply`,
  `indicatorBool_inj`, and `indicatorBool_surjective`.
- `hammingDist_indicatorBool_add_two_mul_inter`: identity
  `hammingDist (indicatorBool A) (indicatorBool B) + 2 * (A ∩ B).card = A.card + B.card` relating
  Hamming distance of characteristic vectors to set intersection size.
- `hammingDist_indicatorBool_compl_left`: complementation invariance of Hamming distance between
  characteristic vectors on `Finset.univ`.
- `hammingDist_indicatorBool_sdiff_eq`, `hammingDist_indicatorBool_union_eq`: exact
  Hamming-distance shift formulas when deleting a subset `D ⊆ Y` or adjoining a disjoint subset `D`
  to `Y`.
- `hammingDist_indicatorBool_erase_le`, `hammingDist_indicatorBool_insert_le`: single-element
  erase and insert Lipschitz bounds (`+ 1`) on Hamming distance of characteristic vectors.
- `exists_hammingDist_add_le_of_sum_le`, `exists_hammingDist_add_le`,
  `exists_hammingDist_add_le_of_card_eq`: common-point existence for Hamming balls of varying radii
  under pairwise slack and total demand bounds.

## Source correspondence

- Equation `\eqref{eq:pairoverlap}` (Section 3, lines 390--394):
  `hammingDist_indicatorBool_add_two_mul_inter`, `hammingDist_indicatorBool_compl_left`.
- Lemma 3.1 (, Section 3, lines 429--493):
  `exists_hammingDist_add_le_of_sum_le`, `exists_hammingDist_add_le`,
  `exists_hammingDist_add_le_of_card_eq`.
- Equation `\eqref{eq:deletepair}` and Case 1 / Case 2 distance updates in the proof of
  Theorem 4.1 (, Section 4, lines 617--665): `indicatorBool_surjective`,
  `hammingDist_indicatorBool_erase_le`, `hammingDist_indicatorBool_insert_le`,
  `hammingDist_indicatorBool_sdiff_eq`, `hammingDist_indicatorBool_union_eq`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2608_15257

open Finset

section IndicatorBool

variable {α : Type*} [DecidableEq α]

/-- Boolean characteristic vector of a finite set `A : Finset α`, sending `a` to
`decide (a ∈ A)`. -/
def indicatorBool (A : Finset α) : α → Bool :=
  fun a ↦ decide (a ∈ A)

/-- Definitional unfolding equation for `indicatorBool`. -/
theorem indicatorBool_def (A : Finset α) :
    indicatorBool A = fun a ↦ decide (a ∈ A) := by
  rfl

@[simp, grind =]
theorem indicatorBool_apply (A : Finset α) (a : α) :
    indicatorBool A a = decide (a ∈ A) := by
  rfl

@[simp, grind =]
theorem indicatorBool_inj {A B : Finset α} :
    indicatorBool A = indicatorBool B ↔ A = B := by
  constructor
  · intro h
    ext a
    have ha := congrFun h a
    simpa only [indicatorBool_apply, decide_eq_decide] using ha
  · rintro rfl
    rfl

end IndicatorBool

/-- Every Boolean vector `y : α → Bool` on a finite type `α` is the Boolean characteristic
vector of a finite set `Y : Finset α`. -/
theorem indicatorBool_surjective {α : Type*} [Finite α] [DecidableEq α] (y : α → Bool) :
    ∃ Y : Finset α, indicatorBool Y = y := by
  cases nonempty_fintype α
  refine ⟨Finset.univ.filter (fun a ↦ y a = true), ?_⟩
  ext a
  simp only [indicatorBool_apply, mem_filter, mem_univ, true_and, Bool.decide_eq_true]

section IndicatorHamming

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- For finite sets `A, B : Finset α` in a finite type `α`, the Hamming distance between their
Boolean characteristic vectors satisfies
`hammingDist (indicatorBool A) (indicatorBool B) + 2 * (A ∩ B).card = A.card + B.card`. -/
theorem hammingDist_indicatorBool_add_two_mul_inter (A B : Finset α) :
    hammingDist (indicatorBool A) (indicatorBool B) + 2 * (A ∩ B).card =
      A.card + B.card := by
  have hfilter :
      Finset.univ.filter (fun a ↦ indicatorBool A a ≠ indicatorBool B a) =
        (A \ B) ∪ (B \ A) := by
    ext a
    simp only [mem_filter, mem_univ, true_and, indicatorBool_apply, ne_eq, decide_eq_decide,
      mem_union, mem_sdiff]
    tauto
  have hd : hammingDist (indicatorBool A) (indicatorBool B) = (A \ B).card + (B \ A).card := by
    rw [hammingDist, hfilter, card_union_of_disjoint disjoint_sdiff_sdiff]
  have hA : (A \ B).card + (A ∩ B).card = A.card := card_sdiff_add_card_inter A B
  have hB : (B \ A).card + (A ∩ B).card = B.card := by
    simpa only [inter_comm] using card_sdiff_add_card_inter B A
  omega

/-- Taking complements in `Finset.univ` preserves the Hamming distance between Boolean
characteristic vectors. -/
theorem hammingDist_indicatorBool_compl_left (A B : Finset α) :
    hammingDist (indicatorBool (Finset.univ \ A))
      (indicatorBool (Finset.univ \ B)) =
      hammingDist (indicatorBool A) (indicatorBool B) := by
  rw [hammingDist, hammingDist]
  congr 1
  ext a
  simp only [mem_filter, mem_univ, true_and, indicatorBool_apply, mem_sdiff, ne_eq,
    decide_eq_decide, not_iff_not]

/-- Removing a subset `D ⊆ Y` shifts the Hamming distance from `indicatorBool Y` to
`indicatorBool A` according to
`hammingDist (indicatorBool (Y \ D)) (indicatorBool A) + D.card =
  hammingDist (indicatorBool Y) (indicatorBool A) + 2 * (D ∩ A).card`. -/
theorem hammingDist_indicatorBool_sdiff_eq {Y D : Finset α} (hD : D ⊆ Y) (A : Finset α) :
    hammingDist (indicatorBool (Y \ D)) (indicatorBool A) + D.card =
      hammingDist (indicatorBool Y) (indicatorBool A) + 2 * (D ∩ A).card := by
  have h1 := hammingDist_indicatorBool_add_two_mul_inter (Y \ D) A
  have h2 := hammingDist_indicatorBool_add_two_mul_inter Y A
  have hcardY : (Y \ D).card + D.card = Y.card := card_sdiff_add_card_eq_card hD
  have hinter_eq : (Y \ D) ∩ A = (Y ∩ A) \ (D ∩ A) := by
    ext a
    simp only [mem_inter, mem_sdiff]
    tauto
  have hinter_card : ((Y \ D) ∩ A).card + (D ∩ A).card = (Y ∩ A).card := by
    rw [hinter_eq]
    exact card_sdiff_add_card_eq_card (inter_subset_inter_right hD)
  omega

/-- Adjoining a disjoint subset `D` to `Y` shifts the Hamming distance from `indicatorBool Y` to
`indicatorBool A` according to
`hammingDist (indicatorBool (Y ∪ D)) (indicatorBool A) + 2 * (D ∩ A).card =
  hammingDist (indicatorBool Y) (indicatorBool A) + D.card`. -/
theorem hammingDist_indicatorBool_union_eq {Y D : Finset α} (hD : Disjoint Y D) (A : Finset α) :
    hammingDist (indicatorBool (Y ∪ D)) (indicatorBool A) + 2 * (D ∩ A).card =
      hammingDist (indicatorBool Y) (indicatorBool A) + D.card := by
  have hsdiff : (Y ∪ D) \ D = Y := union_sdiff_cancel_right hD
  have hsub : D ⊆ Y ∪ D := subset_union_right
  have h := hammingDist_indicatorBool_sdiff_eq hsub A
  rw [hsdiff] at h
  omega

/-- Erasing a single element `x` from `Y` increases the Hamming distance from `indicatorBool Y`
to `indicatorBool A` by at most `1`. -/
theorem hammingDist_indicatorBool_erase_le (Y A : Finset α) (x : α) :
    hammingDist (indicatorBool (Y.erase x)) (indicatorBool A) ≤
      hammingDist (indicatorBool Y) (indicatorBool A) + 1 := by
  by_cases hx : x ∈ Y
  · have herase : Y.erase x = Y \ {x} := erase_eq Y x
    have hsub : ({x} : Finset α) ⊆ Y := singleton_subset_iff.mpr hx
    have h := hammingDist_indicatorBool_sdiff_eq hsub A
    have hinter : ({x} ∩ A).card ≤ ({x} : Finset α).card := card_le_card inter_subset_left
    rw [herase]
    simp only [card_singleton] at h hinter
    omega
  · rw [erase_eq_of_notMem hx]
    omega

/-- Inserting a single element `x` into `Y` increases the Hamming distance from `indicatorBool Y`
to `indicatorBool A` by at most `1`. -/
theorem hammingDist_indicatorBool_insert_le (Y A : Finset α) (x : α) :
    hammingDist (indicatorBool (insert x Y)) (indicatorBool A) ≤
      hammingDist (indicatorBool Y) (indicatorBool A) + 1 := by
  by_cases hx : x ∈ Y
  · rw [insert_eq_of_mem hx]
    omega
  · have hins : insert x Y = Y ∪ {x} := by rw [union_comm, insert_eq]
    have hdisj : Disjoint Y {x} := disjoint_singleton_right.mpr hx
    have h := hammingDist_indicatorBool_union_eq hdisj A
    rw [hins]
    simp only [card_singleton] at h
    omega

end IndicatorHamming

section HammingBalls

private lemma hammingDist_fin_succ {m : ℕ} (u v : Fin (m + 1) → Bool) :
    hammingDist u v = (if u 0 ≠ v 0 then 1 else 0) + hammingDist (Fin.tail u) (Fin.tail v) := by
  rw [hammingDist, hammingDist, card_filter, card_filter, Fin.sum_univ_succ]
  rfl

private lemma exists_hammingDist_le_of_two {m r₁ r₂ : ℕ} (x₁ x₂ : Fin m → Bool)
    (hD : hammingDist x₁ x₂ ≤ r₁ + r₂) :
    ∃ y : Fin m → Bool, hammingDist y x₁ ≤ r₁ ∧ hammingDist y x₂ ≤ r₂ := by
  let S : Finset (Fin m) := Finset.univ.filter (fun k ↦ x₁ k ≠ x₂ k)
  have hScard : S.card = hammingDist x₁ x₂ := rfl
  obtain ⟨T, hTS, hTcard⟩ := exists_subset_card_eq (Nat.min_le_right r₁ S.card)
  let y : Fin m → Bool := fun k ↦ if k ∈ T then x₂ k else x₁ k
  refine ⟨y, ?_, ?_⟩
  · have hfilter₁ : Finset.univ.filter (fun k ↦ y k ≠ x₁ k) = T := by
      ext k
      by_cases hk : k ∈ T
      · have hkS : k ∈ S := hTS hk
        simp only [S, mem_filter, mem_univ, true_and] at hkS
        simp [y, hk, hkS.symm]
      · simp [y, hk]
    rw [hammingDist, hfilter₁, hTcard]
    exact Nat.min_le_left r₁ S.card
  · have hfilter₂ : Finset.univ.filter (fun k ↦ y k ≠ x₂ k) = S \ T := by
      ext k
      by_cases hk : k ∈ T
      · simp [y, hk]
      · simp [y, S, hk]
    have hsdiff : (S \ T).card + T.card = S.card := card_sdiff_add_card_eq_card hTS
    rw [hammingDist, hfilter₂]
    omega

private lemma safe_coord_of_card_le_one {ι : Type*} [Fintype ι] {m' : ℕ}
    {x : ι → Fin (m' + 1) → Bool} {a : ι → ℕ} {c : Bool}
    (hcard : (Finset.univ.filter (fun i : ι ↦ x i 0 = c)).card ≤ 1) :
    ∀ i j : ι, i ≠ j → x i 0 = c → x j 0 = c →
      hammingDist (x i) (x j) + a i + a j ≤ 2 * m' := by
  intro i j hij hxi hxj
  have hgt : 1 < (Finset.univ.filter (fun k : ι ↦ x k 0 = c)).card :=
    one_lt_card_iff.mpr ⟨i, j, mem_filter.mpr ⟨mem_univ i, hxi⟩,
      mem_filter.mpr ⟨mem_univ j, hxj⟩, hij⟩
  omega

private lemma sum_ge_of_unsafe_coord {ι : Type*} [Fintype ι] {m' : ℕ}
    {x : ι → Fin (m' + 1) → Bool} {a : ι → ℕ} {c : Bool}
    (hunsafe : ¬ ∀ i j : ι, i ≠ j → x i 0 = c → x j 0 = c →
      hammingDist (x i) (x j) + a i + a j ≤ 2 * m') :
    m' + 1 ≤ ∑ i ∈ Finset.univ.filter (fun i : ι ↦ x i 0 = c), a i := by
  classical
  push Not at hunsafe
  obtain ⟨i, j, hij, hxi, hxj, hgt⟩ := hunsafe
  have htail : hammingDist (Fin.tail (x i)) (Fin.tail (x j)) ≤ m' := by
    simpa only [Fintype.card_fin] using
      (hammingDist_le_card_fintype (x := Fin.tail (x i)) (y := Fin.tail (x j)))
  have hdist : hammingDist (x i) (x j) ≤ m' := by
    rw [hammingDist_fin_succ]
    simp only [hxi, hxj, ne_self_iff_false, ↓reduceIte, zero_add]
    exact htail
  have hsub : ({i, j} : Finset ι) ⊆ Finset.univ.filter (fun k : ι ↦ x k 0 = c) := by
    intro z hz
    rcases mem_insert.mp hz with rfl | hz'
    · exact mem_filter.mpr ⟨mem_univ z, hxi⟩
    · rw [mem_singleton.mp hz']
      exact mem_filter.mpr ⟨mem_univ j, hxj⟩
  have hpair_sum : a i + a j ≤ ∑ k ∈ Finset.univ.filter (fun k : ι ↦ x k 0 = c), a k := by
    rw [← sum_pair hij]
    exact sum_le_sum_of_subset hsub
  omega

private lemma exists_good_coord_bit {ι : Type*} [Fintype ι] {m' : ℕ}
    (hm' : 1 ≤ m') (hcard : 3 ≤ Fintype.card ι) (x : ι → Fin (m' + 1) → Bool) {a : ι → ℕ}
    (htot : ∑ i : ι, a i ≤ 2 * (m' + 1) - 1) :
    ∃ b : Bool,
      (∀ i j : ι, i ≠ j → x i 0 = !b → x j 0 = !b →
        hammingDist (x i) (x j) + a i + a j ≤ 2 * m') ∧
      ∑ i : ι, a i ≤ (Finset.univ.filter (fun i : ι ↦ x i 0 = b)).card + (2 * m' - 1) := by
  have hor :
      (∀ i j : ι, i ≠ j → x i 0 = false → x j 0 = false →
        hammingDist (x i) (x j) + a i + a j ≤ 2 * m') ∨
      (∀ i j : ι, i ≠ j → x i 0 = true → x j 0 = true →
        hammingDist (x i) (x j) + a i + a j ≤ 2 * m') := by
    by_contra hboth
    rw [not_or] at hboth
    have h0 := sum_ge_of_unsafe_coord hboth.1
    have h1 := sum_ge_of_unsafe_coord hboth.2
    have hpart :
        (∑ i ∈ Finset.univ.filter (fun i : ι ↦ x i 0 = false), a i) +
          (∑ i ∈ Finset.univ.filter (fun i : ι ↦ x i 0 = true), a i) =
          ∑ i : ι, a i := by
      have hnot :
          Finset.univ.filter (fun i : ι ↦ ¬ x i 0 = false) =
            Finset.univ.filter (fun i : ι ↦ x i 0 = true) := by
        ext i
        simp only [mem_filter, mem_univ, true_and, Bool.not_eq_false]
      rw [← hnot]
      exact sum_filter_add_sum_filter_not Finset.univ (fun i : ι ↦ x i 0 = false) a
    omega
  have hexists_safe :
      ∃ b₀ : Bool, ∀ i j : ι, i ≠ j → x i 0 = !b₀ → x j 0 = !b₀ →
        hammingDist (x i) (x j) + a i + a j ≤ 2 * m' := by
    rcases hor with h0 | h1
    · exact ⟨true, h0⟩
    · exact ⟨false, h1⟩
  obtain ⟨b₀, hb₀⟩ := hexists_safe
  by_cases hsum :
      ∑ i : ι, a i ≤ (Finset.univ.filter (fun i : ι ↦ x i 0 = b₀)).card + (2 * m' - 1)
  · exact ⟨b₀, hb₀, hsum⟩
  · refine ⟨!b₀, ?_, ?_⟩
    · rw [Bool.not_not]
      exact safe_coord_of_card_le_one (by omega)
    · have hcard_part :
          (Finset.univ.filter (fun i : ι ↦ x i 0 = b₀)).card +
            (Finset.univ.filter (fun i : ι ↦ x i 0 = !b₀)).card = Fintype.card ι := by
        have hnot :
            Finset.univ.filter (fun i : ι ↦ ¬ x i 0 = b₀) =
              Finset.univ.filter (fun i : ι ↦ x i 0 = !b₀) := by
          ext i
          cases hxi : x i 0 <;> cases b₀ <;> simp
        rw [← card_univ, ← hnot]
        exact card_filter_add_card_filter_not (s := Finset.univ) (fun i : ι ↦ x i 0 = b₀)
      omega

/-- Common-point existence for Hamming balls of varying radii under pairwise slack and total
demand bounds: given Boolean vectors `x : ι → Fin m → Bool` and positive demands `a : ι → ℕ`
satisfying `1 ≤ a i ≤ m`, `hammingDist (x i) (x j) + a i + a j ≤ 2 * m` for `i ≠ j`, and
`∑ i, a i ≤ 2 * m - 1`, there exists `y : Fin m → Bool` such that
`hammingDist y (x i) + a i ≤ m` for every `i`. -/
theorem exists_hammingDist_add_le_of_sum_le {ι : Type*} [Fintype ι] {m : ℕ}
    {x : ι → Fin m → Bool} {a : ι → ℕ} (ha_pos : ∀ i, 1 ≤ a i) (ha_le : ∀ i, a i ≤ m)
    (hpair : ∀ i j, i ≠ j → hammingDist (x i) (x j) + a i + a j ≤ 2 * m)
    (htot : ∑ i : ι, a i ≤ 2 * m - 1) :
    ∃ y : Fin m → Bool, ∀ i, hammingDist y (x i) + a i ≤ m := by
  induction m generalizing ι with
  | zero =>
    by_cases hemp : IsEmpty ι
    · exact ⟨fun _ ↦ false, fun i ↦ (hemp.false i).elim⟩
    · rw [not_isEmpty_iff] at hemp
      obtain ⟨i₀⟩ := hemp
      have hpos := ha_pos i₀
      have hle := ha_le i₀
      omega
  | succ m' ih =>
    classical
    by_cases hcard : Fintype.card ι ≤ 2
    · rcases (by omega : Fintype.card ι = 0 ∨ Fintype.card ι = 1 ∨ Fintype.card ι = 2) with
        hci | hci | hci
      · have hemp : IsEmpty ι := Fintype.card_eq_zero_iff.mp hci
        exact ⟨fun _ ↦ false, fun i ↦ (hemp.false i).elim⟩
      · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp hci
        refine ⟨x i₀, fun i ↦ ?_⟩
        rw [hi₀ i, hammingDist_self, zero_add]
        exact ha_le i₀
      · rw [← card_univ] at hci
        obtain ⟨i₁, i₂, hne, huniv⟩ := card_eq_two.mp hci
        have hle₁ := ha_le i₁
        have hle₂ := ha_le i₂
        have hp₁₂ := hpair i₁ i₂ hne
        obtain ⟨y, hy₁, hy₂⟩ :=
          exists_hammingDist_le_of_two (r₁ := m' + 1 - a i₁) (r₂ := m' + 1 - a i₂)
            (x i₁) (x i₂) (by omega)
        refine ⟨y, fun i ↦ ?_⟩
        have hmem : i ∈ ({i₁, i₂} : Finset ι) := by
          rw [← huniv]
          exact mem_univ i
        rcases mem_insert.mp hmem with rfl | hi₂
        · omega
        · rw [mem_singleton.mp hi₂]
          omega
    · by_cases hfull : ∃ i₀ : ι, a i₀ = m' + 1
      · obtain ⟨i₀, hi₀⟩ := hfull
        refine ⟨x i₀, fun j ↦ ?_⟩
        by_cases hji : j = i₀
        · subst hji
          rw [hammingDist_self, zero_add]
          exact ha_le j
        · have hp := hpair i₀ j (Ne.symm hji)
          omega
      · push Not at hfull
        have ha_le' : ∀ i : ι, a i ≤ m' := fun i ↦ by
          have h1 := ha_le i
          have h2 := hfull i
          omega
        have hm' : 1 ≤ m' := by
          obtain ⟨i₀⟩ := Fintype.card_pos_iff.mp (by omega : 0 < Fintype.card ι)
          have h1 := ha_pos i₀
          have h2 := ha_le' i₀
          omega
        obtain ⟨b, hsafe, hsum_b⟩ := exists_good_coord_bit hm' (by omega) x htot
        let a' : ι → ℕ := fun i ↦ if x i 0 = b then a i - 1 else a i
        let ι' := {i : ι // 1 ≤ a' i}
        have htot' : ∑ i : ι', a' i.1 ≤ 2 * m' - 1 := by
          have hsub_sum : ∑ i : ι', a' i.1 ≤ ∑ i : ι, a' i :=
            (sum_map (Finset.univ : Finset ι') (Function.Embedding.subtype _) a').symm.trans_le
              (sum_le_sum_of_subset (subset_univ _))
          have ha'_ident :
              (∑ i : ι, a' i) + (Finset.univ.filter (fun i : ι ↦ x i 0 = b)).card =
                ∑ i : ι, a i := by
            have hpoint :
                ∀ i : ι, a' i + (if x i 0 = b then 1 else 0) = a i := fun i ↦ by
              have hpos := ha_pos i
              by_cases hxi : x i 0 = b <;> simp only [a', hxi, ↓reduceIte] <;> omega
            calc
              (∑ i : ι, a' i) + (Finset.univ.filter (fun i : ι ↦ x i 0 = b)).card
                = (∑ i : ι, a' i) + ∑ i : ι, (if x i 0 = b then 1 else 0) := by
                    rw [card_filter]
              _ = ∑ i : ι, (a' i + (if x i 0 = b then 1 else 0)) := sum_add_distrib.symm
              _ = ∑ i : ι, a i := sum_congr rfl fun i _ ↦ hpoint i
          omega
        have hpair' :
            ∀ i j : ι', i ≠ j →
              hammingDist (Fin.tail (x i.1)) (Fin.tail (x j.1)) + a' i.1 + a' j.1 ≤ 2 * m' := by
          intro i j hij
          have hij_val : i.1 ≠ j.1 := Subtype.coe_ne_coe.mpr hij
          have hcons := hammingDist_fin_succ (x i.1) (x j.1)
          have hp := hpair i.1 j.1 hij_val
          have hpi := ha_pos i.1
          have hpj := ha_pos j.1
          by_cases hxi : x i.1 0 = b <;> by_cases hxj : x j.1 0 = b
          · simp only [a', hxi, hxj, ↓reduceIte]
            omega
          · have hneq : x i.1 0 ≠ x j.1 0 := fun h ↦ hxj (h ▸ hxi)
            simp only [hneq, ne_eq, not_false_eq_true, ↓reduceIte] at hcons
            simp only [a', hxi, hxj, ↓reduceIte]
            omega
          · have hneq : x i.1 0 ≠ x j.1 0 := fun h ↦ hxi (h.symm ▸ hxj)
            simp only [hneq, ne_eq, not_false_eq_true, ↓reduceIte] at hcons
            simp only [a', hxi, hxj, ↓reduceIte]
            omega
          · have hxi_not : x i.1 0 = !b := by
              cases hx0 : x i.1 0 <;> cases b <;> simp_all
            have hxj_not : x j.1 0 = !b := by
              cases hy0 : x j.1 0 <;> cases b <;> simp_all
            have hs := hsafe i.1 j.1 hij_val hxi_not hxj_not
            simp only [a', hxi, hxj, ↓reduceIte]
            omega
        obtain ⟨y', hy'⟩ := ih
          (x := fun i : ι' ↦ Fin.tail (x i.1))
          (a := fun i : ι' ↦ a' i.1)
          (fun i ↦ i.2)
          (fun i ↦ by
            have h := ha_le' i.1
            by_cases hxi : x i.1 0 = b <;> simp only [a', hxi, ↓reduceIte] <;> omega)
          hpair' htot'
        have hy'_all : ∀ i : ι, hammingDist y' (Fin.tail (x i)) + a' i ≤ m' := by
          intro i
          by_cases hi : 1 ≤ a' i
          · exact hy' ⟨i, hi⟩
          · have htail_le : hammingDist y' (Fin.tail (x i)) ≤ m' := by
              simpa only [Fintype.card_fin] using
                (hammingDist_le_card_fintype (x := y') (y := Fin.tail (x i)))
            omega
        refine ⟨Fin.cons b y', fun i ↦ ?_⟩
        have hcons := hammingDist_fin_succ (Fin.cons b y') (x i)
        rw [Fin.cons_zero, Fin.tail_cons] at hcons
        have hred := hy'_all i
        have hpi := ha_pos i
        by_cases hxi : x i 0 = b
        · simp only [hxi, ne_self_iff_false, ↓reduceIte, zero_add] at hcons
          simp only [a', hxi, ↓reduceIte] at hred
          omega
        · have hneq : b ≠ x i 0 := Ne.symm hxi
          simp only [hneq, ne_eq, not_false_eq_true, ↓reduceIte] at hcons
          simp only [a', hxi, ↓reduceIte] at hred
          omega

/-- Specialization of `exists_hammingDist_add_le_of_sum_le` to `d` Boolean vectors
`x : Fin d → Fin m → Bool` and demands `a : Fin d → ℕ`. -/
theorem exists_hammingDist_add_le {m d : ℕ} {x : Fin d → Fin m → Bool} {a : Fin d → ℕ}
    (ha_pos : ∀ i, 1 ≤ a i) (ha_le : ∀ i, a i ≤ m)
    (hpair : ∀ i j, i ≠ j → hammingDist (x i) (x j) + a i + a j ≤ 2 * m)
    (htot : ∑ i : Fin d, a i ≤ 2 * m - 1) :
    ∃ y : Fin m → Bool, ∀ i, hammingDist y (x i) + a i ≤ m :=
  exists_hammingDist_add_le_of_sum_le ha_pos ha_le hpair htot

/-- Finite-coordinate-type version of `exists_hammingDist_add_le_of_sum_le` for Boolean
vectors `x : ι → α → Bool` over an arbitrary finite type `α` with `Fintype.card α = m`. -/
theorem exists_hammingDist_add_le_of_card_eq {ι α : Type*} [Fintype ι] [Fintype α] {m : ℕ}
    (hm : Fintype.card α = m) {x : ι → α → Bool} {a : ι → ℕ}
    (ha_pos : ∀ i, 1 ≤ a i) (ha_le : ∀ i, a i ≤ m)
    (hpair : ∀ i j, i ≠ j → hammingDist (x i) (x j) + a i + a j ≤ 2 * m)
    (htot : ∑ i : ι, a i ≤ 2 * m - 1) :
    ∃ y : α → Bool, ∀ i, hammingDist y (x i) + a i ≤ m := by
  let e : α ≃ Fin m := Fintype.equivOfCardEq (by rw [hm, Fintype.card_fin])
  have hdist_comp : ∀ u v : α → Bool, hammingDist (u ∘ e.symm) (v ∘ e.symm) = hammingDist u v := by
    intro u v
    simp only [hammingDist, Function.comp_apply]
    exact card_equiv e.symm (by simp)
  obtain ⟨y₀, hy₀⟩ := exists_hammingDist_add_le_of_sum_le
    (x := fun i ↦ x i ∘ e.symm) ha_pos ha_le
    (fun i j hij ↦ by rw [hdist_comp]; exact hpair i j hij) htot
  refine ⟨y₀ ∘ e, fun i ↦ ?_⟩
  have hcomp : (y₀ ∘ e) ∘ e.symm = y₀ := by
    ext k
    simp
  rw [← hdist_comp (y₀ ∘ e) (x i), hcomp]
  exact hy₀ i

end HammingBalls

end Papers.arxiv_2608_15257
