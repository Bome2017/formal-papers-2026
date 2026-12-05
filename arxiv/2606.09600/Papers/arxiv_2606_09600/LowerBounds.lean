module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Florath, "Formal Foundations and
   Proof-Carrying Certificates for q-ary Covering Codes in Lean 4", arXiv:2606.09600 (v1),
   https://arxiv.org/abs/2606.09600v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_09600.SmallCases
public import Papers.arxiv_2606_09600.SphereBound

/-!
# Combinatorial Lower Bounds and Small Exact Covering Certificates

Formalizes the combinatorial lower bounds and matching small-code exactness certificates of
Section 9.5 (`subsec:db-selected-exact`) and Table 5 (`tab:selected-db-certificates`) of Andreas
Florath, *Formal Foundations and Proof-Carrying Certificates for q-ary Covering Codes in Lean 4*
(`arXiv:2606.09600v1`), proved purely algebraically and combinatorially under standard Lean axioms
without `native_decide`.

## Main declarations
* `Papers.arxiv_2606_09600.sparseSlice331_ineq`,
  `Papers.arxiv_2606_09600.sparseSlice331Lower_valid`,
  `Papers.arxiv_2606_09600.sparseSlice431Lower_valid`,
  `Papers.arxiv_2606_09600.sparseSlice931Lower_valid`.
* `Papers.arxiv_2606_09600.smallLowerTernary331Lower_valid`.
* `Papers.arxiv_2606_09600.word5`,
  `Papers.arxiv_2606_09600.binary251Code`,
  `Papers.arxiv_2606_09600.binary251Upper_valid`,
  `Papers.arxiv_2606_09600.smallLowerBinary251Lower_valid`,
  `Papers.arxiv_2606_09600.qaryKSpec_binary251`.
* `Papers.arxiv_2606_09600.word6`,
  `Papers.arxiv_2606_09600.binary262Code`,
  `Papers.arxiv_2606_09600.binary262Upper_valid`,
  `Papers.arxiv_2606_09600.smallLowerBinary262Lower_valid`,
  `Papers.arxiv_2606_09600.qaryKSpec_binary262`.

## Source correspondence
* `CoveringCodesFormalization-Initial.tex`, Section 9.5,
  Table 5, Appendix A.

## Formalization Notes
None.
-/

public section

namespace Papers.arxiv_2606_09600

section SparseSliceLower

private lemma dist_three_eq {q : ℕ} (x y : QaryWord q 3) :
    dist x y = (if x 0 ≠ y 0 then 1 else 0) + (if x 1 ≠ y 1 then 1 else 0) +
      (if x 2 ≠ y 2 then 1 else 0) := by
  rw [dist_eq_card_filter, Finset.card_filter, Fin.sum_univ_three]

private def word3 {q : ℕ} (a b c : Fin q) : QaryWord q 3 :=
  fun k ↦ match k.1 with | 0 => a | 1 => b | _ => c

@[simp] private lemma word3_zero {q : ℕ} (a b c : Fin q) : word3 a b c 0 = a := by rfl
@[simp] private lemma word3_one {q : ℕ} (a b c : Fin q) : word3 a b c 1 = b := by rfl
@[simp] private lemma word3_two {q : ℕ} (a b c : Fin q) : word3 a b c 2 = c := by rfl

private lemma card_sub_le_filter_forall_ne {α β : Type*} [Fintype β] [DecidableEq β]
    (S : Finset α) (f : α → β) :
    Fintype.card β - S.card ≤ (Finset.univ.filter fun y ↦ ∀ c ∈ S, f c ≠ y).card := by
  have heq : (Finset.univ.filter fun y ↦ ∀ c ∈ S, f c ≠ y) = Finset.univ \ S.image f := by
    ext y; simp
  have hcard := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (S.image f))
  rw [← heq, Finset.card_univ] at hcard
  have himg : (S.image f).card ≤ S.card := Finset.card_image_le
  omega

/-- Sparse-slice inequality for length-three radius-one covering codes: if `S` is the fiber of
words in `C` with first coordinate `a`, then `(q - S.card) ^ 2 + S.card ≤ C.card`. -/
theorem sparseSlice331_ineq {q : ℕ} {C : Finset (QaryWord q 3)} (hC : CoversFinset C 1)
    (a : Fin q) :
    (q - (C.filter fun c ↦ c 0 = a).card) ^ 2 + (C.filter fun c ↦ c 0 = a).card ≤ C.card := by
  let S : Finset (QaryWord q 3) := C.filter fun c ↦ c 0 = a
  let U₁ : Finset (Fin q) := Finset.univ.filter fun y ↦ ∀ c ∈ S, c 1 ≠ y
  let U₂ : Finset (Fin q) := Finset.univ.filter fun y ↦ ∀ c ∈ S, c 2 ≠ y
  have hS_le : S.card ≤ C.card := Finset.card_filter_le C _
  have hU₁ : q - S.card ≤ U₁.card := by
    simpa [U₁, Fintype.card_fin] using card_sub_le_filter_forall_ne S (fun c ↦ c 1)
  have hU₂ : q - S.card ≤ U₂.card := by
    simpa [U₂, Fintype.card_fin] using card_sub_le_filter_forall_ne S (fun c ↦ c 2)
  have hsub : U₁ ×ˢ U₂ ⊆ (C \ S).image fun c ↦ (c 1, c 2) := by
    rintro ⟨y₁, y₂⟩ hp
    rcases Finset.mem_product.mp hp with ⟨hy₁, hy₂⟩
    simp only [U₁, U₂, Finset.mem_filter, Finset.mem_univ, true_and] at hy₁ hy₂
    obtain ⟨c, hc, hdist⟩ := (coversFinset_def C 1).mp hC (word3 a y₁ y₂)
    rw [dist_three_eq, word3_zero, word3_one, word3_two] at hdist
    have hnotS : c ∉ S := by
      intro hcS
      have hne₁ : y₁ ≠ c 1 := (hy₁ c hcS).symm
      have hne₂ : y₂ ≠ c 2 := (hy₂ c hcS).symm
      simp [hne₁, hne₂] at hdist
    have hne0 : a ≠ c 0 := fun h ↦ hnotS (Finset.mem_filter.mpr ⟨hc, h.symm⟩)
    have h1 : c 1 = y₁ := by
      by_contra hne1
      have hne1' : y₁ ≠ c 1 := fun h ↦ hne1 h.symm
      simp [hne0, hne1'] at hdist
      split_ifs at hdist <;> omega
    have h2 : c 2 = y₂ := by
      by_contra hne2
      have hne2' : y₂ ≠ c 2 := fun h ↦ hne2 h.symm
      simp [hne0, hne2'] at hdist
    exact Finset.mem_image.mpr ⟨c, Finset.mem_sdiff.mpr ⟨hc, hnotS⟩, Prod.ext h1 h2⟩
  have hsq : (q - S.card) ^ 2 ≤ (C \ S).card := by
    calc
      (q - S.card) ^ 2 = (q - S.card) * (q - S.card) := Nat.pow_two _
      _ ≤ U₁.card * U₂.card := Nat.mul_le_mul hU₁ hU₂
      _ = (U₁ ×ˢ U₂).card := (Finset.card_product U₁ U₂).symm
      _ ≤ ((C \ S).image fun c ↦ (c 1, c 2)).card := Finset.card_le_card hsub
      _ ≤ (C \ S).card := Finset.card_image_le
  have hdiff : (C \ S).card + S.card = C.card :=
    Finset.card_sdiff_add_card_eq_card (Finset.filter_subset _ C)
  dsimp only [S] at hsq hdiff hS_le
  omega

/-- General sparse-slice lower-bound theorem for `K_q(3, 1)`: if every minimum first-coordinate
fiber size `s` with `q * s < L` forces `L ≤ (q - s) ^ 2 + s`, then `K_q(3, 1) ≥ L`. -/
theorem sparseSlice331Lower_valid (q L : ℕ) (hq : 0 < q)
    (hL : ∀ s : ℕ, q * s < L → L ≤ (q - s) ^ 2 + s) : QaryKLower q 3 1 L := by
  rw [qaryKLower_def]
  intro C hC
  by_contra! hlt
  have hne : (Finset.univ : Finset (Fin q)).Nonempty := ⟨⟨0, hq⟩, Finset.mem_univ _⟩
  obtain ⟨a, -, ha_min⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin q))
    (fun b ↦ (C.filter fun c ↦ c 0 = b).card) hne
  have hsum : ∑ b : Fin q, (C.filter fun c ↦ c 0 = b).card = C.card :=
    (Finset.card_eq_sum_card_fiberwise (s := C) (t := (Finset.univ : Finset (Fin q)))
      (f := fun c ↦ c 0) fun c _ ↦ Finset.mem_coe.mpr (Finset.mem_univ (c 0))).symm
  have hmul : q * (C.filter fun c ↦ c 0 = a).card ≤ C.card := by
    calc
      q * (C.filter fun c ↦ c 0 = a).card
          = ∑ _b : Fin q, (C.filter fun c ↦ c 0 = a).card := by simp [Finset.sum_const]
      _ ≤ ∑ b : Fin q, (C.filter fun c ↦ c 0 = b).card :=
          Finset.sum_le_sum fun b _ ↦ ha_min b (Finset.mem_univ b)
      _ = C.card := hsum
  have hlt_mul : q * (C.filter fun c ↦ c 0 = a).card < L := lt_of_le_of_lt hmul hlt
  have hineq := sparseSlice331_ineq hC a
  have hbound := hL _ hlt_mul
  omega

/-- Sparse-slice lower bound `K_4(3, 1) ≥ 8` (Table 5). -/
theorem sparseSlice431Lower_valid : QaryKLower 4 3 1 8 := by
  apply sparseSlice331Lower_valid 4 8 (by decide)
  intro s hs
  have hs_le : s ≤ 1 := by omega
  interval_cases s <;> decide

/-- Sparse-slice lower bound `K_9(3, 1) ≥ 36` (Table 5). -/
theorem sparseSlice931Lower_valid : QaryKLower 9 3 1 36 := by
  apply sparseSlice331Lower_valid 9 36 (by decide)
  intro s hs
  have hs_le : s ≤ 3 := by omega
  interval_cases s <;> decide

end SparseSliceLower

section TernaryOverlapLower

private lemma card_ge_of_subset {α : Type*} {s t : Finset α} {k : ℕ}
    (hk : k ≤ s.card) (hsub : s ⊆ t) : k ≤ t.card :=
  hk.trans (Finset.card_le_card hsub)

/-- Ternary overlap-counting lower bound `K_3(3, 1) ≥ 5` (Section 9.5 & Table 5). -/
theorem smallLowerTernary331Lower_valid : QaryKLower 3 3 1 5 := by
  rw [qaryKLower_def]
  intro C hC
  by_contra! hlt
  have hcard_gt : 3 < C.card := by
    have hsb := sphere_covering_bound C hC
    rw [qaryBallVolume_one_radius] at hsb
    norm_num at hsb
    omega
  have hcard_eq : C.card = 4 := by omega
  have hlt_univ : (Finset.univ : Finset (Fin 3)).card < C.card := by simp [hcard_eq]
  obtain ⟨c₁, hc₁, c₂, hc₂, hne, h0⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    hlt_univ (f := fun c : QaryWord 3 3 ↦ c 0) (fun _ _ ↦ Finset.mem_univ _)
  have hinter : 2 ≤ (ballFinset c₁ 1 ∩ ballFinset c₂ 1).card := by
    by_cases h12 : dist c₁ c₂ ≤ 1
    · have hsub : ({c₁, c₂} : Finset (QaryWord 3 3)) ⊆ ballFinset c₁ 1 ∩ ballFinset c₂ 1 := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hw1 | hw2
        · rw [hw1]; exact Finset.mem_inter.mpr
            ⟨center_mem_ballFinset c₁ 1, mem_ballFinset_iff.mpr h12⟩
        · rw [hw2]; exact Finset.mem_inter.mpr
            ⟨mem_ballFinset_iff.mpr (by rw [dist_comm]; exact h12), center_mem_ballFinset c₂ 1⟩
      exact card_ge_of_subset (Finset.card_pair hne).ge hsub
    · have h1 : c₁ 1 ≠ c₂ 1 := by
        intro h1; apply h12; rw [dist_three_eq]
        simp only [h0, h1, ne_eq, not_true_eq_false, ↓reduceIte, add_zero, zero_add]
        split_ifs <;> omega
      let w₁ : QaryWord 3 3 := word3 (c₁ 0) (c₂ 1) (c₁ 2)
      let w₂ : QaryWord 3 3 := word3 (c₁ 0) (c₁ 1) (c₂ 2)
      have hwne : w₁ ≠ w₂ := fun heq ↦ h1 (congrFun heq 1).symm
      have hsub : ({w₁, w₂} : Finset (QaryWord 3 3)) ⊆ ballFinset c₁ 1 ∩ ballFinset c₂ 1 := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl
        · refine Finset.mem_inter.mpr ⟨mem_ballFinset_iff.mpr ?_, mem_ballFinset_iff.mpr ?_⟩
          · rw [dist_three_eq]; simp only [w₁, word3_zero, word3_one, word3_two]
            split_ifs <;> omega
          · rw [dist_three_eq]; simp only [w₁, word3_zero, word3_one, word3_two, h0]
            split_ifs <;> omega
        · refine Finset.mem_inter.mpr ⟨mem_ballFinset_iff.mpr ?_, mem_ballFinset_iff.mpr ?_⟩
          · rw [dist_three_eq]; simp only [w₂, word3_zero, word3_one, word3_two]
            split_ifs <;> omega
          · rw [dist_three_eq]; simp only [w₂, word3_zero, word3_one, word3_two, h0]
            split_ifs <;> omega
      exact card_ge_of_subset (Finset.card_pair hwne).ge hsub
  have hunion : (ballFinset c₁ 1 ∪ ballFinset c₂ 1).card ≤ 12 := by
    have hiu := Finset.card_inter_add_card_union (ballFinset c₁ 1) (ballFinset c₂ 1)
    have hb₁ : (ballFinset c₁ 1).card = 7 := by
      rw [qaryBallVolume_eq_card, qaryBallVolume_one_radius]
    have hb₂ : (ballFinset c₂ 1).card = 7 := by
      rw [qaryBallVolume_eq_card, qaryBallVolume_one_radius]
    omega
  let D : Finset (QaryWord 3 3) := (C.erase c₁).erase c₂
  have hD_card : D.card = 2 := by
    have h1 : (C.erase c₁).card = 3 := by rw [Finset.card_erase_of_mem hc₁, hcard_eq]
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hc₂⟩), h1]
  have hcover : (Finset.univ : Finset (QaryWord 3 3)) ⊆
      (ballFinset c₁ 1 ∪ ballFinset c₂ 1) ∪ D.biUnion fun c ↦ ballFinset c 1 := by
    intro x _
    obtain ⟨c, hc, hdist⟩ := (coversFinset_def C 1).mp hC x
    by_cases heq₁ : c = c₁
    · exact Finset.mem_union_left _ (Finset.mem_union_left _
        (heq₁ ▸ mem_ballFinset_iff.mpr hdist))
    · by_cases heq₂ : c = c₂
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (heq₂ ▸ mem_ballFinset_iff.mpr hdist))
      · exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr
          ⟨c, Finset.mem_erase.mpr ⟨heq₂, Finset.mem_erase.mpr ⟨heq₁, hc⟩⟩,
            mem_ballFinset_iff.mpr hdist⟩)
  have h27 : 27 ≤ (ballFinset c₁ 1 ∪ ballFinset c₂ 1).card +
      (D.biUnion fun c ↦ ballFinset c 1).card := by
    calc 27 = (Finset.univ : Finset (QaryWord 3 3)).card := by simp
      _ ≤ _ := Finset.card_le_card hcover
      _ ≤ _ := Finset.card_union_le _ _
  have hbi : (D.biUnion fun c ↦ ballFinset c 1).card ≤ 14 := by
    calc (D.biUnion fun c ↦ ballFinset c 1).card
      _ ≤ ∑ c ∈ D, (ballFinset c 1).card := Finset.card_biUnion_le
      _ = ∑ _c ∈ D, 7 := Finset.sum_congr rfl fun c _ ↦ by
          rw [qaryBallVolume_eq_card, qaryBallVolume_one_radius]
      _ = 14 := by simp [Finset.sum_const, hD_card]
  omega

end TernaryOverlapLower

section BinaryWordHelpers

private lemma fin2_eq_zero_or_one (a : Fin 2) : a = 0 ∨ a = 1 := by fin_cases a <;> simp

private lemma fin2_ne_zero_iff (a : Fin 2) : a ≠ 0 ↔ a = 1 := by
  rcases fin2_eq_zero_or_one a with rfl | rfl <;> simp

private lemma fin2_ne_one_iff (a : Fin 2) : a ≠ 1 ↔ a = 0 := by
  rcases fin2_eq_zero_or_one a with rfl | rfl <;> simp

private lemma le_dist_of_subset {q n : ℕ} (x y : QaryWord q n) {k : ℕ} {s : Finset (Fin n)}
    (hs : k ≤ s.card) (hsub : ∀ i ∈ s, x i ≠ y i) : k ≤ dist x y := by
  rw [dist_eq_card_filter]
  exact card_ge_of_subset hs fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hsub i hi⟩

private lemma card_univ_sdiff_pair {n : ℕ} {a b : Fin n} (hab : a ≠ b) :
    (Finset.univ \ ({a, b} : Finset (Fin n))).card = n - 2 := by
  have hpair : ({a, b} : Finset (Fin n)).card = 2 := Finset.card_pair hab
  have hdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ ({a, b} : Finset (Fin n)))
  rw [Finset.card_univ, Fintype.card_fin, hpair] at hdiff
  omega

private lemma mem_univ_sdiff_pair {n : ℕ} {a b j : Fin n}
    (hj : j ∈ Finset.univ \ ({a, b} : Finset (Fin n))) : j ≠ a ∧ j ≠ b := by
  simpa [not_or] using (Finset.mem_sdiff.mp hj).2

private def binWeight {n : ℕ} (x : QaryWord 2 n) : ℕ :=
  (Finset.univ.filter fun i : Fin n ↦ x i = 1).card

private lemma binWeight_const_zero (n : ℕ) : binWeight (constQaryWord 2 n 0) = 0 := by
  simp [binWeight]

private lemma dist_const_zero_eq_binWeight {n : ℕ} (x : QaryWord 2 n) :
    dist x (constQaryWord 2 n 0) = binWeight x := by
  rw [dist_constQaryWord_eq_card_filter_ne]
  simp only [binWeight, fin2_ne_zero_iff]

private lemma binWeight_eq_zero_iff {n : ℕ} (x : QaryWord 2 n) :
    binWeight x = 0 ↔ x = constQaryWord 2 n 0 := by
  rw [← dist_const_zero_eq_binWeight, dist_eq_zero_iff]

private lemma binWeight_le_length {n : ℕ} (x : QaryWord 2 n) : binWeight x ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)

private lemma binWeight_add_zeros {n : ℕ} (x : QaryWord 2 n) :
    binWeight x + (Finset.univ.filter fun i : Fin n ↦ x i = 0).card = n := by
  have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun i : Fin n ↦ x i = 1)
  have heq : (Finset.univ.filter fun i : Fin n ↦ ¬ x i = 1) =
      Finset.univ.filter fun i : Fin n ↦ x i = 0 := by
    ext i; simp [fin2_ne_one_iff]
  rw [heq] at hpart
  simpa [binWeight] using hpart

private def indWord {n : ℕ} (T : Finset (Fin n)) : QaryWord 2 n :=
  fun i ↦ if i ∈ T then 1 else 0

private lemma indWord_apply {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    indWord T i = if i ∈ T then 1 else 0 := by rfl

private lemma binWeight_indWord {n : ℕ} (T : Finset (Fin n)) :
    binWeight (indWord T) = T.card := by
  have hfil : (Finset.univ.filter fun i : Fin n ↦ indWord T i = 1) = T := by
    ext i; by_cases hi : i ∈ T <;> simp [indWord_apply, hi]
  rw [binWeight, hfil]

private lemma indWord_injective {n : ℕ} : Function.Injective (indWord (n := n)) := by
  intro T₁ T₂ heq
  ext i
  have hi := congrFun heq i
  by_cases h₁ : i ∈ T₁ <;> by_cases h₂ : i ∈ T₂ <;> simp [indWord_apply, h₁, h₂] at hi ⊢

private lemma eq_indWord_support {n : ℕ} (u : QaryWord 2 n) :
    u = indWord (Finset.univ.filter fun i : Fin n ↦ u i = 1) := by
  funext i
  rcases fin2_eq_zero_or_one (u i) with hi | hi <;> simp [indWord_apply, hi]

private lemma dist_indWord_eq {n : ℕ} (A B : Finset (Fin n)) :
    dist (indWord A) (indWord B) = (A \ B).card + (B \ A).card := by
  rw [dist_eq_card_filter]
  have hfil : (Finset.univ.filter fun i : Fin n ↦ indWord A i ≠ indWord B i) =
      (A \ B) ∪ (B \ A) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Finset.mem_sdiff]
    by_cases hA : i ∈ A <;> by_cases hB : i ∈ B <;> simp [indWord_apply, hA, hB]
  have hdisj : Disjoint (A \ B) (B \ A) := Finset.disjoint_left.mpr fun _ h1 h2 ↦
    (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rw [hfil, Finset.card_union_of_disjoint hdisj]

private lemma dist_indWord_of_subset {n : ℕ} {A B : Finset (Fin n)} (hAB : A ⊆ B) :
    dist (indWord A) (indWord B) = B.card - A.card := by
  rw [dist_indWord_eq, Finset.sdiff_eq_empty_iff_subset.mpr hAB, Finset.card_empty, zero_add]
  have h := Finset.card_sdiff_add_card_eq_card hAB
  omega

private def xorWord {n : ℕ} (c x : QaryWord 2 n) : QaryWord 2 n :=
  fun i ↦ x i + c i

private lemma xorWord_involutive {n : ℕ} (c x : QaryWord 2 n) :
    xorWord c (xorWord c x) = x := by
  funext i; dsimp only [xorWord]
  rcases fin2_eq_zero_or_one (x i) with hx | hx <;>
    rcases fin2_eq_zero_or_one (c i) with hc | hc <;> simp [hx, hc]

private lemma xorWord_self {n : ℕ} (c : QaryWord 2 n) :
    xorWord c c = constQaryWord 2 n 0 := by
  funext i; dsimp only [xorWord]; rw [constQaryWord_apply]
  rcases fin2_eq_zero_or_one (c i) with hc | hc <;> simp [hc]

private lemma dist_xorWord {n : ℕ} (c x y : QaryWord 2 n) :
    dist (xorWord c x) (xorWord c y) = dist x y := by
  rw [dist_eq_card_filter, dist_eq_card_filter]
  congr 1; ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, xorWord]
  rcases fin2_eq_zero_or_one (x i) with hx | hx <;>
    rcases fin2_eq_zero_or_one (y i) with hy | hy <;>
    rcases fin2_eq_zero_or_one (c i) with hc | hc <;> simp [hx, hy]

private lemma coversFinset_image_xorWord {n r : ℕ} (c : QaryWord 2 n)
    {C : Finset (QaryWord 2 n)} (hC : CoversFinset C r) :
    CoversFinset (C.image (xorWord c)) r := by
  rw [coversFinset_def] at hC ⊢
  intro x
  obtain ⟨u, hu, hdist⟩ := hC (xorWord c x)
  refine ⟨xorWord c u, Finset.mem_image_of_mem _ hu, ?_⟩
  rw [← dist_xorWord c x (xorWord c u), xorWord_involutive]
  exact hdist

private def flipCoord {n : ℕ} (x : QaryWord 2 n) (j : Fin n) : QaryWord 2 n :=
  fun i ↦ if i = j then x j + 1 else x i

private lemma flipCoord_apply_self {n : ℕ} (x : QaryWord 2 n) (j : Fin n) :
    flipCoord x j j = x j + 1 := by simp [flipCoord]

private lemma flipCoord_apply_ne {n : ℕ} (x : QaryWord 2 n) {i j : Fin n} (hij : i ≠ j) :
    flipCoord x j i = x i := by simp [flipCoord, hij]

private lemma flipCoord_involutive {n : ℕ} (x : QaryWord 2 n) (j : Fin n) :
    flipCoord (flipCoord x j) j = x := by
  funext i; by_cases hij : i = j
  · subst hij; simp only [flipCoord_apply_self]
    rcases fin2_eq_zero_or_one (x i) with hx | hx <;> simp [hx]
  · rw [flipCoord_apply_ne _ hij, flipCoord_apply_ne _ hij]

private lemma flipCoord_injective {n : ℕ} (x : QaryWord 2 n) :
    Function.Injective (flipCoord x) := by
  intro j₁ j₂ h; by_contra hne
  have hj₁ := congrFun h j₁
  rw [flipCoord_apply_self, flipCoord_apply_ne x hne] at hj₁
  rcases fin2_eq_zero_or_one (x j₁) with hx | hx <;> simp [hx] at hj₁

private lemma dist_flipCoord {n : ℕ} (x : QaryWord 2 n) (j : Fin n) :
    dist (flipCoord x j) x = 1 := by
  rw [dist_eq_card_filter]
  have hfil : (Finset.univ.filter fun i : Fin n ↦ flipCoord x j i ≠ x i) = {j} := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    by_cases hij : i = j
    · subst hij; rw [flipCoord_apply_self]
      rcases fin2_eq_zero_or_one (x i) with hx | hx <;> simp [hx]
    · simp [flipCoord_apply_ne x hij, hij]
  rw [hfil, Finset.card_singleton]

private lemma binWeight_flipCoord_of_zero {n : ℕ} {x : QaryWord 2 n} {j : Fin n}
    (hj : x j = 0) : binWeight (flipCoord x j) = binWeight x + 1 := by
  have hfil : (Finset.univ.filter fun i : Fin n ↦ flipCoord x j i = 1) =
      insert j (Finset.univ.filter fun i : Fin n ↦ x i = 1) := by
    ext i; by_cases hij : i = j
    · subst hij; simp [flipCoord_apply_self, hj]
    · simp [flipCoord_apply_ne x hij, hij]
  have hnot : j ∉ Finset.univ.filter fun i : Fin n ↦ x i = 1 := by simp [hj]
  simp only [binWeight]; rw [hfil, Finset.card_insert_of_notMem hnot]

private lemma binWeight_flipCoord_of_one {n : ℕ} {x : QaryWord 2 n} {j : Fin n}
    (hj : x j = 1) : binWeight (flipCoord x j) + 1 = binWeight x := by
  have hfil : (Finset.univ.filter fun i : Fin n ↦ x i = 1) =
      insert j (Finset.univ.filter fun i : Fin n ↦ flipCoord x j i = 1) := by
    ext i; by_cases hij : i = j
    · subst hij; simp [flipCoord_apply_self, hj]
    · simp [flipCoord_apply_ne x hij, hij]
  have hnot : j ∉ Finset.univ.filter fun i : Fin n ↦ flipCoord x j i = 1 := by
    simp [flipCoord_apply_self, hj]
  simp only [binWeight]; rw [hfil, Finset.card_insert_of_notMem hnot]

private lemma binWeight_flipCoord_parity {n : ℕ} (x : QaryWord 2 n) (j : Fin n) :
    binWeight (flipCoord x j) % 2 ≠ binWeight x % 2 := by
  rcases fin2_eq_zero_or_one (x j) with hj | hj
  · rw [binWeight_flipCoord_of_zero hj]; omega
  · have h := binWeight_flipCoord_of_one hj; omega

private lemma ballFinset_one_eq {n : ℕ} (c : QaryWord 2 n) :
    ballFinset c 1 = insert c (Finset.univ.image (flipCoord c)) := by
  ext x
  rw [mem_ballFinset_iff, Finset.mem_insert, Finset.mem_image]
  constructor
  · intro hx
    by_cases hxc : x = c
    · exact Or.inl hxc
    · have hpos : 0 < dist x c := Nat.pos_of_ne_zero fun h0 ↦ hxc ((dist_eq_zero_iff x c).mp h0)
      have hdist1 : dist x c = 1 := by omega
      rw [dist_eq_card_filter, Finset.card_eq_one] at hdist1
      obtain ⟨j, hj⟩ := hdist1
      refine Or.inr ⟨j, Finset.mem_univ j, ?_⟩
      funext i
      by_cases hij : i = j
      · subst hij
        have hmem : i ∈ Finset.univ.filter fun k : Fin n ↦ x k ≠ c k := by
          rw [hj]; exact Finset.mem_singleton_self i
        have hne : x i ≠ c i := (Finset.mem_filter.mp hmem).2
        rw [flipCoord_apply_self]
        rcases fin2_eq_zero_or_one (x i) with hx' | hx' <;>
          rcases fin2_eq_zero_or_one (c i) with hc' | hc' <;> simp_all
      · have hnot : i ∉ Finset.univ.filter fun k : Fin n ↦ x k ≠ c k := by
          rw [hj]; exact Finset.notMem_singleton.mpr hij
        have heq : x i = c i := by
          by_contra hne; exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩)
        rw [flipCoord_apply_ne c hij, heq]
  · rintro (rfl | ⟨j, -, rfl⟩)
    · simp
    · rw [dist_flipCoord]

end BinaryWordHelpers

section Binary251

/-- Construct a length-5 binary word `(a, b, c, d, e)`. -/
def word5 (a b c d e : Fin 2) : QaryWord 2 5 :=
  fun i ↦ match i.1 with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e

/-- Definitional expansion of `word5`. -/
theorem word5_def (a b c d e : Fin 2) :
    word5 a b c d e = fun i : Fin 5 ↦
      match i.1 with | 0 => a | 1 => b | 2 => c | 3 => d | _ => e := by rfl

/-- Coordinate `0` of `word5`. -/
@[simp, grind =] theorem word5_zero (a b c d e : Fin 2) : word5 a b c d e 0 = a := by rfl

/-- Coordinate `1` of `word5`. -/
@[simp, grind =] theorem word5_one (a b c d e : Fin 2) : word5 a b c d e 1 = b := by rfl

/-- Coordinate `2` of `word5`. -/
@[simp, grind =] theorem word5_two (a b c d e : Fin 2) : word5 a b c d e 2 = c := by rfl

/-- Coordinate `3` of `word5`. -/
@[simp, grind =] theorem word5_three (a b c d e : Fin 2) : word5 a b c d e 3 = d := by rfl

/-- Coordinate `4` of `word5`. -/
@[simp, grind =] theorem word5_four (a b c d e : Fin 2) : word5 a b c d e 4 = e := by rfl

private lemma dist_five_eq (x y : QaryWord 2 5) :
    dist x y = (if x 0 ≠ y 0 then 1 else 0) + (if x 1 ≠ y 1 then 1 else 0) +
      (if x 2 ≠ y 2 then 1 else 0) + (if x 3 ≠ y 3 then 1 else 0) +
      (if x 4 ≠ y 4 then 1 else 0) := by
  rw [dist_eq_card_filter, Finset.card_filter, Fin.sum_univ_five]

/-- Explicit 7-word binary radius-1 covering code of length 5 (`K_2(5, 1) ≤ 7`):
`({000} × {01, 10, 11}) ∪ ({011, 101, 110} × {00}) ∪ {11111}`. -/
def binary251Code : Finset (QaryWord 2 5) :=
  {word5 0 0 0 0 1, word5 0 0 0 1 0, word5 0 0 0 1 1,
   word5 0 1 1 0 0, word5 1 0 1 0 0, word5 1 1 0 0 0,
   word5 1 1 1 1 1}

/-- Definitional expansion of `binary251Code`. -/
theorem binary251Code_def :
    binary251Code =
      {word5 0 0 0 0 1, word5 0 0 0 1 0, word5 0 0 0 1 1,
       word5 0 1 1 0 0, word5 1 0 1 0 0, word5 1 1 0 0 0,
       word5 1 1 1 1 1} := by
  rfl

/-- Cardinality bound `binary251Code.card ≤ 7`. -/
theorem card_binary251Code_le : binary251Code.card ≤ 7 := by
  rw [binary251Code_def]
  repeat refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

private lemma mem_binary251Code_head0 {a b : Fin 2} (hab : ¬ (a = 0 ∧ b = 0)) :
    word5 0 0 0 a b ∈ binary251Code := by
  rcases fin2_eq_zero_or_one a with rfl | rfl <;> rcases fin2_eq_zero_or_one b with rfl | rfl
  · exact False.elim (hab ⟨rfl, rfl⟩)
  all_goals simp [binary251Code_def]

/-- Analytical proof that `binary251Code` covers `{0, 1} ^ 5` at radius `1`. -/
theorem binary251Code_covers : CoversFinset binary251Code 1 := by
  rw [coversFinset_def]
  intro x
  by_cases hv0 : x 3 = 0 ∧ x 4 = 0
  · rcases hv0 with ⟨h3, h4⟩
    by_cases h0 : x 0 = 0
    · by_cases h12 : x 1 = 0 ∧ x 2 = 0
      · exact ⟨word5 0 0 0 0 1, by simp [binary251Code_def],
          by simp [dist_five_eq, h0, h12.1, h12.2, h3, h4]⟩
      · refine ⟨word5 0 1 1 0 0, by simp [binary251Code_def], ?_⟩
        rcases fin2_eq_zero_or_one (x 1) with h1 | h1 <;>
          rcases fin2_eq_zero_or_one (x 2) with h2 | h2
        · exact absurd ⟨h1, h2⟩ h12
        all_goals simp [dist_five_eq, h0, h1, h2, h3, h4]
    · have h0' : x 0 = 1 := (fin2_ne_zero_iff (x 0)).mp h0
      by_cases h1 : x 1 = 1
      · refine ⟨word5 1 1 0 0 0, by simp [binary251Code_def], ?_⟩
        rcases fin2_eq_zero_or_one (x 2) with h2 | h2 <;>
          simp [dist_five_eq, h0', h1, h2, h3, h4]
      · have h1' : x 1 = 0 := (fin2_ne_one_iff (x 1)).mp h1
        refine ⟨word5 1 0 1 0 0, by simp [binary251Code_def], ?_⟩
        rcases fin2_eq_zero_or_one (x 2) with h2 | h2 <;>
          simp [dist_five_eq, h0', h1', h2, h3, h4]
  · let d0 (a : Fin 2) : ℕ := if a ≠ 0 then 1 else 0
    let d1 (a : Fin 2) : ℕ := if a ≠ 1 then 1 else 0
    have hd01 : ∀ a : Fin 2, d0 a + d1 a = 1 := fun a ↦ by
      rcases fin2_eq_zero_or_one a with rfl | rfl <;> simp [d0, d1]
    let w3 : ℕ := d0 (x 0) + d0 (x 1) + d0 (x 2)
    by_cases hw3 : w3 ≤ 1
    · refine ⟨word5 0 0 0 (x 3) (x 4), mem_binary251Code_head0 hv0, ?_⟩
      rw [dist_five_eq]
      simp only [word5_zero, word5_one, word5_two, word5_three, word5_four, ne_self_iff_false,
        ↓reduceIte, add_zero]
      exact hw3
    · by_cases hv1 : x 3 = 1 ∧ x 4 = 1
      · refine ⟨word5 1 1 1 1 1, by simp [binary251Code_def], ?_⟩
        have s0 := hd01 (x 0); have s1 := hd01 (x 1); have s2 := hd01 (x 2)
        rw [dist_five_eq]
        simp only [word5_zero, word5_one, word5_two, word5_three, word5_four, hv1.1, hv1.2,
          ne_self_iff_false, ↓reduceIte, add_zero]
        dsimp only [w3, d0, d1] at hw3 s0 s1 s2 ⊢; omega
      · have h34 : (x 3 = 0 ∧ x 4 = 1) ∨ (x 3 = 1 ∧ x 4 = 0) := by
          rcases fin2_eq_zero_or_one (x 3) with h3 | h3 <;>
            rcases fin2_eq_zero_or_one (x 4) with h4 | h4
          · exact absurd ⟨h3, h4⟩ hv0
          · exact Or.inl ⟨h3, h4⟩
          · exact Or.inr ⟨h3, h4⟩
          · exact absurd ⟨h3, h4⟩ hv1
        rcases fin2_eq_zero_or_one (x 0) with h0 | h0 <;>
          rcases fin2_eq_zero_or_one (x 1) with h1 | h1 <;>
          rcases fin2_eq_zero_or_one (x 2) with h2 | h2
        · simp [w3, d0, h0, h1, h2] at hw3
        · simp [w3, d0, h0, h1, h2] at hw3
        · simp [w3, d0, h0, h1, h2] at hw3
        · refine ⟨word5 0 1 1 0 0, by simp [binary251Code_def], ?_⟩
          rcases h34 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [dist_five_eq, h0, h1, h2, h3, h4]
        · simp [w3, d0, h0, h1, h2] at hw3
        · refine ⟨word5 1 0 1 0 0, by simp [binary251Code_def], ?_⟩
          rcases h34 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [dist_five_eq, h0, h1, h2, h3, h4]
        · refine ⟨word5 1 1 0 0 0, by simp [binary251Code_def], ?_⟩
          rcases h34 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [dist_five_eq, h0, h1, h2, h3, h4]
        · refine ⟨word5 1 1 1 1 1, by simp [binary251Code_def], ?_⟩
          rcases h34 with ⟨h3, h4⟩ | ⟨h3, h4⟩ <;> simp [dist_five_eq, h0, h1, h2, h3, h4]

/-- Upper bound `K_2(5, 1) ≤ 7` (Section 9.5 & Table 5). -/
theorem binary251Upper_valid : QaryKUpper 2 5 1 7 :=
  (qaryKUpper_def 2 5 1 7).mpr ⟨binary251Code, card_binary251Code_le, binary251Code_covers⟩

private noncomputable def parityWords5 (p : ℕ) : Finset (QaryWord 2 5) :=
  Finset.univ.filter fun x ↦ binWeight x % 2 = p

private lemma card_parityWords5_zero_eq_one : (parityWords5 0).card = (parityWords5 1).card := by
  refine Finset.card_bij (fun x _ ↦ flipCoord x 0) ?_ ?_ ?_
  · intro x hx
    simp only [parityWords5, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    have hne := binWeight_flipCoord_parity x 0; omega
  · intro x₁ _ x₂ _ heq
    have h := congrArg (fun w ↦ flipCoord w 0) heq
    rwa [flipCoord_involutive, flipCoord_involutive] at h
  · intro y hy
    refine ⟨flipCoord y 0, ?_, flipCoord_involutive y 0⟩
    simp only [parityWords5, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    have hne := binWeight_flipCoord_parity y 0; omega

private lemma card_parityWords5 {p : ℕ} (hp : p < 2) : (parityWords5 p).card = 16 := by
  have hdisj : Disjoint (parityWords5 0) (parityWords5 1) :=
    Finset.disjoint_filter.mpr fun _ _ h0 h1 ↦ by omega
  have hunion : parityWords5 0 ∪ parityWords5 1 = Finset.univ := by
    ext x; simp only [Finset.mem_union, parityWords5, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; omega
  have hsum : (parityWords5 0).card + (parityWords5 1).card = 32 := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion]; simp
  have heq := card_parityWords5_zero_eq_one
  interval_cases p <;> omega

private lemma ballFinset_inter_parityWords5_eq {c : QaryWord 2 5} {p : ℕ}
    (hc : binWeight c % 2 = p) : ballFinset c 1 ∩ parityWords5 p = {c} := by
  rw [ballFinset_one_eq]; ext x
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    parityWords5, Finset.mem_filter, Finset.mem_singleton]
  constructor
  · rintro ⟨rfl | ⟨j, rfl⟩, hx⟩
    · rfl
    · exfalso; have hpar := binWeight_flipCoord_parity c j; omega
  · rintro rfl; exact ⟨Or.inl rfl, hc⟩

private lemma ballFinset_inter_parityWords5_ne {c : QaryWord 2 5} {p q : ℕ}
    (hpq : p ≠ q) (hq : q < 2) (hc : binWeight c % 2 = p) :
    ballFinset c 1 ∩ parityWords5 q = Finset.univ.image (flipCoord c) := by
  rw [ballFinset_one_eq]; ext x
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and,
    parityWords5, Finset.mem_filter]
  constructor
  · rintro ⟨rfl | ⟨j, rfl⟩, hx⟩
    · omega
    · exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩
    exact ⟨Or.inr ⟨j, rfl⟩, by have hpar := binWeight_flipCoord_parity c j; omega⟩

private lemma card_parityWords5_le_of_covers {C : Finset (QaryWord 2 5)}
    (hC : CoversFinset C 1) {p q : ℕ} (hpq : p ≠ q) (hp : p < 2) (hq : q < 2) :
    16 ≤ (C.filter fun c ↦ binWeight c % 2 = p).card +
      5 * (C.filter fun c ↦ binWeight c % 2 = q).card := by
  let Ep := C.filter fun c ↦ binWeight c % 2 = p
  let Eq := C.filter fun c ↦ binWeight c % 2 = q
  have hdisj : Disjoint Ep Eq :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hpq (h1.symm.trans h2)
  have hunion : C = Ep ∪ Eq := by
    ext c; simp only [Ep, Eq, Finset.mem_union, Finset.mem_filter]
    have hmod : binWeight c % 2 = p ∨ binWeight c % 2 = q := by omega
    exact ⟨fun hc ↦ hmod.elim (fun hp' ↦ Or.inl ⟨hc, hp'⟩) (fun hq' ↦ Or.inr ⟨hc, hq'⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hcov : parityWords5 p ⊆ C.biUnion fun c ↦ ballFinset c 1 ∩ parityWords5 p := by
    intro x hx
    obtain ⟨c, hc, hdist⟩ := (coversFinset_def C 1).mp hC x
    exact Finset.mem_biUnion.mpr ⟨c, hc, Finset.mem_inter.mpr ⟨mem_ballFinset_iff.mpr hdist, hx⟩⟩
  calc
    16 = (parityWords5 p).card := (card_parityWords5 hp).symm
    _ ≤ (C.biUnion fun c ↦ ballFinset c 1 ∩ parityWords5 p).card := Finset.card_le_card hcov
    _ ≤ ∑ c ∈ C, (ballFinset c 1 ∩ parityWords5 p).card := Finset.card_biUnion_le
    _ = (∑ c ∈ Ep, (ballFinset c 1 ∩ parityWords5 p).card) +
        ∑ c ∈ Eq, (ballFinset c 1 ∩ parityWords5 p).card := by rw [hunion, Finset.sum_union hdisj]
    _ = (∑ _c ∈ Ep, 1) + ∑ _c ∈ Eq, 5 := by
        congr 1
        · refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [ballFinset_inter_parityWords5_eq (Finset.mem_filter.mp hc).2, Finset.card_singleton]
        · refine Finset.sum_congr rfl fun c hc ↦ ?_
          rw [ballFinset_inter_parityWords5_ne hpq.symm hp (Finset.mem_filter.mp hc).2,
            Finset.card_image_of_injective _ (flipCoord_injective c)]
          simp
    _ = Ep.card + 5 * Eq.card := by simp [Finset.sum_const, mul_comm]

private lemma binary251_even_odd_card_eq_three {C : Finset (QaryWord 2 5)}
    (hC : CoversFinset C 1) (hcard : C.card ≤ 6) :
    (C.filter fun c ↦ binWeight c % 2 = 0).card = 3 ∧
      (C.filter fun c ↦ binWeight c % 2 ≠ 0).card = 3 := by
  have hEO := Finset.card_filter_add_card_filter_not (s := C) (fun c ↦ binWeight c % 2 = 0)
  have h16e := card_parityWords5_le_of_covers hC (p := 0) (q := 1)
    (by decide) (by decide) (by decide)
  have h16o := card_parityWords5_le_of_covers hC (p := 1) (q := 0)
    (by decide) (by decide) (by decide)
  have hnot : C.filter (fun c ↦ ¬ binWeight c % 2 = 0) =
      C.filter (fun c ↦ binWeight c % 2 ≠ 0) :=
    Finset.filter_congr fun _ _ ↦ ⟨id, id⟩
  have heq : C.filter (fun c ↦ binWeight c % 2 = 1) =
      C.filter (fun c ↦ binWeight c % 2 ≠ 0) :=
    Finset.filter_congr fun _ _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  rw [hnot] at hEO
  rw [heq] at h16e h16o
  omega

private noncomputable def oddHiWords5 : Finset (QaryWord 2 5) :=
  (parityWords5 1).filter fun x ↦ 3 ≤ binWeight x

private lemma card_oddHiWords5 : oddHiWords5.card = 11 := by
  have hpart : oddHiWords5.card + ((parityWords5 1).filter fun x ↦ ¬ 3 ≤ binWeight x).card =
      (parityWords5 1).card := Finset.card_filter_add_card_filter_not _
  have hsh : ((parityWords5 1).filter fun x ↦ ¬ 3 ≤ binWeight x) =
      shellFinset (constQaryWord 2 5 0) 1 := by
    ext x
    simp only [parityWords5, Finset.mem_filter, Finset.mem_univ, true_and, mem_shellFinset_iff,
      dist_const_zero_eq_binWeight]
    omega
  have hsh_card : (shellFinset (constQaryWord 2 5 0) 1).card = 5 := by
    rw [card_shellFinset]; norm_num
  rw [hsh, hsh_card, card_parityWords5 (by decide)] at hpart
  omega

private lemma oddHi_subset_union_O' {C' O' : Finset (QaryWord 2 5)}
    (hC' : CoversFinset C' 1) (hO_def : O' = C'.filter fun c ↦ binWeight c % 2 ≠ 0)
    {e₂ e₃ : QaryWord 2 5} (hC'_eq : C' = insert (constQaryWord 2 5 0) ({e₂, e₃} ∪ O')) :
    oddHiWords5 ⊆ (ballFinset e₂ 1 ∩ oddHiWords5) ∪ (ballFinset e₃ 1 ∩ oddHiWords5) ∪ O' := by
  intro x hx
  have hx_ge3 : 3 ≤ binWeight x := (Finset.mem_filter.mp hx).2
  have hx_odd : x ∈ parityWords5 1 := (Finset.mem_filter.mp hx).1
  obtain ⟨c, hcC', hdist⟩ := (coversFinset_def C' 1).mp hC' x
  rw [hC'_eq] at hcC'
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hcC'
  rcases hcC' with rfl | (rfl | rfl) | hcO'
  · rw [dist_const_zero_eq_binWeight] at hdist; omega
  · exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_inter.mpr ⟨mem_ballFinset_iff.mpr hdist, hx⟩))
  · exact Finset.mem_union_left _ (Finset.mem_union_right _
      (Finset.mem_inter.mpr ⟨mem_ballFinset_iff.mpr hdist, hx⟩))
  · have hcO_mem : c ∈ C'.filter fun c ↦ binWeight c % 2 ≠ 0 := by rwa [← hO_def]
    have hc_odd : binWeight c % 2 = 1 := by have := (Finset.mem_filter.mp hcO_mem).2; omega
    have hmem : x ∈ ballFinset c 1 ∩ parityWords5 1 :=
      Finset.mem_inter.mpr ⟨mem_ballFinset_iff.mpr hdist, hx_odd⟩
    rw [ballFinset_inter_parityWords5_eq hc_odd, Finset.mem_singleton] at hmem
    exact Finset.mem_union_right _ (hmem ▸ hcO')

private lemma card_ball_inter_oddHi_of_weight2 {e : QaryWord 2 5} (hw : binWeight e = 2) :
    (ballFinset e 1 ∩ oddHiWords5).card ≤ 3 := by
  have hev : binWeight e % 2 = 0 := by omega
  have hsub : ballFinset e 1 ∩ oddHiWords5 ⊆
      (Finset.univ.filter fun j : Fin 5 ↦ e j = 0).image (flipCoord e) := by
    intro x hx
    rcases Finset.mem_inter.mp hx with ⟨hball, hhi⟩
    have hodd : x ∈ parityWords5 1 := (Finset.mem_filter.mp hhi).1
    have hge3 : 3 ≤ binWeight x := (Finset.mem_filter.mp hhi).2
    have himg : x ∈ ballFinset e 1 ∩ parityWords5 1 := Finset.mem_inter.mpr ⟨hball, hodd⟩
    rw [ballFinset_inter_parityWords5_ne (by decide) (by decide) hev, Finset.mem_image] at himg
    rcases himg with ⟨j, -, rfl⟩
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, ?_⟩, rfl⟩
    rcases fin2_eq_zero_or_one (e j) with hj | hj
    · exact hj
    · exfalso; have h1 := binWeight_flipCoord_of_one hj; omega
  calc
    (ballFinset e 1 ∩ oddHiWords5).card
        ≤ ((Finset.univ.filter fun j : Fin 5 ↦ e j = 0).image (flipCoord e)).card :=
        Finset.card_le_card hsub
    _ ≤ (Finset.univ.filter fun j : Fin 5 ↦ e j = 0).card := Finset.card_image_le
    _ = 3 := by have h := binWeight_add_zeros e; omega

private def weight4Word5 (a : Fin 5) : QaryWord 2 5 :=
  fun i ↦ if i = a then 0 else 1

private lemma exists_unique_zero_of_weight4 {e : QaryWord 2 5} (hw : binWeight e = 4) :
    ∃ a : Fin 5, e = weight4Word5 a := by
  have hz : (Finset.univ.filter fun i : Fin 5 ↦ e i = 0).card = 1 := by
    have h := binWeight_add_zeros e; omega
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hz
  refine ⟨a, ?_⟩; funext i
  by_cases hi : i = a
  · subst hi
    have hmem : i ∈ Finset.univ.filter fun k : Fin 5 ↦ e k = 0 := ha ▸ Finset.mem_singleton_self i
    simp [weight4Word5, (Finset.mem_filter.mp hmem).2]
  · have hnot : i ∉ Finset.univ.filter fun k : Fin 5 ↦ e k = 0 :=
      ha ▸ Finset.notMem_singleton.mpr hi
    have hne0 : e i ≠ 0 := fun h0 ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ i, h0⟩)
    simp [weight4Word5, hi, (fin2_ne_zero_iff (e i)).mp hne0]

private lemma binary251_far_mem_O' {C' O' : Finset (QaryWord 2 5)}
    (hC' : CoversFinset C' 1) (hO_def : O' = C'.filter fun c ↦ binWeight c % 2 ≠ 0)
    {e₂ e₃ x : QaryWord 2 5} (hC'_eq : C' = insert (constQaryWord 2 5 0) ({e₂, e₃} ∪ O'))
    (hx_wt : binWeight x = 3) (hd₂ : 2 ≤ dist x e₂) (hd₃ : 2 ≤ dist x e₃) : x ∈ O' := by
  obtain ⟨c, hcC', hdist⟩ := (coversFinset_def C' 1).mp hC' x
  rw [hC'_eq] at hcC'
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hcC'
  rcases hcC' with rfl | (rfl | rfl) | hcO'
  · rw [dist_const_zero_eq_binWeight] at hdist; omega
  · omega
  · omega
  · have hcO_mem : c ∈ C'.filter fun c ↦ binWeight c % 2 ≠ 0 := by rwa [← hO_def]
    have hodd_c : binWeight c % 2 = 1 := by have := (Finset.mem_filter.mp hcO_mem).2; omega
    have hmem_odd : x ∈ parityWords5 1 := by simp [parityWords5, hx_wt]
    have hinter : x ∈ ballFinset c 1 ∩ parityWords5 1 :=
      Finset.mem_inter.mpr ⟨mem_ballFinset_iff.mpr hdist, hmem_odd⟩
    rw [ballFinset_inter_parityWords5_eq hodd_c, Finset.mem_singleton] at hinter
    rwa [hinter]

private lemma binary251_weight4_weight4_contradiction {C' O' : Finset (QaryWord 2 5)}
    (hC' : CoversFinset C' 1) (hO_def : O' = C'.filter fun c ↦ binWeight c % 2 ≠ 0)
    (hO_card : O'.card = 3) {e₂ e₃ : QaryWord 2 5} (he₂₃ : e₂ ≠ e₃)
    (hC'_eq : C' = insert (constQaryWord 2 5 0) ({e₂, e₃} ∪ O'))
    (hw₂ : binWeight e₂ = 4) (hw₃ : binWeight e₃ = 4) : False := by
  obtain ⟨a, rfl⟩ := exists_unique_zero_of_weight4 hw₂
  obtain ⟨b, rfl⟩ := exists_unique_zero_of_weight4 hw₃
  have hab : a ≠ b := fun h ↦ he₂₃ (congrArg weight4Word5 h)
  let R : Finset (Fin 5) := Finset.univ \ {a, b}
  have hR_card : R.card = 3 := card_univ_sdiff_pair hab
  let t (k : Fin 5) : QaryWord 2 5 := indWord {a, b, k}
  have ht_inj : ∀ k₁ ∈ R, ∀ k₂ ∈ R, t k₁ = t k₂ → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hk₁_mem : k₁ ∈ ({a, b, k₂} : Finset (Fin 5)) :=
      (indWord_injective heq) ▸
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self k₁))
    rcases mem_univ_sdiff_pair hk₁ with ⟨hka, hkb⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk₁_mem
    rcases hk₁_mem with rfl | rfl | rfl <;> tauto
  have ht_mem : ∀ k ∈ R, t k ∈ O' := by
    intro k hk
    rcases mem_univ_sdiff_pair hk with ⟨hka, hkb⟩
    have hR_other : (R.erase k).card = 2 := by rw [Finset.card_erase_of_mem hk, hR_card]
    have hwt_t : binWeight (t k) = 3 := by
      rw [binWeight_indWord, Finset.card_insert_of_notMem, Finset.card_pair hkb.symm]
      simp [hab, hka.symm]
    have hd_w4 : ∀ z : Fin 5, z ∉ R → t k z = 1 → 2 ≤ dist (t k) (weight4Word5 z) := by
      intro z hzR htz
      have hz_not : z ∉ R.erase k := fun h ↦ hzR (Finset.mem_erase.mp h).2
      have hc : 3 ≤ (insert z (R.erase k)).card := by
        rw [Finset.card_insert_of_notMem hz_not, hR_other]
      have h3 := le_dist_of_subset (t k) (weight4Word5 z) hc fun j hj ↦ by
        rcases Finset.mem_insert.mp hj with rfl | hj'
        · simp [weight4Word5, htz]
        · rcases Finset.mem_erase.mp hj' with ⟨hjk, hjR⟩
          rcases mem_univ_sdiff_pair hjR with ⟨hja, hjb⟩
          have hjz : j ≠ z := fun h ↦ hzR (h ▸ hjR)
          simp [t, indWord_apply, weight4Word5, hja, hjb, hjk, hjz]
      omega
    have haR : a ∉ R := fun h ↦ (mem_univ_sdiff_pair h).1 rfl
    have hbR : b ∉ R := fun h ↦ (mem_univ_sdiff_pair h).2 rfl
    exact binary251_far_mem_O' hC' hO_def hC'_eq hwt_t
      (hd_w4 a haR (by simp [t, indWord_apply]))
      (hd_w4 b hbR (by simp [t, indWord_apply]))
  let T : Finset (QaryWord 2 5) := R.image t
  have hT_sub : T ⊆ O' := fun y hy ↦ by
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy; exact ht_mem k hk
  have hT_card : T.card = 3 := by rw [Finset.card_image_of_injOn ht_inj, hR_card]
  have hO_eq : O' = T := (Finset.eq_of_subset_of_card_le hT_sub (by omega)).symm
  obtain ⟨k₀, hk₀⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
  rcases mem_univ_sdiff_pair hk₀ with ⟨hk₀a, hk₀b⟩
  let x : QaryWord 2 5 := indWord (R.erase k₀)
  have hx_diff_card : (R.erase k₀).card = 2 := by rw [Finset.card_erase_of_mem hk₀, hR_card]
  have ha_not : a ∉ R.erase k₀ := fun h ↦ (mem_univ_sdiff_pair (Finset.mem_erase.mp h).2).1 rfl
  have hb_not : b ∉ R.erase k₀ := fun h ↦ (mem_univ_sdiff_pair (Finset.mem_erase.mp h).2).2 rfl
  obtain ⟨c, hcC', hdist⟩ := (coversFinset_def C' 1).mp hC' x
  rw [hC'_eq] at hcC'
  simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hcC'
  rcases hcC' with rfl | (rfl | rfl) | hcO'
  · rw [dist_const_zero_eq_binWeight, binWeight_indWord, hx_diff_card] at hdist; omega
  · have h2 := le_dist_of_subset x (weight4Word5 a) (Finset.card_pair hk₀b.symm).ge fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simp [x, indWord_apply, weight4Word5, hab.symm, hb_not]
      · simp [x, indWord_apply, weight4Word5, hk₀a]
    omega
  · have h2 := le_dist_of_subset x (weight4Word5 b) (Finset.card_pair hk₀a.symm).ge fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simp [x, indWord_apply, weight4Word5, hab, ha_not]
      · simp [x, indWord_apply, weight4Word5, hk₀b]
    omega
  · rw [hO_eq] at hcO'
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hcO'
    have h2 := le_dist_of_subset x (t k) (Finset.card_pair hab).ge fun j hj ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with rfl | rfl
      · simp [x, t, indWord_apply, ha_not]
      · simp [x, t, indWord_apply, hb_not]
    omega

private lemma binary251_weight4_weight2_contradiction {C' O' : Finset (QaryWord 2 5)}
    (hC' : CoversFinset C' 1) (hO_def : O' = C'.filter fun c ↦ binWeight c % 2 ≠ 0)
    (hO_card : O'.card = 3)
    {e₄ e₂ : QaryWord 2 5} (hC'_eq : C' = insert (constQaryWord 2 5 0) ({e₄, e₂} ∪ O'))
    (hw₄ : binWeight e₄ = 4) (hw₂ : binWeight e₂ = 2) : False := by
  obtain ⟨a, rfl⟩ := exists_unique_zero_of_weight4 hw₄
  by_cases ha_e₂ : e₂ a = 0
  · let S₂ : Finset (Fin 5) := Finset.univ.filter fun j : Fin 5 ↦ e₂ j = 1
    have ha_not : a ∉ S₂ := by simp [S₂, ha_e₂]
    let R : Finset (Fin 5) := Finset.univ \ insert a S₂
    have hR_card : R.card = 2 := by
      have hins : (insert a S₂).card = 3 := by
        rw [Finset.card_insert_of_notMem ha_not]; exact congrArg (· + 1) hw₂
      have hdiff := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (insert a S₂))
      have huniv : (Finset.univ : Finset (Fin 5)).card = 5 := by simp
      dsimp only [R]; omega
    have hinter_sub : R.image (flipCoord e₂) ⊆
        (ballFinset (weight4Word5 a) 1 ∩ oddHiWords5) ∩ (ballFinset e₂ 1 ∩ oddHiWords5) := by
      intro y hy
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy
      have hnot : k ∉ insert a S₂ := (Finset.mem_sdiff.mp hk).2
      have hk_ne_a : k ≠ a := fun h ↦ hnot (h ▸ Finset.mem_insert_self _ _)
      have hk_e₂ : e₂ k = 0 := (fin2_ne_one_iff (e₂ k)).mp
        fun h1 ↦ hnot (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ k, h1⟩))
      have hy_hi : flipCoord e₂ k ∈ oddHiWords5 := by
        have hwt : binWeight (flipCoord e₂ k) = 3 := by
          rw [binWeight_flipCoord_of_zero hk_e₂, hw₂]
        simp [oddHiWords5, parityWords5, hwt]
      have hy_ball4 : flipCoord e₂ k ∈ ballFinset (weight4Word5 a) 1 := by
        rw [mem_ballFinset_iff, dist_eq_card_filter]
        have hsub : (Finset.univ.filter fun j : Fin 5 ↦
            flipCoord e₂ k j ≠ weight4Word5 a j) ⊆ R.erase k := by
          intro j hj
          have hne := (Finset.mem_filter.mp hj).2
          have hjk : j ≠ k := by
            intro rfl; rw [flipCoord_apply_self, hk_e₂] at hne
            simp [weight4Word5, hk_ne_a] at hne
          have hja : j ≠ a := by
            intro rfl; rw [flipCoord_apply_ne e₂ hk_ne_a.symm, ha_e₂] at hne
            simp [weight4Word5] at hne
          have hjS₂ : j ∉ S₂ := by
            intro hjS₂; have he₂j : e₂ j = 1 := (Finset.mem_filter.mp hjS₂).2
            rw [flipCoord_apply_ne e₂ hjk, he₂j] at hne; simp [weight4Word5, hja] at hne
          exact Finset.mem_erase.mpr ⟨hjk, Finset.mem_sdiff.mpr
            ⟨Finset.mem_univ j, by simp [hja, hjS₂]⟩⟩
        have hle := Finset.card_le_card hsub
        rwa [Finset.card_erase_of_mem hk, hR_card] at hle
      exact Finset.mem_inter.mpr ⟨Finset.mem_inter.mpr ⟨hy_ball4, hy_hi⟩,
        Finset.mem_inter.mpr ⟨mem_ballFinset_iff.mpr (by rw [dist_flipCoord]), hy_hi⟩⟩
    have hinter_card : 2 ≤ ((ballFinset (weight4Word5 a) 1 ∩ oddHiWords5) ∩
        (ballFinset e₂ 1 ∩ oddHiWords5)).card :=
      card_ge_of_subset
        (by rw [Finset.card_image_of_injective _ (flipCoord_injective e₂), hR_card]) hinter_sub
    have hball4_le : (ballFinset (weight4Word5 a) 1 ∩ oddHiWords5).card ≤ 5 := by
      have hev4 : binWeight (weight4Word5 a) % 2 = 0 := by omega
      have hsub4 : ballFinset (weight4Word5 a) 1 ∩ oddHiWords5 ⊆
          ballFinset (weight4Word5 a) 1 ∩ parityWords5 1 := fun _ hx ↦
        Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).1,
          (Finset.mem_filter.mp (Finset.mem_inter.mp hx).2).1⟩
      have h5 : (ballFinset (weight4Word5 a) 1 ∩ parityWords5 1).card = 5 := by
        rw [ballFinset_inter_parityWords5_ne (by decide) (by decide) hev4,
          Finset.card_image_of_injective _ (flipCoord_injective _)]
        simp
      exact (Finset.card_le_card hsub4).trans h5.le
    have hball2_le := card_ball_inter_oddHi_of_weight2 hw₂
    have hiu := Finset.card_inter_add_card_union
      (ballFinset (weight4Word5 a) 1 ∩ oddHiWords5) (ballFinset e₂ 1 ∩ oddHiWords5)
    have h11 : 11 ≤ ((ballFinset (weight4Word5 a) 1 ∩ oddHiWords5) ∪
        (ballFinset e₂ 1 ∩ oddHiWords5)).card + O'.card := by
      calc 11 = oddHiWords5.card := card_oddHiWords5.symm
        _ ≤ _ := Finset.card_le_card (oddHi_subset_union_O' hC' hO_def hC'_eq)
        _ ≤ _ := Finset.card_union_le _ _
    omega
  · have ha_one : e₂ a = 1 := (fin2_ne_zero_iff (e₂ a)).mp ha_e₂
    let S₂' : Finset (Fin 5) := (Finset.univ.filter fun j : Fin 5 ↦ e₂ j = 1).erase a
    have ha_in_S : a ∈ Finset.univ.filter fun j : Fin 5 ↦ e₂ j = 1 := by simp [ha_one]
    obtain ⟨c, hcS₂'⟩ := Finset.card_eq_one.mp
      (by rw [Finset.card_erase_of_mem ha_in_S]; exact congrArg (· - 1) hw₂ : S₂'.card = 1)
    have hca : c ≠ a := (Finset.mem_erase.mp (hcS₂' ▸ Finset.mem_singleton_self c)).1
    have he₂_eq : e₂ = indWord {a, c} := by
      funext j
      by_cases hja : j = a
      · subst hja; simp [indWord_apply, ha_one]
      · by_cases hjc : j = c
        · subst hjc
          simp [indWord_apply, (Finset.mem_filter.mp
            (Finset.mem_erase.mp (hcS₂' ▸ Finset.mem_singleton_self j)).2).2]
        · have hjnot : j ∉ S₂' := hcS₂' ▸ Finset.notMem_singleton.mpr hjc
          have hne1 : e₂ j ≠ 1 := fun h1 ↦
            hjnot (Finset.mem_erase.mpr ⟨hja, Finset.mem_filter.mpr ⟨Finset.mem_univ j, h1⟩⟩)
          simp [indWord_apply, hja, hjc, (fin2_ne_one_iff (e₂ j)).mp hne1]
    let R : Finset (Fin 5) := Finset.univ \ {a, c}
    have hR_card : R.card = 3 := card_univ_sdiff_pair hca.symm
    let u' (k : Fin 5) : QaryWord 2 5 := indWord (insert a (R.erase k))
    have hu'_inj : ∀ k₁ ∈ R, ∀ k₂ ∈ R, u' k₁ = u' k₂ → k₁ = k₂ := by
      intro k₁ hk₁ k₂ hk₂ heq
      have ha_not₁ : a ∉ R.erase k₁ :=
        fun h ↦ (mem_univ_sdiff_pair (Finset.mem_erase.mp h).2).1 rfl
      have ha_not₂ : a ∉ R.erase k₂ :=
        fun h ↦ (mem_univ_sdiff_pair (Finset.mem_erase.mp h).2).1 rfl
      have herase : R.erase k₁ = R.erase k₂ := by
        simpa [Finset.erase_insert ha_not₁, Finset.erase_insert ha_not₂] using
          congrArg (fun S : Finset (Fin 5) ↦ S.erase a) (indWord_injective heq)
      by_contra hne
      exact (herase ▸ Finset.notMem_erase k₁ R) (Finset.mem_erase.mpr ⟨hne, hk₁⟩)
    have hu'_mem : ∀ k ∈ R, u' k ∈ O' := by
      intro k hk
      rcases mem_univ_sdiff_pair hk with ⟨hka, hkc⟩
      have hR_other : (R.erase k).card = 2 := by rw [Finset.card_erase_of_mem hk, hR_card]
      have ha_not : a ∉ R.erase k := fun h ↦ (mem_univ_sdiff_pair (Finset.mem_erase.mp h).2).1 rfl
      have hc_not : c ∉ R.erase k := fun h ↦ (mem_univ_sdiff_pair (Finset.mem_erase.mp h).2).2 rfl
      have hwt_u : binWeight (u' k) = 3 := by
        rw [binWeight_indWord, Finset.card_insert_of_notMem ha_not, hR_other]
      have hd_a : 2 ≤ dist (u' k) (weight4Word5 a) := by
        have hc3 : 3 ≤ ({a, c, k} : Finset (Fin 5)).card := by
          rw [Finset.card_insert_of_notMem, Finset.card_pair hkc.symm]; simp [hca.symm, hka.symm]
        have h3 := le_dist_of_subset (u' k) (weight4Word5 a) hc3 fun j hj ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl
          · simp [u', indWord_apply, weight4Word5]
          · simp [u', indWord_apply, weight4Word5, hc_not, hca]
          · simp [u', indWord_apply, weight4Word5, hka]
        omega
      have hd_e₂ : 2 ≤ dist (u' k) e₂ := by
        have hc3 : 3 ≤ (insert c (R.erase k)).card := by
          rw [Finset.card_insert_of_notMem hc_not, hR_other]
        have h3 := le_dist_of_subset (u' k) e₂ hc3 fun j hj ↦ by
          rcases Finset.mem_insert.mp hj with rfl | hj'
          · simp [u', he₂_eq, indWord_apply, hc_not, hca]
          · rcases mem_univ_sdiff_pair (Finset.mem_erase.mp hj').2 with ⟨hja, hjc⟩
            simp [u', he₂_eq, indWord_apply, hj', hja, hjc]
        omega
      exact binary251_far_mem_O' hC' hO_def hC'_eq hwt_u hd_a hd_e₂
    let T' : Finset (QaryWord 2 5) := R.image u'
    have hT'_sub : T' ⊆ O' := fun y hy ↦ by
      obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hy; exact hu'_mem k hk
    have hT'_card : T'.card = 3 := by rw [Finset.card_image_of_injOn hu'_inj, hR_card]
    have hO_eq : O' = T' := (Finset.eq_of_subset_of_card_le hT'_sub (by omega)).symm
    obtain ⟨d, hd⟩ := Finset.card_pos.mp (by omega : 0 < R.card)
    rcases mem_univ_sdiff_pair hd with ⟨hda, hdc⟩
    let x : QaryWord 2 5 := indWord {c, d}
    obtain ⟨w, hwC', hdist⟩ := (coversFinset_def C' 1).mp hC' x
    rw [hC'_eq] at hwC'
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton] at hwC'
    rcases hwC' with hw0 | (hw4 | hwe2) | hwO'
    · rw [hw0, dist_const_zero_eq_binWeight, binWeight_indWord,
        Finset.card_pair hdc.symm] at hdist
      omega
    · rw [hw4] at hdist
      have hc2 : 2 ≤ (R.erase d).card := by rw [Finset.card_erase_of_mem hd, hR_card]
      have h2 := le_dist_of_subset x (weight4Word5 a) hc2 fun j hj ↦ by
        rcases Finset.mem_erase.mp hj with ⟨hjd, hjR⟩
        rcases mem_univ_sdiff_pair hjR with ⟨hja, hjc⟩
        simp [x, indWord_apply, weight4Word5, hja, hjc, hjd]
      omega
    · rw [hwe2] at hdist
      have h2 := le_dist_of_subset x e₂ (Finset.card_pair hda.symm).ge fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · simp [x, he₂_eq, indWord_apply, hca.symm, hda.symm]
        · simp [x, he₂_eq, indWord_apply, hda, hdc]
      omega
    · rw [hO_eq] at hwO'
      obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hwO'
      have hc_not : c ∉ R.erase k := fun h ↦ (mem_univ_sdiff_pair (Finset.mem_erase.mp h).2).2 rfl
      have h2 := le_dist_of_subset x (u' k) (Finset.card_pair hca.symm).ge fun j hj ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · simp [x, u', indWord_apply, hca.symm, hda.symm]
        · simp [x, u', indWord_apply, hca, hc_not]
      omega

/-- Binary parity-hole lower bound `K_2(5, 1) ≥ 7` (Section 9.5 & Table 5). -/
theorem smallLowerBinary251Lower_valid : QaryKLower 2 5 1 7 := by
  rw [qaryKLower_def]
  intro C hC
  by_contra! hlt
  have hEO := binary251_even_odd_card_eq_three hC (Nat.lt_succ_iff.mp hlt)
  obtain ⟨e₁, he₁⟩ := Finset.card_pos.mp
    (by omega : 0 < (C.filter fun c ↦ binWeight c % 2 = 0).card)
  let C' : Finset (QaryWord 2 5) := C.image (xorWord e₁)
  have hC'_cov : CoversFinset C' 1 := coversFinset_image_xorWord e₁ hC
  have hC'_card : C'.card ≤ 6 := (Finset.card_image_le).trans (Nat.lt_succ_iff.mp hlt)
  have h0_mem : constQaryWord 2 5 0 ∈ C' := by
    rw [← xorWord_self e₁]; exact Finset.mem_image_of_mem _ (Finset.mem_filter.mp he₁).1
  have hEO' := binary251_even_odd_card_eq_three hC'_cov hC'_card
  let E' : Finset (QaryWord 2 5) := C'.filter fun c ↦ binWeight c % 2 = 0
  let O' : Finset (QaryWord 2 5) := C'.filter fun c ↦ binWeight c % 2 ≠ 0
  have h0_E' : constQaryWord 2 5 0 ∈ E' :=
    Finset.mem_filter.mpr ⟨h0_mem, by simp [binWeight_const_zero]⟩
  have hE'_erase : (E'.erase (constQaryWord 2 5 0)).card = 2 := by
    rw [Finset.card_erase_of_mem h0_E', hEO'.1]
  obtain ⟨e₂, e₃, he₂₃, hE'_erase_eq⟩ := Finset.card_eq_two.mp hE'_erase
  have he₂_E' : e₂ ∈ E' ∧ e₂ ≠ constQaryWord 2 5 0 := by
    have hm := hE'_erase_eq ▸ Finset.mem_insert_self e₂ {e₃}
    exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
  have he₃_E' : e₃ ∈ E' ∧ e₃ ≠ constQaryWord 2 5 0 := by
    have hm := hE'_erase_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self e₃)
    exact ⟨(Finset.mem_erase.mp hm).2, (Finset.mem_erase.mp hm).1⟩
  have hC'_eq : C' = insert (constQaryWord 2 5 0) ({e₂, e₃} ∪ O') := by
    have hE'_eq : E' = {constQaryWord 2 5 0, e₂, e₃} := by
      rw [← Finset.insert_erase h0_E', hE'_erase_eq]
    ext x
    have hx_part : x ∈ C' ↔ x ∈ E' ∨ x ∈ O' := by simp only [Finset.mem_filter, E', O']; tauto
    rw [hx_part, hE'_eq]
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_singleton]; tauto
  have hwt24 : ∀ e ∈ E', e ≠ constQaryWord 2 5 0 → binWeight e = 2 ∨ binWeight e = 4 := by
    intro e he hne0
    have hev : binWeight e % 2 = 0 := (Finset.mem_filter.mp he).2
    have hle5 : binWeight e ≤ 5 := binWeight_le_length e
    have hne0' : binWeight e ≠ 0 := fun h0 ↦ hne0 ((binWeight_eq_zero_iff e).mp h0)
    omega
  rcases hwt24 e₂ he₂_E'.1 he₂_E'.2 with hw₂ | hw₂ <;>
    rcases hwt24 e₃ he₃_E'.1 he₃_E'.2 with hw₃ | hw₃
  · have hle11 : 11 ≤ (ballFinset e₂ 1 ∩ oddHiWords5).card +
        (ballFinset e₃ 1 ∩ oddHiWords5).card + O'.card := by
      calc 11 = oddHiWords5.card := card_oddHiWords5.symm
        _ ≤ _ := Finset.card_le_card (oddHi_subset_union_O' hC'_cov rfl hC'_eq)
        _ ≤ _ := Finset.card_union_le _ _
        _ ≤ _ := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hb2 := card_ball_inter_oddHi_of_weight2 hw₂
    have hb3 := card_ball_inter_oddHi_of_weight2 hw₃
    dsimp only [O'] at hle11; omega
  · have hC'_eq' : C' = insert (constQaryWord 2 5 0) ({e₃, e₂} ∪ O') := by
      rw [hC'_eq, Finset.pair_comm]
    exact binary251_weight4_weight2_contradiction hC'_cov rfl hEO'.2 hC'_eq' hw₃ hw₂
  · exact binary251_weight4_weight2_contradiction hC'_cov rfl hEO'.2 hC'_eq hw₂ hw₃
  · exact binary251_weight4_weight4_contradiction hC'_cov rfl hEO'.2 he₂₃ hC'_eq hw₂ hw₃

/-- Exact covering number `K_2(5, 1) = 7` (Section 9.5 & Table 5). -/
theorem qaryKSpec_binary251 : QaryKSpec 2 5 1 7 :=
  QaryKSpec.ofUpperLower binary251Upper_valid smallLowerBinary251Lower_valid

end Binary251

section Binary262

/-- Construct a length-6 binary word `(a, b, c, d, e, f)`. -/
def word6 (a b c d e f : Fin 2) : QaryWord 2 6 :=
  fun i ↦ match i.1 with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

/-- Definitional expansion of `word6`. -/
theorem word6_def (a b c d e f : Fin 2) :
    word6 a b c d e f = fun i : Fin 6 ↦
      match i.1 with | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f := by rfl

/-- Coordinate `0` of `word6`. -/
@[simp, grind =] theorem word6_zero (a b c d e f : Fin 2) : word6 a b c d e f 0 = a := by rfl

/-- Coordinate `1` of `word6`. -/
@[simp, grind =] theorem word6_one (a b c d e f : Fin 2) : word6 a b c d e f 1 = b := by rfl

/-- Coordinate `2` of `word6`. -/
@[simp, grind =] theorem word6_two (a b c d e f : Fin 2) : word6 a b c d e f 2 = c := by rfl

/-- Coordinate `3` of `word6`. -/
@[simp, grind =] theorem word6_three (a b c d e f : Fin 2) : word6 a b c d e f 3 = d := by rfl

/-- Coordinate `4` of `word6`. -/
@[simp, grind =] theorem word6_four (a b c d e f : Fin 2) : word6 a b c d e f 4 = e := by rfl

/-- Coordinate `5` of `word6`. -/
@[simp, grind =] theorem word6_five (a b c d e f : Fin 2) : word6 a b c d e f 5 = f := by rfl

private lemma dist_six_eq (x y : QaryWord 2 6) :
    dist x y = (if x 0 ≠ y 0 then 1 else 0) + (if x 1 ≠ y 1 then 1 else 0) +
      (if x 2 ≠ y 2 then 1 else 0) + (if x 3 ≠ y 3 then 1 else 0) +
      (if x 4 ≠ y 4 then 1 else 0) + (if x 5 ≠ y 5 then 1 else 0) := by
  rw [dist_eq_card_filter, Finset.card_filter, Fin.sum_univ_six]

/-- Explicit 4-word binary radius-2 covering code of length 6 (`K_2(6, 2) ≤ 4`):
`{000000, 111111, 111000, 000111}`. -/
def binary262Code : Finset (QaryWord 2 6) :=
  {word6 0 0 0 0 0 0, word6 1 1 1 1 1 1, word6 1 1 1 0 0 0, word6 0 0 0 1 1 1}

/-- Definitional expansion of `binary262Code`. -/
theorem binary262Code_def :
    binary262Code =
      {word6 0 0 0 0 0 0, word6 1 1 1 1 1 1, word6 1 1 1 0 0 0, word6 0 0 0 1 1 1} := by
  rfl

/-- Cardinality bound `binary262Code.card ≤ 4`. -/
theorem card_binary262Code_le : binary262Code.card ≤ 4 := by
  rw [binary262Code_def]
  repeat refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

/-- Analytical proof via half-word weight splitting that `binary262Code` covers `{0, 1} ^ 6` at
radius `2`. -/
theorem binary262Code_covers : CoversFinset binary262Code 2 := by
  rw [coversFinset_def]
  intro x
  let d₀ (a : Fin 2) : ℕ := if a ≠ 0 then 1 else 0
  let d₁ (a : Fin 2) : ℕ := if a ≠ 1 then 1 else 0
  have hd_sum : ∀ a : Fin 2, d₀ a + d₁ a = 1 := by
    intro a; rcases fin2_eq_zero_or_one a with rfl | rfl <;> simp [d₀, d₁]
  let w₁ : ℕ := d₀ (x 0) + d₀ (x 1) + d₀ (x 2)
  let w₂ : ℕ := d₀ (x 3) + d₀ (x 4) + d₀ (x 5)
  have h1_sum : d₁ (x 0) + d₁ (x 1) + d₁ (x 2) = 3 - w₁ := by
    have s0 := hd_sum (x 0); have s1 := hd_sum (x 1); have s2 := hd_sum (x 2)
    dsimp only [w₁]; omega
  have h2_sum : d₁ (x 3) + d₁ (x 4) + d₁ (x 5) = 3 - w₂ := by
    have s3 := hd_sum (x 3); have s4 := hd_sum (x 4); have s5 := hd_sum (x 5)
    dsimp only [w₂]; omega
  by_cases hw₁ : w₁ ≤ 1 <;> by_cases hw₂ : w₂ ≤ 1 <;>
    [ refine ⟨word6 0 0 0 0 0 0, by simp [binary262Code_def], ?_⟩
    ; refine ⟨word6 0 0 0 1 1 1, by simp [binary262Code_def], ?_⟩
    ; refine ⟨word6 1 1 1 0 0 0, by simp [binary262Code_def], ?_⟩
    ; refine ⟨word6 1 1 1 1 1 1, by simp [binary262Code_def], ?_⟩ ] <;>
    ( rw [dist_six_eq]
      simp only [word6_zero, word6_one, word6_two, word6_three, word6_four, word6_five]
      dsimp only [w₁, w₂, d₀, d₁] at *; omega )

/-- Upper bound `K_2(6, 2) ≤ 4` (Section 9.5 & Table 5). -/
theorem binary262Upper_valid : QaryKUpper 2 6 2 4 :=
  (qaryKUpper_def 2 6 2 4).mpr ⟨binary262Code, card_binary262Code_le, binary262Code_covers⟩

private lemma ballFinset_six_card (u : QaryWord 2 6) : (ballFinset u 2).card = 22 := by
  have hc : Nat.choose 6 2 = 15 := by decide
  rw [qaryBallVolume_eq_card, qaryBallVolume_succ_radius, qaryBallVolume_one_radius, hc]
  norm_num

private lemma six_le_card_ball2_inter_low (u : QaryWord 2 6) (hw : binWeight u ≤ 4) :
    6 ≤ (ballFinset u 2 ∩ ballFinset (constQaryWord 2 6 0) 2).card := by
  let S₁ : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ u i = 1
  have hu_ind : u = indWord S₁ := eq_indWord_support u
  have hS₁_card : S₁.card = binWeight u := rfl
  have hw_cases : binWeight u = 0 ∨ binWeight u = 1 ∨ binWeight u = 2 ∨
      binWeight u = 3 ∨ binWeight u = 4 := by omega
  rcases hw_cases with hw0 | hw1 | hw2 | hw3 | hw4
  · rw [(binWeight_eq_zero_iff u).mp hw0, Finset.inter_self, ballFinset_six_card]; omega
  · have hsub : ballFinset (constQaryWord 2 6 0) 1 ⊆
        ballFinset u 2 ∩ ballFinset (constQaryWord 2 6 0) 2 := by
      intro x hx
      rw [mem_ballFinset_iff, dist_const_zero_eq_binWeight] at hx
      refine Finset.mem_inter.mpr ⟨mem_ballFinset_iff.mpr ?_, mem_ballFinset_iff.mpr ?_⟩
      · calc dist x u
          _ ≤ dist x (constQaryWord 2 6 0) + dist (constQaryWord 2 6 0) u := dist_triangle _ _ _
          _ = binWeight x + binWeight u := by
              rw [dist_comm (constQaryWord 2 6 0) u, dist_const_zero_eq_binWeight,
                dist_const_zero_eq_binWeight]
          _ ≤ 2 := by omega
      · rw [dist_const_zero_eq_binWeight]; omega
    have hcard7 : 6 ≤ (ballFinset (constQaryWord 2 6 0) 1).card := by
      rw [qaryBallVolume_eq_card, qaryBallVolume_one_radius]; decide
    exact card_ge_of_subset hcard7 hsub
  · let S₀ : Finset (Fin 6) := Finset.univ \ S₁
    have hS₀_card : S₀.card = 4 := by
      have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S₁)
      have huniv : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
      dsimp only [S₀]; omega
    obtain ⟨a, haS₁⟩ := Finset.card_pos.mp (by omega : 0 < S₁.card)
    let Q : Finset (Finset (Fin 6)) := S₀.image fun k ↦ {a, k}
    have hQ_inj : Set.InjOn (fun k : Fin 6 ↦ ({a, k} : Finset (Fin 6))) S₀ := by
      intro k₁ hk₁ k₂ hk₂ heq
      have hka₁ : k₁ ≠ a := fun h ↦ (Finset.mem_sdiff.mp hk₁).2 (h ▸ haS₁)
      have hk₁_mem : k₁ ∈ ({a, k₂} : Finset (Fin 6)) := by
        dsimp only at heq
        rw [← heq]
        exact Finset.mem_insert_of_mem (Finset.mem_singleton_self k₁)
      rcases Finset.mem_insert.mp hk₁_mem with h | h
      · exact absurd h hka₁
      · exact Finset.mem_singleton.mp h
    have hQ_card : Q.card = 4 := by rw [Finset.card_image_of_injOn hQ_inj, hS₀_card]
    have h0_not : (∅ : Finset (Fin 6)) ∉ Q := by
      intro h; obtain ⟨k, _, hk⟩ := Finset.mem_image.mp h
      exact Finset.notMem_empty a (hk ▸ Finset.mem_insert_self a {k})
    have hS₁_not : S₁ ∉ Q := by
      intro h; obtain ⟨k, hk, heq⟩ := Finset.mem_image.mp h
      exact (Finset.mem_sdiff.mp hk).2
        (heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self k))
    have hP_card : (insert (∅ : Finset (Fin 6)) (insert S₁ Q)).card = 6 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hS₁_not, hQ_card]
      simp [Finset.ne_empty_of_mem haS₁ |>.symm, h0_not]
    have hsub : (insert (∅ : Finset (Fin 6)) (insert S₁ Q)).image (indWord (n := 6)) ⊆
        ballFinset u 2 ∩ ballFinset (constQaryWord 2 6 0) 2 := by
      intro y hy
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_insert.mp hT with rfl | hT'
      · refine Finset.mem_inter.mpr ⟨mem_ballFinset_iff.mpr ?_, mem_ballFinset_iff.mpr ?_⟩
        · rw [hu_ind, dist_indWord_eq]; simp [hS₁_card, hw2]
        · rw [dist_const_zero_eq_binWeight, binWeight_indWord]; simp
      · rcases Finset.mem_insert.mp hT' with rfl | hTQ
        · refine Finset.mem_inter.mpr ⟨mem_ballFinset_iff.mpr ?_, mem_ballFinset_iff.mpr ?_⟩
          · rw [← hu_ind]; simp
          · rw [dist_const_zero_eq_binWeight, binWeight_indWord, hS₁_card, hw2]
        · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hTQ
          have hk_not : k ∉ S₁ := (Finset.mem_sdiff.mp hk).2
          have hs1 : ({a, k} : Finset (Fin 6)) \ S₁ = {k} := by
            ext i; simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨?_, by rintro rfl; exact ⟨Or.inr rfl, hk_not⟩⟩
            rintro ⟨rfl | rfl, hi⟩
            · exact absurd haS₁ hi
            · rfl
          have hs2 : S₁ \ {a, k} = S₁.erase a := by
            ext i
            simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton,
              Finset.mem_erase]
            refine ⟨fun ⟨hi, hne⟩ ↦ ⟨fun h ↦ hne (Or.inl h), hi⟩, fun ⟨hia, hi⟩ ↦ ⟨hi, ?_⟩⟩
            rintro (rfl | rfl)
            · exact hia rfl
            · exact hk_not hi
          refine Finset.mem_inter.mpr ⟨mem_ballFinset_iff.mpr ?_, mem_ballFinset_iff.mpr ?_⟩
          · rw [hu_ind, dist_indWord_eq, hs1, hs2, Finset.card_singleton,
              Finset.card_erase_of_mem haS₁, hS₁_card, hw2]
          · rw [dist_const_zero_eq_binWeight, binWeight_indWord]
            exact (Finset.card_insert_le a {k}).trans (by simp)
    exact card_ge_of_subset
      (by rw [Finset.card_image_of_injective _ indWord_injective, hP_card]) hsub
  · have hdisj : Disjoint (S₁.powersetCard 1) (S₁.powersetCard 2) :=
      Finset.disjoint_left.mpr fun T h1 h2 ↦ by
        have c1 := (Finset.mem_powersetCard.mp h1).2
        have c2 := (Finset.mem_powersetCard.mp h2).2
        omega
    have hsub : (S₁.powersetCard 1 ∪ S₁.powersetCard 2).image indWord ⊆
        ballFinset u 2 ∩ ballFinset (constQaryWord 2 6 0) 2 := by
      intro y hy
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hy
      have hT_mem : (T ⊆ S₁ ∧ T.card = 1) ∨ (T ⊆ S₁ ∧ T.card = 2) := by
        simpa [Finset.mem_union, Finset.mem_powersetCard] using hT
      rcases hT_mem with ⟨hTS, hTc⟩ | ⟨hTS, hTc⟩
      · refine Finset.mem_inter.mpr ⟨mem_ballFinset_iff.mpr ?_, mem_ballFinset_iff.mpr ?_⟩
        · rw [hu_ind, dist_indWord_of_subset hTS, hS₁_card, hw3, hTc]
        · rw [dist_const_zero_eq_binWeight, binWeight_indWord, hTc]; decide
      · refine Finset.mem_inter.mpr ⟨mem_ballFinset_iff.mpr ?_, mem_ballFinset_iff.mpr ?_⟩
        · rw [hu_ind, dist_indWord_of_subset hTS, hS₁_card, hw3, hTc]; decide
        · rw [dist_const_zero_eq_binWeight, binWeight_indWord, hTc]
    have himg_card :
        6 ≤ ((S₁.powersetCard 1 ∪ S₁.powersetCard 2).image (indWord (n := 6))).card := by
      rw [Finset.card_image_of_injective _ indWord_injective,
        Finset.card_union_of_disjoint hdisj, Finset.card_powersetCard, Finset.card_powersetCard,
        hS₁_card, hw3]
      decide
    exact card_ge_of_subset himg_card hsub
  · have hsub : (S₁.powersetCard 2).image indWord ⊆
        ballFinset u 2 ∩ ballFinset (constQaryWord 2 6 0) 2 := by
      intro y hy
      obtain ⟨T, hT, rfl⟩ := Finset.mem_image.mp hy
      rcases Finset.mem_powersetCard.mp hT with ⟨hTS, hTc⟩
      refine Finset.mem_inter.mpr ⟨mem_ballFinset_iff.mpr ?_, mem_ballFinset_iff.mpr ?_⟩
      · rw [hu_ind, dist_indWord_of_subset hTS, hS₁_card, hw4, hTc]
      · rw [dist_const_zero_eq_binWeight, binWeight_indWord, hTc]
    have himg_card : 6 ≤ ((S₁.powersetCard 2).image (indWord (n := 6))).card := by
      rw [Finset.card_image_of_injective _ indWord_injective, Finset.card_powersetCard,
        hS₁_card, hw4]
      decide
    exact card_ge_of_subset himg_card hsub

/-- Binary normalized-hole lower bound `K_2(6, 2) ≥ 4` (Section 9.5 & Table 5). -/
theorem smallLowerBinary262Lower_valid : QaryKLower 2 6 2 4 := by
  rw [qaryKLower_def]
  intro C hC
  by_contra! hlt
  obtain ⟨c₀, hc₀, _⟩ := (coversFinset_def C 2).mp hC (constQaryWord 2 6 0)
  let C' : Finset (QaryWord 2 6) := C.image (xorWord c₀)
  have hC'_cov : CoversFinset C' 2 := coversFinset_image_xorWord c₀ hC
  have hC'_card : C'.card ≤ 3 := (Finset.card_image_le).trans (Nat.lt_succ_iff.mp hlt)
  have h0_mem : constQaryWord 2 6 0 ∈ C' := by
    rw [← xorWord_self c₀]; exact Finset.mem_image_of_mem _ hc₀
  let D : Finset (QaryWord 2 6) := C'.erase (constQaryWord 2 6 0)
  have hD_le : D.card ≤ 2 := by rw [Finset.card_erase_of_mem h0_mem]; omega
  let H : Finset (QaryWord 2 6) := Finset.univ.filter fun x ↦ 3 ≤ binWeight x
  have hH_card : H.card = 42 := by
    have hcomp : H = Finset.univ \ ballFinset (constQaryWord 2 6 0) 2 := by
      ext x; simp only [H, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and,
        mem_ballFinset_iff, dist_const_zero_eq_binWeight]; omega
    have hadd := Finset.card_sdiff_add_card_eq_card
      (Finset.subset_univ (ballFinset (constQaryWord 2 6 0) 2))
    rw [← hcomp, ballFinset_six_card, Finset.card_univ, qaryWord_card] at hadd; omega
  have hH_cov : H ⊆ D.biUnion fun u ↦ ballFinset u 2 ∩ H := by
    intro x hx
    have hge3 : 3 ≤ binWeight x := (Finset.mem_filter.mp hx).2
    obtain ⟨u, hu, hdist⟩ := (coversFinset_def C' 2).mp hC'_cov x
    have hu0 : u ≠ constQaryWord 2 6 0 := by
      rintro rfl; rw [dist_const_zero_eq_binWeight] at hdist; omega
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_erase.mpr ⟨hu0, hu⟩,
      Finset.mem_inter.mpr ⟨mem_ballFinset_iff.mpr hdist, hx⟩⟩
  have hsum_ge : 42 ≤ ∑ u ∈ D, (ballFinset u 2 ∩ H).card := by
    calc 42 = H.card := hH_card.symm
      _ ≤ (D.biUnion fun u ↦ ballFinset u 2 ∩ H).card := Finset.card_le_card hH_cov
      _ ≤ ∑ u ∈ D, (ballFinset u 2 ∩ H).card := Finset.card_biUnion_le
  have hterm_le : ∀ u, (ballFinset u 2 ∩ H).card ≤ 22 := fun u ↦
    (Finset.card_le_card Finset.inter_subset_left).trans (ballFinset_six_card u).le
  have hterm_low : ∀ u, binWeight u ≤ 4 → (ballFinset u 2 ∩ H).card ≤ 16 := by
    intro u hw
    have h1 := Finset.card_filter_add_card_filter_not (s := ballFinset u 2)
      (fun x ↦ 3 ≤ binWeight x)
    have heq1 : (ballFinset u 2).filter (fun x ↦ 3 ≤ binWeight x) = ballFinset u 2 ∩ H := by
      ext x; by_cases hx : 3 ≤ binWeight x <;> simp [H, hx]
    have heq2 : (ballFinset u 2).filter (fun x ↦ ¬ 3 ≤ binWeight x) =
        ballFinset u 2 ∩ ballFinset (constQaryWord 2 6 0) 2 := by
      ext x; simp only [Finset.mem_filter, Finset.mem_inter, mem_ballFinset_iff,
        dist_const_zero_eq_binWeight]; omega
    have h6 := six_le_card_ball2_inter_low u hw
    have h22 := ballFinset_six_card u
    rw [heq1, heq2] at h1; omega
  have hD_eq : D.card = 2 := by
    by_contra hne2
    have hsum_le22 : ∑ u ∈ D, (ballFinset u 2 ∩ H).card ≤ 22 :=
      (Finset.sum_le_sum fun u _ ↦ hterm_le u).trans (by simp [Finset.sum_const]; omega)
    omega
  obtain ⟨u, v, huv, hD_pair⟩ := Finset.card_eq_two.mp hD_eq
  rw [hD_pair, Finset.sum_pair huv] at hsum_ge
  have hwu : 5 ≤ binWeight u := by
    by_contra! hle; have hu16 := hterm_low u (by omega); have hv22 := hterm_le v; omega
  have hwv : 5 ≤ binWeight v := by
    by_contra! hle; have hv16 := hterm_low v (by omega); have hu22 := hterm_le u; omega
  let Z : Finset (Fin 6) := Finset.univ.filter fun i : Fin 6 ↦ u i = 0 ∨ v i = 0
  have hZ_le : Z.card ≤ 2 := by
    have hsub : Z ⊆ (Finset.univ.filter fun i : Fin 6 ↦ u i = 0) ∪
        (Finset.univ.filter fun i : Fin 6 ↦ v i = 0) := fun i hi ↦ by
      simpa [Z] using hi
    have hu0 : (Finset.univ.filter fun i : Fin 6 ↦ u i = 0).card ≤ 1 := by
      have h := binWeight_add_zeros u; omega
    have hv0 : (Finset.univ.filter fun i : Fin 6 ↦ v i = 0).card ≤ 1 := by
      have h := binWeight_add_zeros v; omega
    exact (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans (by omega))
  let R : Finset (Fin 6) := Finset.univ \ Z
  have hR_card : R.card + Z.card = 6 := by
    simpa [R] using Finset.card_sdiff_add_card_eq_card (Finset.subset_univ Z)
  obtain ⟨T, hTR, hT_card⟩ := Finset.exists_subset_card_eq (by omega : 3 - Z.card ≤ R.card)
  let S : Finset (Fin 6) := Z ∪ T
  have hS_card : S.card = 3 := by
    have hdisj : Disjoint Z T := Finset.disjoint_left.mpr fun i hiZ hiT ↦
      (Finset.mem_sdiff.mp (hTR hiT)).2 hiZ
    rw [Finset.card_union_of_disjoint hdisj, hT_card]; omega
  have hdiff_card : (Finset.univ \ S).card = 3 := by
    have h := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ S)
    have huniv : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
    omega
  let x : QaryWord 2 6 := indWord S
  have hdist_ge3 : ∀ w : QaryWord 2 6, (∀ i, w i = 0 → i ∈ Z) → 3 ≤ dist x w := by
    intro w hwZ
    exact le_dist_of_subset x w hdiff_card.ge fun i hi ↦ by
      have hiS : i ∉ S := (Finset.mem_sdiff.mp hi).2
      have hw1 : w i ≠ 0 := fun h0 ↦ hiS (Finset.mem_union_left _ (hwZ i h0))
      simpa [x, indWord_apply, hiS] using hw1.symm
  obtain ⟨c, hcC', hdist⟩ := (coversFinset_def C' 2).mp hC'_cov x
  by_cases hc0' : c = constQaryWord 2 6 0
  · rw [hc0', dist_const_zero_eq_binWeight, binWeight_indWord, hS_card] at hdist; omega
  · have hcD : c ∈ D := Finset.mem_erase.mpr ⟨hc0', hcC'⟩
    rw [hD_pair, Finset.mem_insert, Finset.mem_singleton] at hcD
    rcases hcD with rfl | rfl
    · have h3 := hdist_ge3 c fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inl hi⟩
      omega
    · have h3 := hdist_ge3 c fun i hi ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ i, Or.inr hi⟩
      omega

/-- Exact covering number `K_2(6, 2) = 4` (Section 9.5 & Table 5). -/
theorem qaryKSpec_binary262 : QaryKSpec 2 6 2 4 :=
  QaryKSpec.ofUpperLower binary262Upper_valid smallLowerBinary262Lower_valid

end Binary262

section CanonicalBridges

/-- Canonical `TauCeti.minCoveringCard` version of `K_2(5, 1) = 7`. -/
theorem minCoveringCard_two_five_one : TauCeti.minCoveringCard 2 5 1 = 7 :=
  (qaryKSpec_iff_minCoveringCard_eq (by decide) 5 1 7).mp qaryKSpec_binary251

/-- Canonical `TauCeti.minCoveringCard` version of `K_2(6, 2) = 4`. -/
theorem minCoveringCard_two_six_two : TauCeti.minCoveringCard 2 6 2 = 4 :=
  (qaryKSpec_iff_minCoveringCard_eq (by decide) 6 2 4).mp qaryKSpec_binary262

/-- Canonical `TauCeti.minCoveringCard` version of `K_3(3, 1) ≥ 5`. -/
theorem minCoveringCard_three_three_one_ge : 5 ≤ TauCeti.minCoveringCard 3 3 1 :=
  (qaryKLower_iff_le_minCoveringCard (by decide) 3 1 5).mp smallLowerTernary331Lower_valid

/-- Canonical `TauCeti.minCoveringCard` version of `K_4(3, 1) ≥ 8`. -/
theorem minCoveringCard_four_three_one_ge : 8 ≤ TauCeti.minCoveringCard 4 3 1 :=
  (qaryKLower_iff_le_minCoveringCard (by decide) 3 1 8).mp sparseSlice431Lower_valid

/-- Canonical `TauCeti.minCoveringCard` version of `K_9(3, 1) ≥ 36`. -/
theorem minCoveringCard_nine_three_one_ge : 36 ≤ TauCeti.minCoveringCard 9 3 1 :=
  (qaryKLower_iff_le_minCoveringCard (by decide) 3 1 36).mp sparseSlice931Lower_valid

end CanonicalBridges

end Papers.arxiv_2606_09600
