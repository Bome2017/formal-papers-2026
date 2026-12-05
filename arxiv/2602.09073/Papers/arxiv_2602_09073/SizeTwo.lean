module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sagar Mandal, Neetu, "Exact and Asymptotic
   Counts of MSTD, MDTS, and Balanced Sets in Dicyclic Groups", arXiv:2602.09073 (v1),
   https://arxiv.org/abs/2602.09073. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_09073.Defs
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Exact and Asymptotic Counts of Size-Two MSTD, MDTS, and Balanced Subsets in $\mathrm{Dic}_{4n}$

This module formalizes Section 3, Theorem 1.4 (`\label{Theorem1.0}`), Remark 1.5, and the
small-group numerical checks from Tables 1 and 2 of Mandal and Neetu (`arXiv:2602.09073v1`).

## Main declarations

* `Papers.arxiv_2602_09073.familyMulDominantCount_sizeTwoTypeA`,
  `Papers.arxiv_2602_09073.familyDivDominantCount_sizeTwoTypeA`,
  `Papers.arxiv_2602_09073.familyMulDivBalancedCount_sizeTwoTypeA`: Case 1 counts for pure
  rotation pairs $\{a^i, a^j\}$.
* `Papers.arxiv_2602_09073.familyMulDominantCount_sizeTwoTypeB_of_odd`,
  `Papers.arxiv_2602_09073.familyDivDominantCount_sizeTwoTypeB_of_odd`,
  `Papers.arxiv_2602_09073.familyMulDivBalancedCount_sizeTwoTypeB_of_odd`,
  `Papers.arxiv_2602_09073.familyMulDominantCount_sizeTwoTypeB_of_even`,
  `Papers.arxiv_2602_09073.familyDivDominantCount_sizeTwoTypeB_of_even`,
  `Papers.arxiv_2602_09073.familyMulDivBalancedCount_sizeTwoTypeB_of_even`: Case 2 counts for
  mixed rotation-reflection pairs $\{a^i, a^j b\}$ according to the parity of $n$.
* `Papers.arxiv_2602_09073.familyMulDominantCount_sizeTwoTypeC`,
  `Papers.arxiv_2602_09073.familyDivDominantCount_sizeTwoTypeC`,
  `Papers.arxiv_2602_09073.familyMulDivBalancedCount_sizeTwoTypeC`: Case 3 counts for pure
  reflection pairs $\{a^i b, a^j b\}$.
* `Papers.arxiv_2602_09073.mulDominantCardCount_two_of_even`,
  `Papers.arxiv_2602_09073.divDominantCardCount_two_of_even`,
  `Papers.arxiv_2602_09073.mulDivBalancedCardCount_two_of_even`,
  `Papers.arxiv_2602_09073.mulDominantCardCount_two_of_odd`,
  `Papers.arxiv_2602_09073.divDominantCardCount_two_of_odd`,
  `Papers.arxiv_2602_09073.mulDivBalancedCardCount_two_of_odd`: Theorem 1.4
  (`\label{Theorem1.0}`), giving exact counts $\mathrm{S}_{\mathrm{Dic}_{4n}}(2)$,
  $\mathrm{D}_{\mathrm{Dic}_{4n}}(2)$, and $\mathrm{B}_{\mathrm{Dic}_{4n}}(2)$.
* `Papers.arxiv_2602_09073.tendsto_mulDominantCardCount_two_div_balanced`: Remark 1.5, showing
  $\mathrm{S}_{\mathrm{Dic}_{4n}}(2) / \mathrm{B}_{\mathrm{Dic}_{4n}}(2) \to 1$ as $n \to \infty$.
* `Papers.arxiv_2602_09073.mulDominantCardCount_quaternionGroup_two_two`,
  `Papers.arxiv_2602_09073.mulDominantCardCount_quaternionGroup_three_two`,
  `Papers.arxiv_2602_09073.mulDominantCardCount_quaternionGroup_four_two`,
  `Papers.arxiv_2602_09073.mulDominantCardCount_quaternionGroup_five_two`: small-group benchmark
  verifications for Tables 1 and 2 (`\label{table 1}`, `\label{table 2}`).

## Source correspondence

Corresponds to `Main.tex` (v1):
* Section 3 (`\label{section-3}`, `Main.tex:462-492`): Cases 1–3 for `sizeTwoTypeA`–`sizeTwoTypeC`.
* Theorem 1.4 (`\label{Theorem1.0}`, `Main.tex:202-218`): `mulDominantCardCount_two_of_even`,
  `divDominantCardCount_two_of_even`, `mulDivBalancedCardCount_two_of_even`,
  `mulDominantCardCount_two_of_odd`, `divDominantCardCount_two_of_odd`,
  `mulDivBalancedCardCount_two_of_odd`.
* Remark 1.5 (`Main.tex:219-226`): `tendsto_mulDominantCardCount_two_div_balanced`.
* Tables 1 and 2 (`\label{table 1}`, `\label{table 2}`, `Main.tex:137-178`): explicit counts for
  $\mathrm{Dic}_8, \mathrm{Dic}_{12}, \mathrm{Dic}_{16}, \mathrm{Dic}_{20}$ at $m = 2$ and
  $D_8, \mathrm{Dic}_8$ at $m = 2, 3, 4$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_09073

open scoped Finset Pointwise

/-! ### 1. General Two-Element Product and Quotient Set Helpers -/

private theorem pair_mul_pair {G : Type*} [Group G] [DecidableEq G] (x y : G) :
    ({x, y} : Finset G) * {x, y} = {x * x, x * y, y * x, y * y} := by
  ext z
  simp only [Finset.mem_mul, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨x, Or.inl rfl, x, Or.inl rfl, rfl⟩
    · exact ⟨x, Or.inl rfl, y, Or.inr rfl, rfl⟩
    · exact ⟨y, Or.inr rfl, x, Or.inl rfl, rfl⟩
    · exact ⟨y, Or.inr rfl, y, Or.inr rfl, rfl⟩

private theorem pair_div_pair {G : Type*} [Group G] [DecidableEq G] (x y : G) :
    ({x, y} : Finset G) / {x, y} = {1, x / y, y / x} := by
  ext z
  simp only [Finset.mem_div, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨a, ha, b, hb, rfl⟩
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp
  · rintro (rfl | rfl | rfl)
    · exact ⟨x, Or.inl rfl, x, Or.inl rfl, div_self' x⟩
    · exact ⟨x, Or.inl rfl, y, Or.inr rfl, rfl⟩
    · exact ⟨y, Or.inr rfl, x, Or.inl rfl, rfl⟩

private theorem family_counts_of_all_balanced {n : ℕ}
    (ℱ : Finset (Finset (QuaternionGroup n)))
    (hcard : ∀ S ∈ ℱ, #S = 2) (hbal : ∀ S ∈ ℱ, S.IsMulDivBalanced) :
    familyMulDominantCount n 2 ℱ = 0 ∧
      familyDivDominantCount n 2 ℱ = 0 ∧
      familyMulDivBalancedCount n 2 ℱ = #ℱ := by
  have hm : familyMulDominantCount n 2 ℱ = 0 := by
    rw [familyMulDominantCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS h
    exact h.2.not_isMulDivBalanced (hbal S hS)
  have hd : familyDivDominantCount n 2 ℱ = 0 := by
    rw [familyDivDominantCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro S hS h
    exact h.2.not_isMulDivBalanced (hbal S hS)
  have hb : familyMulDivBalancedCount n 2 ℱ = #ℱ := by
    rw [familyMulDivBalancedCount_def]
    congr 1
    rw [Finset.filter_eq_self]
    intro S hS
    exact ⟨hcard S hS, hbal S hS⟩
  exact ⟨hm, hd, hb⟩

/-! ### 2. Section 3 Case 1: Pure Rotation Pairs (`sizeTwoTypeA`) -/

private theorem mul_pair_rot (n : ℕ) (i j : ZMod (2 * n)) :
    ({rot n i, rot n j} : Finset (QuaternionGroup n)) * {rot n i, rot n j} =
      {rot n (2 * i), rot n (i + j), rot n (2 * j)} := by
  classical
  rw [pair_mul_pair]
  simp only [rot_mul_rot, ← two_mul]
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  rw [add_comm j i]
  tauto

private theorem div_pair_rot (n : ℕ) (i j : ZMod (2 * n)) :
    ({rot n i, rot n j} : Finset (QuaternionGroup n)) / {rot n i, rot n j} =
      {1, rot n (i - j), rot n (j - i)} := by
  classical
  rw [pair_div_pair]
  simp only [rot_div_rot]

private theorem isMulDivBalanced_pair_rot (n : ℕ) {i j : ZMod (2 * n)} (hij : i ≠ j) :
    ({rot n i, rot n j} : Finset (QuaternionGroup n)).IsMulDivBalanced := by
  classical
  rw [Finset.isMulDivBalanced_iff, mul_pair_rot, div_pair_rot]
  have hm1 : rot n (2 * i) ≠ rot n (i + j) := by
    rw [ne_eq, rot_inj]
    intro h
    apply hij
    calc
      i = 2 * i - i := by ring
      _ = (i + j) - i := by rw [h]
      _ = j := by ring
  have hm2 : rot n (i + j) ≠ rot n (2 * j) := by
    rw [ne_eq, rot_inj]
    intro h
    apply hij
    calc
      i = (i + j) - j := by ring
      _ = 2 * j - j := by rw [h]
      _ = j := by ring
  have hd1 : (1 : QuaternionGroup n) ≠ rot n (i - j) := by
    rw [← rot_zero n, ne_eq, rot_inj]
    intro h
    exact hij (eq_of_sub_eq_zero h.symm)
  have hd2 : (1 : QuaternionGroup n) ≠ rot n (j - i) := by
    rw [← rot_zero n, ne_eq, rot_inj]
    intro h
    exact hij (eq_of_sub_eq_zero h.symm).symm
  have hiff : 2 * i = 2 * j ↔ i - j = j - i := by
    constructor
    · intro h
      calc
        i - j = 2 * i - i - j := by ring
        _ = 2 * j - i - j := by rw [h]
        _ = j - i := by ring
    · intro h
      calc
        2 * i = (i - j) + i + j := by ring
        _ = (j - i) + i + j := by rw [h]
        _ = 2 * j := by ring
  by_cases h2 : 2 * i = 2 * j
  · have hdeq : i - j = j - i := hiff.mp h2
    have hmeq : ({rot n (2 * i), rot n (i + j), rot n (2 * j)} : Finset (QuaternionGroup n)) =
        {rot n (2 * i), rot n (i + j)} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton, h2]
      tauto
    have hdeq' : ({1, rot n (i - j), rot n (j - i)} : Finset (QuaternionGroup n)) =
        {1, rot n (i - j)} := by
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton, hdeq]
      tauto
    rw [hmeq, hdeq', Finset.card_pair hm1, Finset.card_pair hd1]
  · have hm13 : rot n (2 * i) ≠ rot n (2 * j) := by
      rw [ne_eq, rot_inj]
      exact h2
    have hd12 : rot n (i - j) ≠ rot n (j - i) := by
      rw [ne_eq, rot_inj]
      exact mt hiff.mpr h2
    rw [Finset.card_insert_of_notMem (by simp [hm1, hm13]), Finset.card_pair hm2,
      Finset.card_insert_of_notMem (by simp [hd1, hd2]), Finset.card_pair hd12]

private theorem isMulDivBalanced_of_mem_sizeTwoTypeA {n : ℕ} [NeZero n]
    {S : Finset (QuaternionGroup n)} (hS : S ∈ sizeTwoTypeA n) :
    S.IsMulDivBalanced := by
  rw [sizeTwoTypeA_def, Finset.mem_powersetCard] at hS
  obtain ⟨hsub, hcard⟩ := hS
  obtain ⟨x, y, hxy, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨i, rfl⟩ := mem_rotCoset_iff.mp (hsub (Finset.mem_insert_self x {y}))
  obtain ⟨j, rfl⟩ := mem_rotCoset_iff.mp
    (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
  exact isMulDivBalanced_pair_rot n fun h ↦ hxy (congrArg (rot n) h)

private theorem card_sizeTwoTypeA (n : ℕ) [NeZero n] :
    #(sizeTwoTypeA n) = n * (2 * n - 1) := by
  rw [sizeTwoTypeA_def, Finset.card_powersetCard, card_rotCoset, Nat.choose_two_right]
  have hmul : 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) := by ring
  rw [hmul, Nat.mul_div_cancel_left _ Nat.two_pos]

/-- Section 3, Case 1 (`Main.tex:473`): no pure-rotation pair in $\mathrm{Dic}_{4n}$ is MSTD. -/
theorem familyMulDominantCount_sizeTwoTypeA (n : ℕ) [NeZero n] :
    familyMulDominantCount n 2 (sizeTwoTypeA n) = 0 :=
  (family_counts_of_all_balanced (sizeTwoTypeA n)
    (fun _ hS ↦ (Finset.mem_powersetCard.mp (sizeTwoTypeA_def n ▸ hS)).2)
    (fun _ hS ↦ isMulDivBalanced_of_mem_sizeTwoTypeA hS)).1

/-- Section 3, Case 1 (`Main.tex:473`): no pure-rotation pair in $\mathrm{Dic}_{4n}$ is MDTS. -/
theorem familyDivDominantCount_sizeTwoTypeA (n : ℕ) [NeZero n] :
    familyDivDominantCount n 2 (sizeTwoTypeA n) = 0 :=
  (family_counts_of_all_balanced (sizeTwoTypeA n)
    (fun _ hS ↦ (Finset.mem_powersetCard.mp (sizeTwoTypeA_def n ▸ hS)).2)
    (fun _ hS ↦ isMulDivBalanced_of_mem_sizeTwoTypeA hS)).2.1

/-- Section 3, Case 1 (`Main.tex:473`): all $n(2n - 1)$ pure-rotation pairs in $\mathrm{Dic}_{4n}$
are balanced. -/
theorem familyMulDivBalancedCount_sizeTwoTypeA (n : ℕ) [NeZero n] :
    familyMulDivBalancedCount n 2 (sizeTwoTypeA n) = n * (2 * n - 1) := by
  rw [(family_counts_of_all_balanced (sizeTwoTypeA n)
    (fun _ hS ↦ (Finset.mem_powersetCard.mp (sizeTwoTypeA_def n ▸ hS)).2)
    (fun _ hS ↦ isMulDivBalanced_of_mem_sizeTwoTypeA hS)).2.2, card_sizeTwoTypeA]

/-! ### 3. Section 3 Case 2: Mixed Rotation-Reflection Pairs (`sizeTwoTypeB`) -/

private theorem n_ne_zero_zmod (n : ℕ) [NeZero n] : (n : ZMod (2 * n)) ≠ 0 := by
  have hpos : 0 < n := NeZero.pos n
  have hlt : n < 2 * n := by omega
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt hlt, ZMod.val_zero] at hval
  omega

private theorem mul_pair_rot_refl (n : ℕ) (i j : ZMod (2 * n)) :
    ({rot n i, refl n j} : Finset (QuaternionGroup n)) * {rot n i, refl n j} =
      {rot n (2 * i), refl n (i + j), refl n (j - i), rot n n} := by
  classical
  rw [pair_mul_pair]
  simp only [rot_mul_rot, rot_mul_refl, refl_mul_rot, refl_mul_refl, ← two_mul, sub_self,
    zero_add]

private theorem div_pair_rot_refl (n : ℕ) (i j : ZMod (2 * n)) :
    ({rot n i, refl n j} : Finset (QuaternionGroup n)) / {rot n i, refl n j} =
      {1, refl n (i + j + (n : ZMod (2 * n))), refl n (i + j)} := by
  classical
  rw [pair_div_pair]
  simp only [rot_div_refl, refl_div_rot, add_comm j i]

private theorem card_div_pair_rot_refl (n : ℕ) [NeZero n] (i j : ZMod (2 * n)) :
    #(({rot n i, refl n j} : Finset (QuaternionGroup n)) / {rot n i, refl n j}) = 3 := by
  classical
  rw [div_pair_rot_refl]
  have h1 : (1 : QuaternionGroup n) ≠ refl n (i + j + (n : ZMod (2 * n))) := by
    rw [← rot_zero n]
    exact rot_ne_refl n 0 _
  have h2 : (1 : QuaternionGroup n) ≠ refl n (i + j) := by
    rw [← rot_zero n]
    exact rot_ne_refl n 0 _
  have h3 : refl n (i + j + (n : ZMod (2 * n))) ≠ refl n (i + j) := by
    rw [ne_eq, refl_inj]
    intro h
    apply n_ne_zero_zmod n
    calc
      (n : ZMod (2 * n)) = (i + j + (n : ZMod (2 * n))) - (i + j) := by ring
      _ = (i + j) - (i + j) := by rw [h]
      _ = 0 := by ring
  rw [Finset.card_insert_of_notMem (by simp [h1, h2]), Finset.card_pair h3]

private theorem card_mul_pair_rot_refl_eq_three_iff (n : ℕ) [NeZero n] (i j : ZMod (2 * n)) :
    #(({rot n i, refl n j} : Finset (QuaternionGroup n)) * {rot n i, refl n j}) = 3 ↔
      2 * i = (n : ZMod (2 * n)) ∨ 2 * i = 0 := by
  classical
  rw [mul_pair_rot_refl]
  have hunion : ({rot n (2 * i), refl n (i + j), refl n (j - i), rot n n} :
      Finset (QuaternionGroup n)) =
      {rot n (2 * i), rot n n} ∪ {refl n (i + j), refl n (j - i)} := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    tauto
  have hdisj : Disjoint ({rot n (2 * i), rot n n} : Finset (QuaternionGroup n))
      {refl n (i + j), refl n (j - i)} := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
    rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2
    · exact rot_ne_refl n _ _ (h1.symm.trans h2)
    · exact rot_ne_refl n _ _ (h1.symm.trans h2)
    · exact rot_ne_refl n _ _ (h1.symm.trans h2)
    · exact rot_ne_refl n _ _ (h1.symm.trans h2)
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hrefl_eq : refl n (i + j) = refl n (j - i) ↔ 2 * i = 0 := by
    rw [refl_inj]
    constructor
    · intro h
      calc
        2 * i = (i + j) + i - j := by ring
        _ = (j - i) + i - j := by rw [h]
        _ = 0 := by ring
    · intro h
      calc
        i + j = 2 * i + (j - i) := by ring
        _ = 0 + (j - i) := by rw [h]
        _ = j - i := by ring
  have hne_both : ¬ (2 * i = (n : ZMod (2 * n)) ∧ 2 * i = 0) := by
    rintro ⟨h1, h2⟩
    exact n_ne_zero_zmod n (h1.symm.trans h2)
  by_cases hn : 2 * i = (n : ZMod (2 * n))
  · have h0 : 2 * i ≠ 0 := fun h ↦ hne_both ⟨hn, h⟩
    have hc1 : #({rot n (2 * i), rot n n} : Finset (QuaternionGroup n)) = 1 := by
      simp [hn]
    have hc2 : #({refl n (i + j), refl n (j - i)} : Finset (QuaternionGroup n)) = 2 :=
      Finset.card_pair (mt hrefl_eq.mp h0)
    rw [hc1, hc2]
    simp [hn]
  · by_cases h0 : 2 * i = 0
    · have hc1 : #({rot n (2 * i), rot n n} : Finset (QuaternionGroup n)) = 2 :=
        Finset.card_pair (by rw [ne_eq, rot_inj]; exact hn)
      have hc2 : #({refl n (i + j), refl n (j - i)} : Finset (QuaternionGroup n)) = 1 := by
        simp [hrefl_eq.mpr h0]
      rw [hc1, hc2]
      simp [h0]
    · have hc1 : #({rot n (2 * i), rot n n} : Finset (QuaternionGroup n)) = 2 :=
        Finset.card_pair (by rw [ne_eq, rot_inj]; exact hn)
      have hc2 : #({refl n (i + j), refl n (j - i)} : Finset (QuaternionGroup n)) = 2 :=
        Finset.card_pair (mt hrefl_eq.mp h0)
      rw [hc1, hc2]
      simp [hn, h0]

private theorem card_mul_pair_rot_refl_eq_four_of_not (n : ℕ) (i j : ZMod (2 * n))
    (h : ¬ (2 * i = (n : ZMod (2 * n)) ∨ 2 * i = 0)) :
    #(({rot n i, refl n j} : Finset (QuaternionGroup n)) * {rot n i, refl n j}) = 4 := by
  classical
  rw [mul_pair_rot_refl]
  push Not at h
  have h1 : rot n (2 * i) ≠ refl n (i + j) := rot_ne_refl n _ _
  have h2 : rot n (2 * i) ≠ refl n (j - i) := rot_ne_refl n _ _
  have h3 : rot n (2 * i) ≠ rot n n := by rw [ne_eq, rot_inj]; exact h.1
  have h4 : refl n (i + j) ≠ refl n (j - i) := by
    rw [ne_eq, refl_inj]
    intro heq
    apply h.2
    calc
      2 * i = (i + j) + i - j := by ring
      _ = (j - i) + i - j := by rw [heq]
      _ = 0 := by ring
  have h5 : refl n (i + j) ≠ rot n n := refl_ne_rot n _ _
  have hnot1 : rot n (2 * i) ∉ ({refl n (i + j), refl n (j - i), rot n n} :
      Finset (QuaternionGroup n)) := by
    intro hm
    rcases Finset.mem_insert.mp hm with hm | hm
    · exact h1 hm
    · rcases Finset.mem_insert.mp hm with hm | hm
      · exact h2 hm
      · exact h3 (Finset.mem_singleton.mp hm)
  have hnot2 : refl n (i + j) ∉ ({refl n (j - i), rot n n} :
      Finset (QuaternionGroup n)) := by
    intro hm
    rcases Finset.mem_insert.mp hm with hm | hm
    · exact h4 hm
    · exact h5 (Finset.mem_singleton.mp hm)
  rw [Finset.card_insert_of_notMem hnot1, Finset.card_insert_of_notMem hnot2,
    Finset.card_pair (refl_ne_rot n _ _)]

private theorem not_isDivDominant_pair_rot_refl (n : ℕ) [NeZero n] (i j : ZMod (2 * n)) :
    ¬ ({rot n i, refl n j} : Finset (QuaternionGroup n)).IsDivDominant := by
  rw [Finset.isDivDominant_iff, card_div_pair_rot_refl]
  by_cases h : 2 * i = (n : ZMod (2 * n)) ∨ 2 * i = 0
  · rw [(card_mul_pair_rot_refl_eq_three_iff n i j).mpr h]
    omega
  · rw [card_mul_pair_rot_refl_eq_four_of_not n i j h]
    omega

private theorem isMulDivBalanced_pair_rot_refl_iff (n : ℕ) [NeZero n] (i j : ZMod (2 * n)) :
    ({rot n i, refl n j} : Finset (QuaternionGroup n)).IsMulDivBalanced ↔
      2 * i = (n : ZMod (2 * n)) ∨ 2 * i = 0 := by
  rw [Finset.isMulDivBalanced_iff, card_div_pair_rot_refl,
    card_mul_pair_rot_refl_eq_three_iff]

private theorem pair_rot_refl_injective (n : ℕ) :
    Function.Injective fun p : ZMod (2 * n) × ZMod (2 * n) ↦
      ({rot n p.1, refl n p.2} : Finset (QuaternionGroup n)) := by
  rintro ⟨i1, j1⟩ ⟨i2, j2⟩ h
  dsimp only at h
  have hi : rot n i1 ∈ ({rot n i2, refl n j2} : Finset (QuaternionGroup n)) := by
    rw [← h]; simp
  have hj : refl n j1 ∈ ({rot n i2, refl n j2} : Finset (QuaternionGroup n)) := by
    rw [← h]; simp
  simp only [Finset.mem_insert, Finset.mem_singleton, rot_inj, rot_ne_refl, refl_ne_rot,
    refl_inj, or_false, false_or] at hi hj
  exact Prod.ext hi hj

private theorem card_sizeTwoTypeB (n : ℕ) [NeZero n] :
    #(sizeTwoTypeB n) = 4 * n * n := by
  have h2n : 0 < 2 * n := Nat.mul_pos Nat.two_pos (NeZero.pos n)
  have : NeZero (2 * n) := ⟨Nat.ne_of_gt h2n⟩
  rw [sizeTwoTypeB_def, Finset.card_image_of_injective _ (pair_rot_refl_injective n),
    Finset.card_product, Finset.card_univ, ZMod.card]
  ring

private theorem filter_two_mul_eq_zero (n : ℕ) [NeZero n] :
    ((Finset.univ : Finset (ZMod (2 * n))).filter fun i ↦ 2 * i = 0) =
      {0, (n : ZMod (2 * n))} := by
  have h2n : 0 < 2 * n := Nat.mul_pos Nat.two_pos (NeZero.pos n)
  have : NeZero (2 * n) := ⟨Nat.ne_of_gt h2n⟩
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hi
    have hcast : ((2 * i.val : ℕ) : ZMod (2 * n)) = 0 := by
      rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, hi]
    have hdvd2n : 2 * n ∣ 2 * i.val := (ZMod.natCast_eq_zero_iff (2 * i.val) (2 * n)).mp hcast
    have hdvdn : n ∣ i.val := (Nat.mul_dvd_mul_iff_left Nat.two_pos).mp hdvd2n
    obtain ⟨q, hq⟩ := hdvdn
    have hlt : i.val < 2 * n := ZMod.val_lt i
    have hpos : 0 < n := NeZero.pos n
    have hq_lt : q < 2 := Nat.lt_of_mul_lt_mul_left (by omega : n * q < n * 2)
    have hq_cases : q = 0 ∨ q = 1 := by omega
    rcases hq_cases with rfl | rfl
    · left
      rw [← ZMod.natCast_zmod_val i, hq]
      simp
    · right
      rw [← ZMod.natCast_zmod_val i, hq]
      simp
  · rintro (rfl | rfl)
    · ring
    · have h2 : (2 : ZMod (2 * n)) = ((2 : ℕ) : ZMod (2 * n)) := rfl
      rw [h2, ← Nat.cast_mul, ZMod.natCast_self]

private theorem filter_two_mul_eq_n_of_odd (n : ℕ) [NeZero n] (hn : Odd n) :
    ((Finset.univ : Finset (ZMod (2 * n))).filter fun i ↦ 2 * i = (n : ZMod (2 * n))) = ∅ := by
  have h2n : 0 < 2 * n := Nat.mul_pos Nat.two_pos (NeZero.pos n)
  have : NeZero (2 * n) := ⟨Nat.ne_of_gt h2n⟩
  rw [Finset.filter_eq_empty_iff]
  intro i _ hi
  have hcast : ((2 * i.val : ℕ) : ZMod (2 * n)) = ((n : ℕ) : ZMod (2 * n)) := by
    rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, hi]
  have hmod : 2 * i.val ≡ n [MOD 2 * n] :=
    (ZMod.natCast_eq_natCast_iff (2 * i.val) n (2 * n)).mp hcast
  have hmod2 : 2 * i.val ≡ n [MOD 2] := Nat.ModEq.of_mul_right n hmod
  obtain ⟨k, rfl⟩ := hn
  change (2 * i.val) % 2 = (2 * k + 1) % 2 at hmod2
  omega

private theorem card_filter_two_mul_eq_n_of_even (n : ℕ) [NeZero n] (hn : Even n) :
    #((Finset.univ : Finset (ZMod (2 * n))).filter fun i ↦ 2 * i = (n : ZMod (2 * n))) = 2 := by
  have h2n : 0 < 2 * n := Nat.mul_pos Nat.two_pos (NeZero.pos n)
  have : NeZero (2 * n) := ⟨Nat.ne_of_gt h2n⟩
  obtain ⟨k, hk⟩ := hn
  have hpos : 0 < n := NeZero.pos n
  have hk_pos : 1 ≤ k := by omega
  have heq : ((Finset.univ : Finset (ZMod (2 * n))).filter fun i ↦ 2 * i = (n : ZMod (2 * n))) =
      {((k : ℕ) : ZMod (2 * n)), ((3 * k : ℕ) : ZMod (2 * n))} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · intro hi
      let v := i.val
      have hcast : ((2 * v : ℕ) : ZMod (2 * n)) = ((n : ℕ) : ZMod (2 * n)) := by
        rw [Nat.cast_mul, Nat.cast_ofNat, ZMod.natCast_zmod_val, hi]
      have hmod : 2 * v ≡ n [MOD 2 * n] :=
        (ZMod.natCast_eq_natCast_iff (2 * v) n (2 * n)).mp hcast
      have hv_lt : v < 2 * n := ZMod.val_lt i
      have hmod_val : (2 * v) % (2 * n) = n % (2 * n) := hmod
      rw [Nat.mod_eq_of_lt (by omega : n < 2 * n), hk] at hmod_val
      rw [hk] at hv_lt
      have hdiv_mod := Nat.div_add_mod (2 * v) (2 * (k + k))
      rw [hmod_val] at hdiv_mod
      have hq_lt : (2 * v) / (2 * (k + k)) < 2 := Nat.div_lt_of_lt_mul (by omega)
      obtain ⟨q, hq⟩ : ∃ q, (2 * v) / (2 * (k + k)) = q := ⟨_, rfl⟩
      rw [hq] at hdiv_mod hq_lt
      have hv_cases : v = k ∨ v = 3 * k := by
        rcases (by omega : q = 0 ∨ q = 1) with rfl | rfl <;> omega
      rcases hv_cases with hv | hv
      · left; rw [← ZMod.natCast_zmod_val i]; exact congrArg Nat.cast hv
      · right; rw [← ZMod.natCast_zmod_val i]; exact congrArg Nat.cast hv
    · rintro (rfl | rfl)
      · have h2 : (2 : ZMod (2 * n)) = ((2 : ℕ) : ZMod (2 * n)) := rfl
        rw [h2, ← Nat.cast_mul]
        congr 1
        omega
      · have h2 : (2 : ZMod (2 * n)) = ((2 : ℕ) : ZMod (2 * n)) := rfl
        have h3 : 2 * (3 * k) = 2 * n + n := by omega
        rw [h2, ← Nat.cast_mul, h3, Nat.cast_add, ZMod.natCast_self, zero_add]
  rw [heq, Finset.card_pair]
  intro h
  have hval := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (by omega : k < 2 * n),
    ZMod.val_natCast_of_lt (by omega : 3 * k < 2 * n)] at hval
  omega

private theorem familyMulDivBalancedCount_sizeTwoTypeB_eq (n : ℕ) [NeZero n] :
    familyMulDivBalancedCount n 2 (sizeTwoTypeB n) =
      (#((Finset.univ : Finset (ZMod (2 * n))).filter fun i ↦ 2 * i = (n : ZMod (2 * n))) + 2) *
        (2 * n) := by
  have h2n : 0 < 2 * n := Nat.mul_pos Nat.two_pos (NeZero.pos n)
  have : NeZero (2 * n) := ⟨Nat.ne_of_gt h2n⟩
  let U := (Finset.univ : Finset (ZMod (2 * n)))
  rw [familyMulDivBalancedCount_def, sizeTwoTypeB_def, Finset.filter_image,
    Finset.card_image_of_injOn ((pair_rot_refl_injective n).injOn)]
  have hfilt : (U ×ˢ U).filter
      (fun p ↦ #{rot n p.1, refl n p.2} = 2 ∧
        ({rot n p.1, refl n p.2} : Finset (QuaternionGroup n)).IsMulDivBalanced) =
      (U.filter fun i ↦ 2 * i = (n : ZMod (2 * n)) ∨ 2 * i = 0) ×ˢ U := by
    ext ⟨i, j⟩
    simp only [U, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, and_true,
      Finset.card_pair (rot_ne_refl n i j), isMulDivBalanced_pair_rot_refl_iff]
  rw [hfilt, Finset.card_product, Finset.card_univ, ZMod.card, Finset.filter_or]
  have hdisj : Disjoint
      ((Finset.univ : Finset (ZMod (2 * n))).filter fun i ↦ 2 * i = (n : ZMod (2 * n)))
      ((Finset.univ : Finset (ZMod (2 * n))).filter fun i ↦ 2 * i = 0) := by
    rw [Finset.disjoint_filter]
    intro i _ h1 h2
    exact n_ne_zero_zmod n (h1.symm.trans h2)
  rw [Finset.card_union_of_disjoint hdisj, filter_two_mul_eq_zero,
    Finset.card_pair (n_ne_zero_zmod n).symm]

/-- Section 3, Subcase 2.1 (`Main.tex:481`): for odd $n$, no mixed pair in $\mathrm{Dic}_{4n}$
is MDTS. -/
theorem familyDivDominantCount_sizeTwoTypeB_of_odd (n : ℕ) [NeZero n] (hn : Odd n) :
    familyDivDominantCount n 2 (sizeTwoTypeB n) = 0 := by
  rw [familyDivDominantCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS h
  rw [sizeTwoTypeB_def] at hS
  rcases Finset.mem_image.mp hS with ⟨⟨i, j⟩, _, rfl⟩
  have hne : 2 * i ≠ (n : ZMod (2 * n)) := by
    have hempty := filter_two_mul_eq_n_of_odd n hn
    rw [Finset.filter_eq_empty_iff] at hempty
    exact hempty (Finset.mem_univ i)
  have hd := h.2
  rw [Finset.isDivDominant_iff, card_div_pair_rot_refl] at hd
  by_cases h0 : 2 * i = 0
  · rw [(card_mul_pair_rot_refl_eq_three_iff n i j).mpr (Or.inr h0)] at hd
    omega
  · rw [card_mul_pair_rot_refl_eq_four_of_not n i j (not_or.mpr ⟨hne, h0⟩)] at hd
    omega

/-- Section 3, Subcase 2.1 (`Main.tex:481`): for odd $n$, there are $4n$ balanced mixed pairs in
$\mathrm{Dic}_{4n}$. -/
theorem familyMulDivBalancedCount_sizeTwoTypeB_of_odd (n : ℕ) [NeZero n] (hn : Odd n) :
    familyMulDivBalancedCount n 2 (sizeTwoTypeB n) = 4 * n := by
  rw [familyMulDivBalancedCount_sizeTwoTypeB_eq, filter_two_mul_eq_n_of_odd n hn,
    Finset.card_empty]
  ring

/-- Section 3, Subcase 2.1 (`Main.tex:481`): for odd $n$, there are $4n(n - 1)$ MSTD mixed pairs
in $\mathrm{Dic}_{4n}$. -/
theorem familyMulDominantCount_sizeTwoTypeB_of_odd (n : ℕ) [NeZero n] (hn : Odd n) :
    familyMulDominantCount n 2 (sizeTwoTypeB n) = 4 * n * (n - 1) := by
  have hsum := familyCounts_sum_eq n 2 (sizeTwoTypeB n)
  have hfilt : (sizeTwoTypeB n).filter (fun S ↦ #S = 2) = sizeTwoTypeB n := by
    rw [Finset.filter_eq_self]
    intro S hS
    rw [sizeTwoTypeB_def] at hS
    rcases Finset.mem_image.mp hS with ⟨⟨i, j⟩, _, rfl⟩
    exact Finset.card_pair (rot_ne_refl n i j)
  rw [hfilt, card_sizeTwoTypeB, familyDivDominantCount_sizeTwoTypeB_of_odd n hn,
    familyMulDivBalancedCount_sizeTwoTypeB_of_odd n hn] at hsum
  have hsub : 4 * n * (n - 1) = 4 * n * n - 4 * n := by
    rw [Nat.mul_sub_left_distrib]
    ring_nf
  omega

/-- Section 3, Subcase 2.2 (`Main.tex:484`): for even $n$, no mixed pair in $\mathrm{Dic}_{4n}$
is MDTS. -/
theorem familyDivDominantCount_sizeTwoTypeB_of_even (n : ℕ) [NeZero n] (hn : Even n) :
    familyDivDominantCount n 2 (sizeTwoTypeB n) = 0 := by
  obtain ⟨k, rfl⟩ := hn
  rw [familyDivDominantCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro S hS h
  rw [sizeTwoTypeB_def] at hS
  rcases Finset.mem_image.mp hS with ⟨⟨i, j⟩, _, rfl⟩
  exact not_isDivDominant_pair_rot_refl (k + k) i j h.2

/-- Section 3, Subcase 2.2 (`Main.tex:484`): for even $n$, there are $8n$ balanced mixed pairs in
$\mathrm{Dic}_{4n}$. -/
theorem familyMulDivBalancedCount_sizeTwoTypeB_of_even (n : ℕ) [NeZero n] (hn : Even n) :
    familyMulDivBalancedCount n 2 (sizeTwoTypeB n) = 8 * n := by
  rw [familyMulDivBalancedCount_sizeTwoTypeB_eq, card_filter_two_mul_eq_n_of_even n hn]
  ring

/-- Section 3, Subcase 2.2 (`Main.tex:484`): for even $n$, there are $4n(n - 2)$ MSTD mixed pairs
in $\mathrm{Dic}_{4n}$. -/
theorem familyMulDominantCount_sizeTwoTypeB_of_even (n : ℕ) [NeZero n] (hn : Even n) :
    familyMulDominantCount n 2 (sizeTwoTypeB n) = 4 * n * (n - 2) := by
  have hsum := familyCounts_sum_eq n 2 (sizeTwoTypeB n)
  have hfilt : (sizeTwoTypeB n).filter (fun S ↦ #S = 2) = sizeTwoTypeB n := by
    rw [Finset.filter_eq_self]
    intro S hS
    rw [sizeTwoTypeB_def] at hS
    rcases Finset.mem_image.mp hS with ⟨⟨i, j⟩, _, rfl⟩
    exact Finset.card_pair (rot_ne_refl n i j)
  rw [hfilt, card_sizeTwoTypeB, familyDivDominantCount_sizeTwoTypeB_of_even n hn,
    familyMulDivBalancedCount_sizeTwoTypeB_of_even n hn] at hsum
  have hsub : 4 * n * (n - 2) = 4 * n * n - 8 * n := by
    rw [Nat.mul_sub_left_distrib]
    ring_nf
  omega

/-! ### 4. Section 3 Case 3: Pure Reflection Pairs (`sizeTwoTypeC`) -/

private theorem mul_pair_refl (n : ℕ) (i j : ZMod (2 * n)) :
    ({refl n i, refl n j} : Finset (QuaternionGroup n)) * {refl n i, refl n j} =
      {rot n n, rot n (i - j + (n : ZMod (2 * n))), rot n (j - i + (n : ZMod (2 * n)))} := by
  classical
  rw [pair_mul_pair]
  simp only [refl_mul_refl, sub_self, zero_add]
  ext z
  simp only [Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem div_pair_refl (n : ℕ) (i j : ZMod (2 * n)) :
    ({refl n i, refl n j} : Finset (QuaternionGroup n)) / {refl n i, refl n j} =
      {1, rot n (i - j), rot n (j - i)} := by
  classical
  rw [pair_div_pair]
  simp only [refl_div_refl]

private theorem isMulDivBalanced_pair_refl (n : ℕ) (i j : ZMod (2 * n)) :
    ({refl n i, refl n j} : Finset (QuaternionGroup n)).IsMulDivBalanced := by
  classical
  rw [Finset.isMulDivBalanced_iff, mul_pair_refl, div_pair_refl]
  have himg : ({rot n n, rot n (i - j + (n : ZMod (2 * n))),
      rot n (j - i + (n : ZMod (2 * n)))} : Finset (QuaternionGroup n)) =
      ({1, rot n (i - j), rot n (j - i)} : Finset (QuaternionGroup n)).image
        fun g ↦ g * rot n n := by
    ext z
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_image]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨1, Or.inl rfl, one_mul _⟩
      · exact ⟨rot n (i - j), Or.inr (Or.inl rfl), rot_mul_rot n _ _⟩
      · exact ⟨rot n (j - i), Or.inr (Or.inr rfl), rot_mul_rot n _ _⟩
    · rintro ⟨a, rfl | rfl | rfl, rfl⟩
      · exact Or.inl (one_mul _)
      · exact Or.inr (Or.inl (rot_mul_rot n _ _))
      · exact Or.inr (Or.inr (rot_mul_rot n _ _))
  rw [himg, Finset.card_image_of_injective _ (mul_left_injective (rot n n))]

private theorem isMulDivBalanced_of_mem_sizeTwoTypeC {n : ℕ} [NeZero n]
    {S : Finset (QuaternionGroup n)} (hS : S ∈ sizeTwoTypeC n) :
    S.IsMulDivBalanced := by
  rw [sizeTwoTypeC_def, Finset.mem_powersetCard] at hS
  obtain ⟨hsub, hcard⟩ := hS
  obtain ⟨x, y, _, rfl⟩ := Finset.card_eq_two.mp hcard
  obtain ⟨i, rfl⟩ := mem_reflCoset_iff.mp (hsub (Finset.mem_insert_self x {y}))
  obtain ⟨j, rfl⟩ := mem_reflCoset_iff.mp
    (hsub (Finset.mem_insert_of_mem (Finset.mem_singleton_self y)))
  exact isMulDivBalanced_pair_refl n i j

private theorem card_sizeTwoTypeC (n : ℕ) [NeZero n] :
    #(sizeTwoTypeC n) = n * (2 * n - 1) := by
  rw [sizeTwoTypeC_def, Finset.card_powersetCard, card_reflCoset, Nat.choose_two_right]
  have hmul : 2 * n * (2 * n - 1) = 2 * (n * (2 * n - 1)) := by ring
  rw [hmul, Nat.mul_div_cancel_left _ Nat.two_pos]

/-- Section 3, Case 3 (`Main.tex:490`): no pure-reflection pair in $\mathrm{Dic}_{4n}$ is MSTD. -/
theorem familyMulDominantCount_sizeTwoTypeC (n : ℕ) [NeZero n] :
    familyMulDominantCount n 2 (sizeTwoTypeC n) = 0 :=
  (family_counts_of_all_balanced (sizeTwoTypeC n)
    (fun _ hS ↦ (Finset.mem_powersetCard.mp (sizeTwoTypeC_def n ▸ hS)).2)
    (fun _ hS ↦ isMulDivBalanced_of_mem_sizeTwoTypeC hS)).1

/-- Section 3, Case 3 (`Main.tex:490`): no pure-reflection pair in $\mathrm{Dic}_{4n}$ is MDTS. -/
theorem familyDivDominantCount_sizeTwoTypeC (n : ℕ) [NeZero n] :
    familyDivDominantCount n 2 (sizeTwoTypeC n) = 0 :=
  (family_counts_of_all_balanced (sizeTwoTypeC n)
    (fun _ hS ↦ (Finset.mem_powersetCard.mp (sizeTwoTypeC_def n ▸ hS)).2)
    (fun _ hS ↦ isMulDivBalanced_of_mem_sizeTwoTypeC hS)).2.1

/-- Section 3, Case 3 (`Main.tex:490`): all $n(2n - 1)$ pure-reflection pairs in
$\mathrm{Dic}_{4n}$ are balanced. -/
theorem familyMulDivBalancedCount_sizeTwoTypeC (n : ℕ) [NeZero n] :
    familyMulDivBalancedCount n 2 (sizeTwoTypeC n) = n * (2 * n - 1) := by
  rw [(family_counts_of_all_balanced (sizeTwoTypeC n)
    (fun _ hS ↦ (Finset.mem_powersetCard.mp (sizeTwoTypeC_def n ▸ hS)).2)
    (fun _ hS ↦ isMulDivBalanced_of_mem_sizeTwoTypeC hS)).2.2, card_sizeTwoTypeC]

/-! ### 5. Theorem 1.4 (`\label{Theorem1.0}`) and Remark 1.5 -/

private theorem disjoint_sizeTwoTypeAB_sizeTwoTypeC (n : ℕ) [NeZero n] :
    Disjoint (sizeTwoTypeA n ∪ sizeTwoTypeB n) (sizeTwoTypeC n) :=
  Finset.disjoint_union_left.mpr
    ⟨disjoint_sizeTwoTypeA_sizeTwoTypeC n, disjoint_sizeTwoTypeB_sizeTwoTypeC n⟩

private theorem mulDominantCardCount_two_eq_typeB (n : ℕ) [NeZero n] :
    Group.mulDominantCardCount (QuaternionGroup n) 2 =
      familyMulDominantCount n 2 (sizeTwoTypeB n) := by
  rw [mulDominantCardCount_eq_familyMulDominantCount, powersetCard_two_eq_union,
    familyMulDominantCount_union_of_disjoint (disjoint_sizeTwoTypeAB_sizeTwoTypeC n),
    familyMulDominantCount_union_of_disjoint (disjoint_sizeTwoTypeA_sizeTwoTypeB n),
    familyMulDominantCount_sizeTwoTypeA, familyMulDominantCount_sizeTwoTypeC, zero_add, add_zero]

private theorem divDominantCardCount_two_eq_typeB (n : ℕ) [NeZero n] :
    Group.divDominantCardCount (QuaternionGroup n) 2 =
      familyDivDominantCount n 2 (sizeTwoTypeB n) := by
  rw [divDominantCardCount_eq_familyDivDominantCount, powersetCard_two_eq_union,
    familyDivDominantCount_union_of_disjoint (disjoint_sizeTwoTypeAB_sizeTwoTypeC n),
    familyDivDominantCount_union_of_disjoint (disjoint_sizeTwoTypeA_sizeTwoTypeB n),
    familyDivDominantCount_sizeTwoTypeA, familyDivDominantCount_sizeTwoTypeC, zero_add, add_zero]

private theorem mulDivBalancedCardCount_two_eq_sum (n : ℕ) [NeZero n] :
    Group.mulDivBalancedCardCount (QuaternionGroup n) 2 =
      n * (2 * n - 1) + familyMulDivBalancedCount n 2 (sizeTwoTypeB n) + n * (2 * n - 1) := by
  rw [mulDivBalancedCardCount_eq_familyMulDivBalancedCount, powersetCard_two_eq_union,
    familyMulDivBalancedCount_union_of_disjoint (disjoint_sizeTwoTypeAB_sizeTwoTypeC n),
    familyMulDivBalancedCount_union_of_disjoint (disjoint_sizeTwoTypeA_sizeTwoTypeB n),
    familyMulDivBalancedCount_sizeTwoTypeA, familyMulDivBalancedCount_sizeTwoTypeC]

/-- Theorem 1.4 (1) (`\label{Theorem1.0}`, `Main.tex:205-210`): for even $n$,
$\mathrm{S}_{\mathrm{Dic}_{4n}}(2) = 4n(n - 2)$. -/
theorem mulDominantCardCount_two_of_even (n : ℕ) [NeZero n] (hn : Even n) :
    Group.mulDominantCardCount (QuaternionGroup n) 2 = 4 * n * (n - 2) := by
  rw [mulDominantCardCount_two_eq_typeB, familyMulDominantCount_sizeTwoTypeB_of_even n hn]

/-- Theorem 1.4 (1) (`\label{Theorem1.0}`, `Main.tex:205-210`): for even $n$,
$\mathrm{D}_{\mathrm{Dic}_{4n}}(2) = 0$. -/
theorem divDominantCardCount_two_of_even (n : ℕ) [NeZero n] (hn : Even n) :
    Group.divDominantCardCount (QuaternionGroup n) 2 = 0 := by
  rw [divDominantCardCount_two_eq_typeB, familyDivDominantCount_sizeTwoTypeB_of_even n hn]

/-- Theorem 1.4 (1) (`\label{Theorem1.0}`, `Main.tex:205-210`): for even $n$,
$\mathrm{B}_{\mathrm{Dic}_{4n}}(2) = 2n(2n + 3)$. -/
theorem mulDivBalancedCardCount_two_of_even (n : ℕ) [NeZero n] (hn : Even n) :
    Group.mulDivBalancedCardCount (QuaternionGroup n) 2 = 2 * n * (2 * n + 3) := by
  rw [mulDivBalancedCardCount_two_eq_sum, familyMulDivBalancedCount_sizeTwoTypeB_of_even n hn]
  have hpos : 1 ≤ n := NeZero.pos n
  have h1 : n * (2 * n - 1) = 2 * n ^ 2 - n := by
    rw [Nat.mul_sub_left_distrib]
    ring_nf
  have h2 : 8 * n = 4 * (2 * n) := by ring
  have h3 : 2 * n * (2 * n + 3) = 2 * (2 * n ^ 2) + 3 * (2 * n) := by ring
  have hle : n ≤ 2 * n ^ 2 := by nlinarith
  omega

/-- Theorem 1.4 (2) (`\label{Theorem1.0}`, `Main.tex:211-216`): for odd $n$,
$\mathrm{S}_{\mathrm{Dic}_{4n}}(2) = 4n(n - 1)$. -/
theorem mulDominantCardCount_two_of_odd (n : ℕ) (hn : Odd n) :
    Group.mulDominantCardCount (QuaternionGroup n) 2 = 4 * n * (n - 1) := by
  have : NeZero n := ⟨by rcases hn with ⟨k, rfl⟩; omega⟩
  rw [mulDominantCardCount_two_eq_typeB, familyMulDominantCount_sizeTwoTypeB_of_odd n hn]

/-- Theorem 1.4 (2) (`\label{Theorem1.0}`, `Main.tex:211-216`): for odd $n$,
$\mathrm{D}_{\mathrm{Dic}_{4n}}(2) = 0$. -/
theorem divDominantCardCount_two_of_odd (n : ℕ) (hn : Odd n) :
    Group.divDominantCardCount (QuaternionGroup n) 2 = 0 := by
  have : NeZero n := ⟨by rcases hn with ⟨k, rfl⟩; omega⟩
  rw [divDominantCardCount_two_eq_typeB, familyDivDominantCount_sizeTwoTypeB_of_odd n hn]

/-- Theorem 1.4 (2) (`\label{Theorem1.0}`, `Main.tex:211-216`): for odd $n$,
$\mathrm{B}_{\mathrm{Dic}_{4n}}(2) = 2n(2n + 1)$. -/
theorem mulDivBalancedCardCount_two_of_odd (n : ℕ) (hn : Odd n) :
    Group.mulDivBalancedCardCount (QuaternionGroup n) 2 = 2 * n * (2 * n + 1) := by
  have : NeZero n := ⟨by rcases hn with ⟨k, rfl⟩; omega⟩
  rw [mulDivBalancedCardCount_two_eq_sum, familyMulDivBalancedCount_sizeTwoTypeB_of_odd n hn]
  have hpos : 1 ≤ n := NeZero.pos n
  have h1 : n * (2 * n - 1) = 2 * n ^ 2 - n := by
    rw [Nat.mul_sub_left_distrib]
    ring_nf
  have h2 : 4 * n = 2 * (2 * n) := by ring
  have h3 : 2 * n * (2 * n + 1) = 2 * (2 * n ^ 2) + 2 * n := by ring
  have hle : n ≤ 2 * n ^ 2 := by nlinarith
  omega

/-- Remark 1.5 (`Main.tex:219-226`): asymptotically as $n \to \infty$, the number of MSTD subsets
of $\mathrm{Dic}_{4n}$ of size $2$ is asymptotic to the number of balanced subsets of size $2$,
i.e. $\mathrm{S}_{\mathrm{Dic}_{4n}}(2) / \mathrm{B}_{\mathrm{Dic}_{4n}}(2) \to 1$. -/
theorem tendsto_mulDominantCardCount_two_div_balanced :
    Filter.Tendsto
      (fun n ↦ (Group.mulDominantCardCount (QuaternionGroup n) 2 : ℝ) /
        (Group.mulDivBalancedCardCount (QuaternionGroup n) 2 : ℝ))
      Filter.atTop (nhds 1) := by
  let lo : ℕ → ℝ := fun n ↦
    (4 * (n : ℝ) * ((n : ℝ) - 2)) / (2 * (n : ℝ) * (2 * (n : ℝ) + 3))
  let hi : ℕ → ℝ := fun n ↦
    (4 * (n : ℝ) * ((n : ℝ) - 1)) / (2 * (n : ℝ) * (2 * (n : ℝ) + 1))
  have hinv : Filter.Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n : ℝ)) Filter.atTop (nhds 0) :=
    tendsto_one_div_atTop_nhds_zero_nat
  have hlo_lim : Filter.Tendsto lo Filter.atTop (nhds 1) := by
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ (4 * (1 - 2 * ((1 : ℝ) / (n : ℝ)))) /
          (2 * (2 + 3 * ((1 : ℝ) / (n : ℝ)))))
        Filter.atTop (nhds ((4 * (1 - 2 * 0)) / (2 * (2 + 3 * 0)))) :=
      ((tendsto_const_nhds.sub (hinv.const_mul 2)).const_mul 4).div
        ((tendsto_const_nhds.add (hinv.const_mul 3)).const_mul 2) (by norm_num)
    norm_num at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [lo]
    field_simp
  have hhi_lim : Filter.Tendsto hi Filter.atTop (nhds 1) := by
    have hlim : Filter.Tendsto
        (fun n : ℕ ↦ (4 * (1 - 1 * ((1 : ℝ) / (n : ℝ)))) /
          (2 * (2 + 1 * ((1 : ℝ) / (n : ℝ)))))
        Filter.atTop (nhds ((4 * (1 - 1 * 0)) / (2 * (2 + 1 * 0)))) :=
      ((tendsto_const_nhds.sub (hinv.const_mul 1)).const_mul 4).div
        ((tendsto_const_nhds.add (hinv.const_mul 1)).const_mul 2) (by norm_num)
    norm_num at hlim
    refine hlim.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    dsimp only [hi]
    field_simp
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo_lim hhi_lim ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have : NeZero n := ⟨by omega⟩
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [lo]
    rcases Nat.even_or_odd n with heven | hodd
    · rw [mulDominantCardCount_two_of_even n heven, mulDivBalancedCardCount_two_of_even n heven]
      push_cast [Nat.cast_sub (by omega : 2 ≤ n)]
      exact le_rfl
    · rw [mulDominantCardCount_two_of_odd n hodd, mulDivBalancedCardCount_two_of_odd n hodd]
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff :
          (4 * (n : ℝ) * ((n : ℝ) - 1)) * (2 * (n : ℝ) * (2 * (n : ℝ) + 3)) -
          (4 * (n : ℝ) * ((n : ℝ) - 2)) * (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) =
          8 * (n : ℝ) ^ 2 * (4 * (n : ℝ) - 1) := by ring
      have hnonneg : 0 ≤ 8 * (n : ℝ) ^ 2 * (4 * (n : ℝ) - 1) := by nlinarith
      linarith
  · filter_upwards [Filter.eventually_ge_atTop 3] with n hn
    have : NeZero n := ⟨by omega⟩
    have hnR : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    dsimp only [hi]
    rcases Nat.even_or_odd n with heven | hodd
    · rw [mulDominantCardCount_two_of_even n heven, mulDivBalancedCardCount_two_of_even n heven]
      push_cast [Nat.cast_sub (by omega : 2 ≤ n)]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hdiff :
          (4 * (n : ℝ) * ((n : ℝ) - 1)) * (2 * (n : ℝ) * (2 * (n : ℝ) + 3)) -
          (4 * (n : ℝ) * ((n : ℝ) - 2)) * (2 * (n : ℝ) * (2 * (n : ℝ) + 1)) =
          8 * (n : ℝ) ^ 2 * (4 * (n : ℝ) - 1) := by ring
      have hnonneg : 0 ≤ 8 * (n : ℝ) ^ 2 * (4 * (n : ℝ) - 1) := by nlinarith
      linarith
    · rw [mulDominantCardCount_two_of_odd n hodd, mulDivBalancedCardCount_two_of_odd n hodd]
      push_cast [Nat.cast_sub (by omega : 1 ≤ n)]
      exact le_rfl

/-! ### 6. Small-Group Benchmark Verifications (Tables 1 and 2) -/

/-- Table 1 (`Main.tex:145`): $\mathrm{Dic}_8$ has $0$ MSTD subsets of size $2$. -/
theorem mulDominantCardCount_quaternionGroup_two_two :
    Group.mulDominantCardCount (QuaternionGroup 2) 2 = 0 := by
  rw [mulDominantCardCount_two_of_even 2 (by decide)]

/-- Table 1 (`Main.tex:145`): $\mathrm{Dic}_{12}$ has $24$ MSTD subsets of size $2$. -/
theorem mulDominantCardCount_quaternionGroup_three_two :
    Group.mulDominantCardCount (QuaternionGroup 3) 2 = 24 := by
  rw [mulDominantCardCount_two_of_odd 3 (by decide)]

/-- Table 1 (`Main.tex:145`): $\mathrm{Dic}_{16}$ has $32$ MSTD subsets of size $2$. -/
theorem mulDominantCardCount_quaternionGroup_four_two :
    Group.mulDominantCardCount (QuaternionGroup 4) 2 = 32 := by
  rw [mulDominantCardCount_two_of_even 4 (by decide)]

/-- Table 1 (`Main.tex:145`): $\mathrm{Dic}_{20}$ has $80$ MSTD subsets of size $2$. -/
theorem mulDominantCardCount_quaternionGroup_five_two :
    Group.mulDominantCardCount (QuaternionGroup 5) 2 = 80 := by
  rw [mulDominantCardCount_two_of_odd 5 (by decide)]

/-- Table 2 (`Main.tex:166`): $\mathrm{Dic}_8$ has $0$ MDTS subsets of size $2$. -/
theorem divDominantCardCount_quaternionGroup_two_two :
    Group.divDominantCardCount (QuaternionGroup 2) 2 = 0 :=
  divDominantCardCount_two_of_even 2 (by decide)

/-- Table 2 (`Main.tex:166`): $\mathrm{Dic}_{12}$ has $0$ MDTS subsets of size $2$. -/
theorem divDominantCardCount_quaternionGroup_three_two :
    Group.divDominantCardCount (QuaternionGroup 3) 2 = 0 :=
  divDominantCardCount_two_of_odd 3 (by decide)

/-- Table 2 (`Main.tex:166`): $\mathrm{Dic}_{16}$ has $0$ MDTS subsets of size $2$. -/
theorem divDominantCardCount_quaternionGroup_four_two :
    Group.divDominantCardCount (QuaternionGroup 4) 2 = 0 :=
  divDominantCardCount_two_of_even 4 (by decide)

/-- Table 2 (`Main.tex:166`): $\mathrm{Dic}_{20}$ has $0$ MDTS subsets of size $2$. -/
theorem divDominantCardCount_quaternionGroup_five_two :
    Group.divDominantCardCount (QuaternionGroup 5) 2 = 0 :=
  divDominantCardCount_two_of_odd 5 (by decide)

/-- Table 1 (`Main.tex:145`): $D_8$ (`DihedralGroup 4`) has $8$ MSTD subsets of size $2$. -/
theorem mulDominantCardCount_dihedralGroup_four_two :
    Group.mulDominantCardCount (DihedralGroup 4) 2 = 8 := by
  rw [Group.mulDominantCardCount_eq_card_filter]
  decide

/-- Table 1 (`Main.tex:146`): $D_8$ (`DihedralGroup 4`) has $24$ MSTD subsets of size $3$. -/
theorem mulDominantCardCount_dihedralGroup_four_three :
    Group.mulDominantCardCount (DihedralGroup 4) 3 = 24 := by
  rw [Group.mulDominantCardCount_eq_card_filter]
  decide

/-- Table 1 (`Main.tex:147`): $D_8$ (`DihedralGroup 4`) has $32$ MSTD subsets of size $4$. -/
theorem mulDominantCardCount_dihedralGroup_four_four :
    Group.mulDominantCardCount (DihedralGroup 4) 4 = 32 := by
  rw [Group.mulDominantCardCount_eq_card_filter]
  decide

/-- Table 2 (`Main.tex:166`): $D_8$ (`DihedralGroup 4`) has $0$ MDTS subsets of size $2$. -/
theorem divDominantCardCount_dihedralGroup_four_two :
    Group.divDominantCardCount (DihedralGroup 4) 2 = 0 := by
  rw [Group.divDominantCardCount_eq_card_filter]
  decide

/-- Table 2 (`Main.tex:167`): $D_8$ (`DihedralGroup 4`) has $0$ MDTS subsets of size $3$. -/
theorem divDominantCardCount_dihedralGroup_four_three :
    Group.divDominantCardCount (DihedralGroup 4) 3 = 0 := by
  rw [Group.divDominantCardCount_eq_card_filter]
  decide

/-- Table 2 (`Main.tex:168`): $D_8$ (`DihedralGroup 4`) has $8$ MDTS subsets of size $4$. -/
theorem divDominantCardCount_dihedralGroup_four_four :
    Group.divDominantCardCount (DihedralGroup 4) 4 = 8 := by
  rw [Group.divDominantCardCount_eq_card_filter]
  decide

/-- Table 1 (`Main.tex:146`): $\mathrm{Dic}_8$ has $0$ MSTD subsets of size $3$. -/
theorem mulDominantCardCount_quaternionGroup_two_three :
    Group.mulDominantCardCount (QuaternionGroup 2) 3 = 0 := by
  rw [Group.mulDominantCardCount_eq_card_filter]
  decide

/-- Table 1 (`Main.tex:147`): $\mathrm{Dic}_8$ has $16$ MSTD subsets of size $4$. -/
theorem mulDominantCardCount_quaternionGroup_two_four :
    Group.mulDominantCardCount (QuaternionGroup 2) 4 = 16 := by
  rw [Group.mulDominantCardCount_eq_card_filter]
  decide

/-- Table 2 (`Main.tex:167`): $\mathrm{Dic}_8$ has $24$ MDTS subsets of size $3$. -/
theorem divDominantCardCount_quaternionGroup_two_three :
    Group.divDominantCardCount (QuaternionGroup 2) 3 = 24 := by
  rw [Group.divDominantCardCount_eq_card_filter]
  decide

/-- Table 2 (`Main.tex:168`): $\mathrm{Dic}_8$ has $24$ MDTS subsets of size $4$. -/
theorem divDominantCardCount_quaternionGroup_two_four :
    Group.divDominantCardCount (QuaternionGroup 2) 4 = 24 := by
  rw [Group.divDominantCardCount_eq_card_filter]
  decide

end Papers.arxiv_2602_09073
