module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gülnaz Boruzanlı Ekinci, Csilla Bujtás,
   Didem Gözüpek, Aslıhan Gür, "S-packing chromatic critical paths and cycles",
   arXiv:2604.02267, https://arxiv.org/abs/2604.02267. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2604_02267.PathColoring
public import Papers.arxiv_2604_02267.CycleBlocks

import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import PaperLib.Combinatorics.SimpleGraph.GraphBurning

/-!
# Characterization of $\chi_S$-Critical Cycles in Theorem 4.3

Formalization under standard Lean axioms of Theorem 4.3 (`\label{thm-4.3}`) of
*S-packing chromatic critical paths and cycles* (`arXiv:2604.02267`): for every packing sequence
$S \in \mathcal{S}_{1,2,\overline{4},7} \cup \mathcal{S}_{1,3,\overline{4},7} \cup
\mathcal{S}_{1,3,\overline{5},6}$ and $n \ge 3$, the cycle $C_n$ is $\chi_S$-critical if and
only if $8 \nmid n$ and $n \neq 4$.

## Main declarations

* `thm_4_3`: exact characterization
  `(cycleGraph n).IsSPackingCritical S ↔ ¬ (8 ∣ n) ∧ n ≠ 4` for `3 ≤ n` and
  `InS4Bar3 1 2 4 7 S ∨ InS4Bar3 1 3 4 7 S ∨ InS4Bar3 1 3 5 6 S`.

## Source correspondence

Corresponds to Theorem 4.3 (`\label{thm-4.3}`, lines 549–615) in Section 4 of
`S-critical-A.tex` (`arXiv:2604.02267`).
-/

public section

namespace Papers.arxiv_2604_02267

open SimpleGraph

/-! ### 1. Finite-Color and Divisible-by-8 Upper Bound Helpers -/

section DivEightUpper

private lemma fin3_cases (x : Fin 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  have hx := x.isLt
  rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2) with h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Fin.ext h))

private lemma fin4_cases (x : Fin 4) : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 := by
  have hx := x.isLt
  rcases (by omega : x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3) with h | h | h | h
  · exact Or.inl (Fin.ext h)
  · exact Or.inr (Or.inl (Fin.ext h))
  · exact Or.inr (Or.inr (Or.inl (Fin.ext h)))
  · exact Or.inr (Or.inr (Or.inr (Fin.ext h)))

private lemma fin4_eq_zero {x : Fin 4} (h1 : x ≠ 1) (h2 : x ≠ 2) (h3 : x ≠ 3) : x = 0 := by
  rcases fin4_cases x with rfl | rfl | rfl | rfl <;> first | contradiction | rfl

private lemma fin4_eq_one {x : Fin 4} (h0 : x ≠ 0) (h2 : x ≠ 2) (h3 : x ≠ 3) : x = 1 := by
  rcases fin4_cases x with rfl | rfl | rfl | rfl <;> first | contradiction | rfl

private lemma fin4_eq_two {x : Fin 4} (h0 : x ≠ 0) (h1 : x ≠ 1) (h3 : x ≠ 3) : x = 2 := by
  rcases fin4_cases x with rfl | rfl | rfl | rfl <;> first | contradiction | rfl

private lemma fin4_eq_three {x : Fin 4} (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) : x = 3 := by
  rcases fin4_cases x with rfl | rfl | rfl | rfl <;> first | contradiction | rfl

private lemma fin4_absurd {x : Fin 4} (h0 : x ≠ 0) (h1 : x ≠ 1) (h2 : x ≠ 2) (h3 : x ≠ 3) :
    False := by
  rcases fin4_cases x with rfl | rfl | rfl | rfl <;> contradiction

private def block8 : List (Fin 4) := [0, 1, 0, 2, 0, 1, 0, 3]

private def bound8 : Fin 4 → ℕ := ![1, 3, 7, 7]

private lemma isSPackingColorable_cycleGraph_congr {m n k : ℕ} (h : m = n)
    {S : PackingSequence} (hcol : (cycleGraph m).IsSPackingColorable S k) :
    (cycleGraph n).IsSPackingColorable S k := by
  subst h
  exact hcol

private theorem isSPackingColorable_cycleGraph_four_of_eight_dvd {n : ℕ}
    (hdvd : 8 ∣ n) {S : PackingSequence} (h0 : S 0 ≤ 1) (h1 : S 1 ≤ 3)
    (h2 : S 2 ≤ 7) (h3 : S 3 ≤ 7) :
    (cycleGraph n).IsSPackingColorable S 4 := by
  have hb : ∀ c : Fin 4, S c.val ≤ bound8 c := by
    intro c
    rcases fin4_cases c with rfl | rfl | rfl | rfl <;> simpa [bound8]
  obtain ⟨q, rfl⟩ := hdvd
  rcases Nat.eq_zero_or_pos q with rfl | hq1
  · exact isSPackingColorable_iff.mpr ⟨Fin.elim0,
      isSPackingColoring_cycleGraph_iff.mpr fun u ↦ Fin.elim0 u⟩
  · rcases Nat.eq_or_lt_of_le hq1 with rfl | hq2
    · exact isSPackingColorable_iff.mpr ⟨wordColor block8,
        isSPackingColoring_cycleGraph_of_list_le bound8 block8
          (fun c ↦ Or.inl (hb c)) (by decide)⟩
    · let bs : List (List (Fin 4)) := List.replicate q block8
      have hlen : bs.flatten.length = 8 * q := by
        simp [bs, block8, Nat.mul_comm]
      have hbs2 : 2 ≤ bs.length := by
        simp only [bs, List.length_replicate]
        omega
      have hbs_pos : 0 < bs.length := by omega
      have hc : ∀ c : Fin 4,
          (S c.val ≤ bound8 c ∧ ∀ B ∈ bs, bound8 c < B.length) ∨ bs.flatten.count c ≤ 1 := by
        intro c
        refine Or.inl ⟨hb c, fun B hB ↦ ?_⟩
        rw [List.eq_of_mem_replicate hB]
        rcases fin4_cases c with rfl | rfl | rfl | rfl <;> decide
      have hint : ∀ B ∈ bs, BlockInternalOK bound8 B := by
        intro B hB
        rw [List.eq_of_mem_replicate hB]
        decide
      have hpair : ∀ r : Fin bs.length,
          BlockPairOK bound8 bs[r.val]
            (bs[(r.val + 1) % bs.length]'(Nat.mod_lt _ hbs_pos)) := by
        intro r
        simp only [bs, List.getElem_replicate]
        decide
      exact isSPackingColorable_cycleGraph_congr hlen
        (isSPackingColorable_iff.mpr ⟨wordColor bs.flatten,
          isSPackingColoring_cycleGraph_of_blocks bound8 bs hbs2 hc hint hpair⟩)

end DivEightUpper

/-! ### 2. Small Cycle Cases (`n ∈ {4, 5, 6, 7}`) -/

section SmallCycles

private theorem isSPackingColorable_cycleGraph_four_three {S : PackingSequence}
    (h0 : S 0 = 1) :
    (cycleGraph 4).IsSPackingColorable S 3 := by
  let w : List (Fin 3) := [0, 1, 0, 2]
  let b : Fin 3 → ℕ := ![1, 0, 0]
  have hb : ∀ c : Fin 3, S c.val ≤ b c ∨ w.count c ≤ 1 := by
    intro c
    rcases fin3_cases c with rfl | rfl | rfl
    · exact Or.inl (by simp [b, h0])
    · exact Or.inr (by decide)
    · exact Or.inr (by decide)
  exact isSPackingColorable_iff.mpr
    ⟨wordColor w, isSPackingColoring_cycleGraph_of_list_le b w hb (by decide)⟩

private lemma fin_sub_add_sub_val {n : ℕ} {u v : Fin n} (hne : u ≠ v) :
    (u - v).val + (v - u).val = n := by
  have hu := u.isLt
  have hv := v.isLt
  rcases lt_or_gt_of_ne hne with huv | hvu
  · rw [Fin.sub_val_of_le huv.le, Fin.coe_sub_iff_lt.mpr huv]
    omega
  · rw [Fin.sub_val_of_le hvu.le, Fin.coe_sub_iff_lt.mpr hvu]
    omega

private lemma cycleGraph_three_color_zero_disjoint {n : ℕ} [NeZero n] (hn : 5 ≤ n)
    {S : PackingSequence} (h0 : S 0 = 1) {c : Fin n → Fin 3}
    (hc : (cycleGraph n).IsSPackingColoring S c) :
    let A0 : Finset (Fin n) := Finset.univ.filter fun x ↦ c x = 0
    Disjoint A0 (A0.image (· + 1)) ∧ 2 * A0.card ≤ n := by
  intro A0
  have h1val : ((1 : Fin n)).val = 1 := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hdisj : Disjoint A0 (A0.image (· + 1)) := by
    rw [Finset.disjoint_left]
    intro y hy0 hyim
    rw [Finset.mem_image] at hyim
    obtain ⟨x, hx0, rfl⟩ := hyim
    have hcx : c x = 0 := (Finset.mem_filter.mp hx0).2
    have hcy : c (x + 1) = 0 := (Finset.mem_filter.mp hy0).2
    have hne : x ≠ x + 1 := by
      intro h
      have h10 : (1 : Fin n) = 0 := by
        calc (1 : Fin n) = (x + 1) - x := (add_sub_cancel_left x 1).symm
          _ = x - x := by rw [← h]
          _ = 0 := sub_self x
      have hv := congrArg Fin.val h10
      rw [h1val, Fin.val_zero] at hv
      omega
    have hd := isSPackingColoring_cycleGraph_iff.mp hc x (x + 1) hne (by rw [hcx, hcy])
    have hle : min (x - (x + 1)).val ((x + 1) - x).val ≤ ((x + 1) - x).val := min_le_right _ _
    have h1v : ((x + 1) - x).val = 1 := by
      rw [add_sub_cancel_left, h1val]
    rw [hcx, Fin.val_zero, h0] at hd
    omega
  have hle : 2 * A0.card ≤ n := by
    have him : (A0.image (· + 1)).card = A0.card :=
      Finset.card_image_of_injective A0 (add_left_injective 1)
    have huniv : (A0 ∪ A0.image (· + 1)).card ≤ n := by
      calc (A0 ∪ A0.image (· + 1)).card ≤ (Finset.univ : Finset (Fin n)).card :=
            Finset.card_le_univ _
        _ = n := Finset.card_fin n
    rw [Finset.card_union_of_disjoint hdisj, him] at huniv
    omega
  exact ⟨hdisj, hle⟩

private lemma cycleGraph_three_color_two_card_le_one {n : ℕ} (hn : n ≤ 7)
    {S : PackingSequence} (h2 : 4 ≤ S 2) {c : Fin n → Fin 3}
    (hc : (cycleGraph n).IsSPackingColoring S c) :
    (Finset.univ.filter fun x : Fin n ↦ c x = 2).card ≤ 1 := by
  rw [Finset.card_le_one]
  intro u hu v hv
  by_contra hne
  have hcu : c u = 2 := (Finset.mem_filter.mp hu).2
  have hcv : c v = 2 := (Finset.mem_filter.mp hv).2
  have hd := isSPackingColoring_cycleGraph_iff.mp hc u v hne (by rw [hcu, hcv])
  have hsum := fin_sub_add_sub_val hne
  rw [hcu, Fin.val_two] at hd
  omega

private lemma cycleGraph_three_color_one_card_le_two {n : ℕ} [NeZero n] (hn : n ≤ 7)
    {S : PackingSequence} (h1 : 2 ≤ S 1) {c : Fin n → Fin 3}
    (hc : (cycleGraph n).IsSPackingColoring S c) :
    (Finset.univ.filter fun x : Fin n ↦ c x = 1).card ≤ 2 := by
  let A1 : Finset (Fin n) := Finset.univ.filter fun x ↦ c x = 1
  change A1.card ≤ 2
  by_contra! hgt
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < A1.card)
  have hx1 : c x = 1 := (Finset.mem_filter.mp hx).2
  have h1_card : 0 < (A1.erase x).card := by
    rw [Finset.card_erase_of_mem hx]
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp h1_card
  have hxy : x ≠ y := (Finset.mem_erase.mp hy).1.symm
  have hy1 : c y = 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hy).2).2
  have h2_card : 0 < ((A1.erase x).erase y).card := by
    rw [Finset.card_erase_of_mem hy, Finset.card_erase_of_mem hx]
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp h2_card
  have hyz : y ≠ z := (Finset.mem_erase.mp hz).1.symm
  have hz' := (Finset.mem_erase.mp hz).2
  have hxz : x ≠ z := (Finset.mem_erase.mp hz').1.symm
  have hz1 : c z = 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hz').2).2
  have H := isSPackingColoring_cycleGraph_iff.mp hc
  have hdxy := H x y hxy (by rw [hx1, hy1])
  have hdxz := H x z hxz (by rw [hx1, hz1])
  have hdyz := H y z hyz (by rw [hy1, hz1])
  rw [hx1, Fin.val_one] at hdxy hdxz
  rw [hy1, Fin.val_one] at hdyz
  have hsxy := fin_sub_add_sub_val hxy
  have hsxz := fin_sub_add_sub_val hxz
  have hsyz := fin_sub_add_sub_val hyz
  have hyx_eq : (y - x).val = 3 ∨ (y - x).val = 4 := by omega
  have hzx_eq : (z - x).val = 3 ∨ (z - x).val = 4 := by omega
  have hyzx : y - x ≠ z - x := fun h ↦ hyz (by
    calc y = x + (y - x) := (add_sub_cancel x y).symm
      _ = x + (z - x) := by rw [h]
      _ = z := add_sub_cancel x z)
  have hyzx_val : (y - x).val ≠ (z - x).val := fun h ↦ hyzx (Fin.ext h)
  have hn7 : n = 7 := by omega
  subst hn7
  have h43 : (4 : Fin 7) - 3 = 1 := rfl
  have h1val : ((1 : Fin 7)).val = 1 := rfl
  rcases hyx_eq with hy3 | hy4 <;> rcases hzx_eq with hz3 | hz4
  · exact absurd (hy3.trans hz3.symm) hyzx_val
  · have hy_sub : y - x = 3 := Fin.ext (by simpa using hy3)
    have hz_sub : z - x = 4 := Fin.ext (by simpa using hz4)
    have hzy : z - y = 1 := by
      calc z - y = (x + (z - x)) - (x + (y - x)) := by
            rw [add_sub_cancel, add_sub_cancel]
        _ = (x + 4) - (x + 3) := by rw [hy_sub, hz_sub]
        _ = 4 - 3 := add_sub_add_left_eq_sub 4 3 x
        _ = 1 := h43
    have hzy_val : (z - y).val = 1 := by rw [hzy, h1val]
    omega
  · have hy_sub : y - x = 4 := Fin.ext (by simpa using hy4)
    have hz_sub : z - x = 3 := Fin.ext (by simpa using hz3)
    have hyz1 : y - z = 1 := by
      calc y - z = (x + (y - x)) - (x + (z - x)) := by
            rw [add_sub_cancel, add_sub_cancel]
        _ = (x + 4) - (x + 3) := by rw [hy_sub, hz_sub]
        _ = 4 - 3 := add_sub_add_left_eq_sub 4 3 x
        _ = 1 := h43
    have hyz_val : (y - z).val = 1 := by rw [hyz1, h1val]
    omega
  · exact absurd (hy4.trans hz4.symm) hyzx_val

private lemma cycleGraph_three_color_card_sum {n : ℕ} (c : Fin n → Fin 3) :
    n ≤ (Finset.univ.filter fun x : Fin n ↦ c x = 0).card +
      (Finset.univ.filter fun x : Fin n ↦ c x = 1).card +
      (Finset.univ.filter fun x : Fin n ↦ c x = 2).card := by
  let A0 := Finset.univ.filter fun x : Fin n ↦ c x = 0
  let A1 := Finset.univ.filter fun x : Fin n ↦ c x = 1
  let A2 := Finset.univ.filter fun x : Fin n ↦ c x = 2
  have hcov : (Finset.univ : Finset (Fin n)) ⊆ A0 ∪ A1 ∪ A2 := by
    intro x _
    simp only [A0, A1, A2, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    rcases fin3_cases (c x) with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  calc n = (Finset.univ : Finset (Fin n)).card := (Finset.card_fin n).symm
    _ ≤ (A0 ∪ A1 ∪ A2).card := Finset.card_le_card hcov
    _ ≤ (A0 ∪ A1).card + A2.card := Finset.card_union_le _ _
    _ ≤ A0.card + A1.card + A2.card := Nat.add_le_add_right (Finset.card_union_le _ _) _

private theorem not_isSPackingColorable_cycleGraph_five_three {S : PackingSequence}
    (h0 : S 0 = 1) (h1 : 2 ≤ S 1) (h2 : 4 ≤ S 2) :
    ¬ (cycleGraph 5).IsSPackingColorable S 3 := by
  rw [isSPackingColorable_iff]
  rintro ⟨c, hc⟩
  have hA0 := (cycleGraph_three_color_zero_disjoint (by decide) h0 hc).2
  have hA1 : (Finset.univ.filter fun x : Fin 5 ↦ c x = 1).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro u hu v hv
    by_contra hne
    have hcu : c u = 1 := (Finset.mem_filter.mp hu).2
    have hcv : c v = 1 := (Finset.mem_filter.mp hv).2
    have hd := isSPackingColoring_cycleGraph_iff.mp hc u v hne (by rw [hcu, hcv])
    have hsum := fin_sub_add_sub_val hne
    rw [hcu, Fin.val_one] at hd
    omega
  have hA2 := cycleGraph_three_color_two_card_le_one (by decide) h2 hc
  have hsum := cycleGraph_three_color_card_sum c
  omega

private theorem not_isSPackingColorable_cycleGraph_six_three {S : PackingSequence}
    (h0 : S 0 = 1) (h1 : 2 ≤ S 1) (h2 : 4 ≤ S 2) :
    ¬ (cycleGraph 6).IsSPackingColorable S 3 := by
  rw [isSPackingColorable_iff]
  rintro ⟨c, hc⟩
  let A0 : Finset (Fin 6) := Finset.univ.filter fun x ↦ c x = 0
  let A1 : Finset (Fin 6) := Finset.univ.filter fun x ↦ c x = 1
  let A2 : Finset (Fin 6) := Finset.univ.filter fun x ↦ c x = 2
  obtain ⟨hdisj, hA0⟩ := cycleGraph_three_color_zero_disjoint (by decide) h0 hc
  change Disjoint A0 (A0.image (· + 1)) at hdisj
  change 2 * A0.card ≤ 6 at hA0
  have hA1 : A1.card ≤ 2 := cycleGraph_three_color_one_card_le_two (by decide) h1 hc
  have hA2 : A2.card ≤ 1 := cycleGraph_three_color_two_card_le_one (by decide) h2 hc
  have hsum : 6 ≤ A0.card + A1.card + A2.card := cycleGraph_three_color_card_sum c
  have hA0_eq : A0.card = 3 := by omega
  have hA1_eq : A1.card = 2 := by omega
  have huniv : A0 ∪ A0.image (· + 1) = Finset.univ := by
    refine Finset.eq_of_subset_of_card_le (Finset.subset_univ _) ?_
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective A0 (add_left_injective 1), hA0_eq]
    decide
  obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < A1.card)
  have hy1 : c y = 1 := (Finset.mem_filter.mp hy).2
  have hz_pos : 0 < (A1.erase y).card := by
    rw [Finset.card_erase_of_mem hy]
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hz_pos
  have hyz : y ≠ z := (Finset.mem_erase.mp hz).1.symm
  have hz1 : c z = 1 := (Finset.mem_filter.mp (Finset.mem_erase.mp hz).2).2
  have hd := isSPackingColoring_cycleGraph_iff.mp hc y z hyz (by rw [hy1, hz1])
  rw [hy1, Fin.val_one] at hd
  have hsum_yz := fin_sub_add_sub_val hyz
  have hzy_val : (z - y).val = 3 := by omega
  have hzy_sub : z - y = 3 := Fin.ext (by simpa using hzy_val)
  have hzy : z = y + 3 := by rw [← hzy_sub, add_sub_cancel]
  have hy_mem : y ∈ A0 ∪ A0.image (· + 1) := huniv ▸ Finset.mem_univ y
  have hy_not_A0 : y ∉ A0 := by
    intro hmem
    have hy0 : c y = 0 := (Finset.mem_filter.mp hmem).2
    exact absurd (hy0.symm.trans hy1) (by decide)
  have hy_im : y ∈ A0.image (· + 1) := (Finset.mem_union.mp hy_mem).resolve_left hy_not_A0
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy_im
  have hstep2 : ∀ w : Fin 6, w ∈ A0 → w + 2 ∈ A0 := by
    intro w hw
    have hw1_not_A0 : w + 1 ∉ A0 :=
      Finset.disjoint_right.mp hdisj (Finset.mem_image_of_mem (· + 1) hw)
    have hw2_not_im : w + 2 ∉ A0.image (· + 1) := by
      intro him
      obtain ⟨w', hw', hww⟩ := Finset.mem_image.mp him
      have h2eq : (2 : Fin 6) = 1 + 1 := by decide
      have heq : w' = w + 1 := by
        calc w' = (w' + 1) - 1 := (add_sub_cancel_right w' 1).symm
          _ = (w + 2) - 1 := by rw [hww]
          _ = ((w + 1) + 1) - 1 := by rw [h2eq, add_assoc]
          _ = w + 1 := add_sub_cancel_right (w + 1) 1
      exact hw1_not_A0 (heq ▸ hw')
    have hw2_mem : w + 2 ∈ A0 ∪ A0.image (· + 1) := huniv ▸ Finset.mem_univ (w + 2)
    exact (Finset.mem_union.mp hw2_mem).resolve_right hw2_not_im
  have hx4 : x + 4 ∈ A0 := by
    have h1' := hstep2 x hx
    have h2' := hstep2 (x + 2) h1'
    have h4eq : (4 : Fin 6) = 2 + 2 := by decide
    rwa [add_assoc, ← h4eq] at h2'
  have h13 : (1 : Fin 6) + 3 = 4 := by decide
  have hz_eq : z = x + 4 := by rw [hzy, add_assoc, h13]
  have hz0 : c z = 0 := by
    rw [hz_eq]
    exact (Finset.mem_filter.mp hx4).2
  exact absurd (hz0.symm.trans hz1) (by decide)

private theorem not_isSPackingColorable_cycleGraph_seven_three {S : PackingSequence}
    (h0 : S 0 = 1) (h1 : 2 ≤ S 1) (h2 : 4 ≤ S 2) :
    ¬ (cycleGraph 7).IsSPackingColorable S 3 := by
  rw [isSPackingColorable_iff]
  rintro ⟨c, hc⟩
  have hA0 := (cycleGraph_three_color_zero_disjoint (by decide) h0 hc).2
  have hA1 := cycleGraph_three_color_one_card_le_two (by decide) h1 hc
  have hA2 := cycleGraph_three_color_two_card_le_one (by decide) h2 hc
  have hsum := cycleGraph_three_color_card_sum c
  omega

end SmallCycles

/-! ### 3. Main Contradiction for `n ≥ 9` and `¬ (8 ∣ n)` -/

section LargeCycles

private def shift {n : ℕ} [NeZero n] (u : Fin n) (d : ℕ) : Fin n :=
  u + Fin.ofNat n d

private lemma shift_zero {n : ℕ} [NeZero n] (u : Fin n) : shift u 0 = u := by
  apply Fin.ext
  simp [shift]

private lemma shift_add {n : ℕ} [NeZero n] (u : Fin n) (a b : ℕ) :
    shift (shift u a) b = shift u (a + b) := by
  apply Fin.ext
  simp [shift, Fin.val_add, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private lemma shift_succ {n : ℕ} [NeZero n] (u : Fin n) (d : ℕ) :
    shift u d + 1 = shift u (d + 1) := by
  apply Fin.ext
  simp [shift, Fin.val_add, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private lemma shift_add_two {n : ℕ} [NeZero n] (u : Fin n) (d : ℕ) :
    shift u d + 2 = shift u (d + 2) := by
  apply Fin.ext
  simp [shift, Fin.val_add, Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_assoc]

private lemma cycleGraph_four_offset_ne {n : ℕ} [NeZero n] (hn : 9 ≤ n) {S : PackingSequence}
    {c : Fin n → Fin 4} (hc : (cycleGraph n).IsSPackingColoring S c)
    (u : Fin n) (d : ℕ) (hd1 : 1 ≤ d) (hd7 : d ≤ 7) (k : Fin 4)
    (hk : d ≤ S k.val) (hcu : c u = k) :
    c (shift u d) ≠ k := by
  intro hcd
  have hd_val : (Fin.ofNat n d).val = d := by
    rw [Fin.val_ofNat]
    exact Nat.mod_eq_of_lt (by omega)
  have hne : u ≠ shift u d := by
    intro heq
    have hd0 : Fin.ofNat n d = 0 := by
      calc Fin.ofNat n d = shift u d - u := (add_sub_cancel_left u _).symm
        _ = u - u := by rw [← heq]
        _ = 0 := sub_self u
    have hv := congrArg Fin.val hd0
    rw [hd_val, Fin.val_zero] at hv
    omega
  have hdist := isSPackingColoring_cycleGraph_iff.mp hc u (shift u d) hne
    (hcu.trans hcd.symm)
  have hle : min (u - shift u d).val (shift u d - u).val ≤ d := by
    calc min (u - shift u d).val (shift u d - u).val
        ≤ (shift u d - u).val := min_le_right _ _
      _ = (Fin.ofNat n d).val := by rw [shift, add_sub_cancel_left]
      _ = d := hd_val
  rw [hcu] at hdist
  omega

private lemma cycleGraph_four_shift_ne {n : ℕ} [NeZero n] (hn : 9 ≤ n) {S : PackingSequence}
    {c : Fin n → Fin 4} (hc : (cycleGraph n).IsSPackingColoring S c)
    (u : Fin n) (a b : ℕ) (hab : a < b) (h7 : b - a ≤ 7) (k : Fin 4)
    (hk : b - a ≤ S k.val) (hca : c (shift u a) = k) :
    c (shift u b) ≠ k := by
  have heq : shift u b = shift (shift u a) (b - a) := by
    rw [shift_add, Nat.add_sub_cancel' hab.le]
  rw [heq]
  exact cycleGraph_four_offset_ne hn hc (shift u a) (b - a) (by omega) h7 k hk hca

private lemma cycleGraph_four_shift_ne_symm {n : ℕ} [NeZero n] (hn : 9 ≤ n) {S : PackingSequence}
    {c : Fin n → Fin 4} (hc : (cycleGraph n).IsSPackingColoring S c)
    (u : Fin n) (a b : ℕ) (hba : b < a) (h7 : a - b ≤ 7) (k : Fin 4)
    (hk : a - b ≤ S k.val) (hca : c (shift u a) = k) :
    c (shift u b) ≠ k :=
  fun hcb ↦ cycleGraph_four_shift_ne hn hc u b a hba h7 k hk hcb hca

private def zeroCount {n : ℕ} (c : Fin n → Fin 4) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ c v = 0).card

private def reflectAt {n : ℕ} (u : Fin n) (c : Fin n → Fin 4) : Fin n → Fin 4 :=
  fun x ↦ c (u - x)

private lemma reflectAt_apply {n : ℕ} (u : Fin n) (c : Fin n → Fin 4) (x : Fin n) :
    reflectAt u c x = c (u - x) := rfl

private lemma reflectAt_shift {n : ℕ} [NeZero n] (u : Fin n) (c : Fin n → Fin 4)
    (a b : ℕ) (hba : b ≤ a) :
    reflectAt (shift u a) c (shift 0 b) = c (shift u (a - b)) := by
  rw [reflectAt_apply, shift, shift, shift, zero_add]
  congr 1
  have hof : Fin.ofNat n a = Fin.ofNat n (a - b) + Fin.ofNat n b := by
    apply Fin.ext
    rw [Fin.val_add, Fin.val_ofNat, Fin.val_ofNat, Fin.val_ofNat, Nat.add_mod_mod,
      Nat.mod_add_mod, Nat.sub_add_cancel hba]
  rw [hof, ← add_assoc, add_sub_cancel_right]

private lemma isSPackingColoring_cycleGraph_reflectAt {n : ℕ} [NeZero n] (u : Fin n)
    {S : PackingSequence} {c : Fin n → Fin 4} (hc : (cycleGraph n).IsSPackingColoring S c) :
    (cycleGraph n).IsSPackingColoring S (reflectAt u c) := by
  rw [isSPackingColoring_cycleGraph_iff]
  intro x y hne heq
  have hne' : u - x ≠ u - y := fun h ↦ hne (sub_right_injective h)
  have hdist := isSPackingColoring_cycleGraph_iff.mp hc (u - x) (u - y) hne' heq
  have h1 : (u - x) - (u - y) = y - x := sub_sub_sub_cancel_left x y u
  have h2 : (u - y) - (u - x) = x - y := sub_sub_sub_cancel_left y x u
  simp only [reflectAt_apply] at hdist ⊢
  rw [h1, h2, min_comm] at hdist
  exact hdist

private lemma zeroCount_reflectAt {n : ℕ} [NeZero n] (u : Fin n) (c : Fin n → Fin 4) :
    zeroCount (reflectAt u c) = zeroCount c := by
  refine Finset.card_bij (fun x _ ↦ u - x) (fun x hx ↦ ?_)
    (fun _ _ _ _ h ↦ sub_right_injective h) (fun y hy ↦ ⟨u - y, ?_, sub_sub_cancel u y⟩)
  · rw [Finset.mem_filter] at hx ⊢
    exact ⟨Finset.mem_univ _, hx.2⟩
  · rw [Finset.mem_filter] at hy ⊢
    refine ⟨Finset.mem_univ _, ?_⟩
    rw [reflectAt_apply, sub_sub_cancel]
    exact hy.2

private lemma exists_zero_of_three_consecutive {n : ℕ} [NeZero n] (hn : 9 ≤ n)
    {S : PackingSequence} (h0 : S 0 = 1) {c : Fin n → Fin 4}
    (hc : (cycleGraph n).IsSPackingColoring S c)
    (hmax : ∀ c' : Fin n → Fin 4,
      (cycleGraph n).IsSPackingColoring S c' → zeroCount c' ≤ zeroCount c)
    (u : Fin n) :
    c u = 0 ∨ c (u + 1) = 0 ∨ c (u + 2) = 0 := by
  by_contra! hnz
  obtain ⟨hu0, hu1, hu2⟩ := hnz
  let c' : Fin n → Fin 4 := fun x ↦ if x = u + 1 then 0 else c x
  have h1val : ((1 : Fin n)).val = 1 := by
    simp [Nat.mod_eq_of_lt (by omega : 1 < n)]
  have hstep1 : ∀ y : Fin n, y ≠ u + 1 → c y = 0 →
      1 < min ((u + 1) - y).val (y - (u + 1)).val := by
    intro y hy_ne hy0
    by_contra! hle
    have hne1 : (y - (u + 1)).val ≠ 0 := by
      intro h0v
      exact hy_ne (sub_eq_zero.mp (Fin.ext (by simpa using h0v)))
    have hne2 : ((u + 1) - y).val ≠ 0 := by
      intro h0v
      exact hy_ne (sub_eq_zero.mp (Fin.ext (by simpa using h0v))).symm
    rcases min_le_iff.mp hle with h1 | h1
    · have hval : ((u + 1) - y).val = 1 := by omega
      have hfin : (u + 1) - y = 1 := Fin.ext (hval.trans h1val.symm)
      have hyu : y = u := by
        calc y = (u + 1) - ((u + 1) - y) := (sub_sub_cancel (u + 1) y).symm
          _ = (u + 1) - 1 := by rw [hfin]
          _ = u := add_sub_cancel_right u 1
      exact hu0 (hyu ▸ hy0)
    · have hval : (y - (u + 1)).val = 1 := by omega
      have hfin : y - (u + 1) = 1 := Fin.ext (hval.trans h1val.symm)
      have h2eq : (2 : Fin n) = 1 + 1 := by
        apply Fin.ext
        simp [Fin.val_add, Nat.mod_eq_of_lt (by omega : 1 < n),
          Nat.mod_eq_of_lt (by omega : 2 < n)]
      have hyu2 : y = u + 2 := by
        calc y = (u + 1) + (y - (u + 1)) := (add_sub_cancel (u + 1) y).symm
          _ = (u + 1) + 1 := by rw [hfin]
          _ = u + (1 + 1) := add_assoc u 1 1
          _ = u + 2 := by rw [← h2eq]
      exact hu2 (hyu2 ▸ hy0)
  have hc' : (cycleGraph n).IsSPackingColoring S c' := by
    rw [isSPackingColoring_cycleGraph_iff]
    intro x y hne heq
    by_cases hx : x = u + 1
    · subst hx
      have hy_ne : y ≠ u + 1 := hne.symm
      have hcx' : c' (u + 1) = 0 := by simp [c']
      have hcy' : c' y = c y := by simp [c', hy_ne]
      have hcy0 : c y = 0 := hcy' ▸ heq.symm.trans hcx'
      rw [hcx', Fin.val_zero, h0]
      exact hstep1 y hy_ne hcy0
    · by_cases hy : y = u + 1
      · subst hy
        have hcx' : c' x = c x := by simp [c', hx]
        have hcy' : c' (u + 1) = 0 := by simp [c']
        have hcx0 : c x = 0 := hcx' ▸ heq.trans hcy'
        rw [hcx', hcx0, Fin.val_zero, h0, min_comm]
        exact hstep1 x hx hcx0
      · have hcx' : c' x = c x := by simp [c', hx]
        have hcy' : c' y = c y := by simp [c', hy]
        rw [hcx', hcy'] at heq
        rw [hcx']
        exact isSPackingColoring_cycleGraph_iff.mp hc x y hne heq
  have hlt_cnt : zeroCount c < zeroCount c' := by
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.mpr ⟨u + 1, ?_, ?_⟩)
    · intro x hx
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
      have hne : x ≠ u + 1 := fun h ↦ hu1 (h ▸ hx)
      simpa [c', hne] using hx
    · simp [c']
    · simp [hu1]
  have hle_cnt := hmax c' hc'
  omega

private def seq123 : PackingSequence where
  seq := fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 3
  pos i := by split_ifs <;> omega
  mono a b hab := by dsimp only; split_ifs <;> omega

private lemma seq123_zero : seq123 0 = 1 := rfl
private lemma seq123_one : seq123 1 = 2 := rfl
private lemma seq123_two : seq123 2 = 3 := rfl
private lemma seq123_apply (i : ℕ) :
    seq123 i = if i = 0 then 1 else if i = 1 then 2 else 3 := rfl

private lemma exists_two_consecutive_ne_zero {n : ℕ} [NeZero n] (hn : 9 ≤ n)
    (hndvd : ¬ (8 ∣ n)) {S : PackingSequence} (h0 : S 0 = 1) (h1 : 2 ≤ S 1)
    (h2 : 4 ≤ S 2) (h3 : 6 ≤ S 3) {c : Fin n → Fin 4}
    (hc : (cycleGraph n).IsSPackingColoring S c) :
    ∃ u : Fin n, c u ≠ 0 ∧ c (u + 1) ≠ 0 := by
  by_contra! halt
  have hadj : ∀ u : Fin n, c u = 0 → c (u + 1) ≠ 0 := by
    intro u hu0 hu1
    have hne : c (shift u 1) ≠ 0 :=
      cycleGraph_four_offset_ne hn hc u 1 le_rfl (by decide) 0 (by simp; omega) hu0
    have hs1 : shift u 1 = u + 1 := rfl
    exact hne (hs1 ▸ hu1)
  have hiff : ∀ u : Fin n, c (u + 1) = 0 ↔ c u ≠ 0 :=
    fun u ↦ ⟨fun hu1 hu0 ↦ hadj u hu0 hu1, fun hnz ↦ halt u hnz⟩
  have hpar : ∀ k : ℕ, c (Fin.ofNat n k) = 0 ↔ (c 0 = 0 ↔ k % 2 = 0) := by
    intro k
    induction k with
    | zero =>
      have h0eq : Fin.ofNat n 0 = 0 := rfl
      rw [h0eq]
      simp
    | succ k ih =>
      have hsk : Fin.ofNat n (k + 1) = Fin.ofNat n k + 1 := by
        apply Fin.ext
        simp [Fin.val_add, Nat.add_mod]
      rw [hsk, hiff (Fin.ofNat n k), ne_eq, ih]
      omega
  have hn_even : n % 2 = 0 := by
    have h := hpar n
    have hneq : Fin.ofNat n n = 0 := Fin.ext (Nat.mod_self n)
    rw [hneq] at h
    by_cases hc0 : c 0 = 0
    · exact (h.mp hc0).mp hc0
    · by_contra hodd
      have hiff0 : c 0 = 0 ↔ n % 2 = 0 :=
        ⟨fun h0' ↦ absurd h0' hc0, fun hev ↦ absurd hev hodd⟩
      exact hc0 (h.mpr hiff0)
  let m : ℕ := n / 2
  have hm5 : 5 ≤ m := by omega
  have hnm : n = 2 * m := by omega
  let offset : ℕ := if c 0 = 0 then 1 else 0
  have hoff_le : offset ≤ 1 := by
    dsimp only [offset]
    split_ifs <;> omega
  let v : Fin m → Fin n := fun j ↦ ⟨2 * j.val + offset, by have hj := j.isLt; omega⟩
  have hv_nz : ∀ j : Fin m, c (v j) ≠ 0 := by
    intro j
    have hj := j.isLt
    have hv_cast : v j = Fin.ofNat n (2 * j.val + offset) := by
      apply Fin.ext
      rw [Fin.val_ofNat]
      exact (Nat.mod_eq_of_lt (by omega)).symm
    rw [hv_cast, ne_eq, hpar (2 * j.val + offset)]
    dsimp only [offset]
    split_ifs with hc0
    · intro hiff_mod
      have hmod : (2 * j.val + 1) % 2 = 0 := hiff_mod.mp hc0
      omega
    · intro hiff_mod
      exact hc0 (hiff_mod.mpr (by omega))
  let c' : Fin m → Fin 3 := fun j ↦ ⟨(c (v j)).val - 1, by
    have hlt := (c (v j)).isLt
    have hnz : (c (v j)).val ≠ 0 := fun h ↦ hv_nz j (Fin.ext h)
    omega⟩
  have hc' : (cycleGraph m).IsSPackingColoring seq123 c' := by
    rw [isSPackingColoring_cycleGraph_lt_iff]
    intro j₁ j₂ hj heq
    have hlt_j : j₁.val < j₂.val := hj
    have hv_lt : v j₁ < v j₂ := by
      rw [Fin.lt_def]
      change 2 * j₁.val + offset < 2 * j₂.val + offset
      omega
    have hcv_eq : c (v j₁) = c (v j₂) := by
      have h1_nz : (c (v j₁)).val ≠ 0 := fun h ↦ hv_nz j₁ (Fin.ext h)
      have h2_nz : (c (v j₂)).val ≠ 0 := fun h ↦ hv_nz j₂ (Fin.ext h)
      have hv_sub : (c (v j₁)).val - 1 = (c (v j₂)).val - 1 := congrArg Fin.val heq
      exact Fin.ext (by omega)
    have hdist := isSPackingColoring_cycleGraph_lt_iff.mp hc (v j₁) (v j₂) hv_lt hcv_eq
    have hd1 : (v j₂).val - (v j₁).val = 2 * (j₂.val - j₁.val) := by
      change (2 * j₂.val + offset) - (2 * j₁.val + offset) = 2 * (j₂.val - j₁.val)
      omega
    rw [hd1] at hdist
    have hd2 : n - 2 * (j₂.val - j₁.val) = 2 * (m - (j₂.val - j₁.val)) := by omega
    rw [hd2] at hdist
    have hval_lt := (c (v j₁)).isLt
    have hval_nz : (c (v j₁)).val ≠ 0 := fun h ↦ hv_nz j₁ (Fin.ext h)
    have hcases : (c (v j₁)).val = 1 ∨ (c (v j₁)).val = 2 ∨ (c (v j₁)).val = 3 := by omega
    rcases hcases with hval | hval | hval
    · have hc'1 : (c' j₁).val = 0 := by simp [c', hval]
      rw [hc'1, seq123_zero]
      rw [hval] at hdist
      omega
    · have hc'1 : (c' j₁).val = 1 := by simp [c', hval]
      rw [hc'1, seq123_one]
      rw [hval] at hdist
      omega
    · have hc'1 : (c' j₁).val = 2 := by simp [c', hval]
      rw [hc'1, seq123_two]
      rw [hval] at hdist
      omega
  have hS'_bar : InS3Bar2 1 2 3 seq123 := by
    rw [inS3Bar2_iff]
    simp [seq123_apply]
  have hS'_class : InSClass 3 seq123 :=
    (inSClass_three_iff_inS3_or_inS3Bar2 seq123).mpr (Or.inr hS'_bar)
  have hpath_eq : (pathGraph m).spackingChromaticNumber seq123 = 3 :=
    thm_path_of_le (k := 3) (by decide) (by omega) hS'_class
  have hcyc_le : (cycleGraph m).spackingChromaticNumber seq123 ≤ 3 :=
    spackingChromaticNumber_le_of_isSPackingColorable (isSPackingColorable_iff.mpr ⟨c', hc'⟩)
  have hnot_crit : ¬ (cycleGraph m).IsSPackingCritical seq123 := by
    rw [isSPackingCritical_cycleGraph_iff (by omega) seq123, hpath_eq]
    exact not_lt_of_ge hcyc_le
  have hdvd4 : 4 ∣ m := by
    by_contra hndvd4
    exact hnot_crit ((thm1_iii (by omega) hS'_bar).mpr hndvd4)
  obtain ⟨q, hq⟩ := hdvd4
  exact hndvd ⟨q, by omega⟩

private lemma claim3_not_one_two {n : ℕ} [NeZero n] (hn : 9 ≤ n) {S : PackingSequence}
    (h0 : S 0 = 1) (h1 : 2 ≤ S 1) (h2 : 4 ≤ S 2) (h3 : 6 ≤ S 3)
    (hbranch : 7 ≤ S 3 ∨ (3 ≤ S 1 ∧ 5 ≤ S 2))
    {c : Fin n → Fin 4} (hc : (cycleGraph n).IsSPackingColoring S c)
    (w : Fin n) (hw1 : c (shift w 1) = 0) (hw2 : c (shift w 2) = 1)
    (hw3 : c (shift w 3) = 2) (hw4 : c (shift w 4) = 0) :
    False := by
  have hw0 : c (shift w 0) = 3 := fin4_eq_three
    (cycleGraph_four_shift_ne_symm hn hc w 1 0 (by decide) (by decide) 0 (by simp; omega) hw1)
    (cycleGraph_four_shift_ne_symm hn hc w 2 0 (by decide) (by decide) 1 (by simp; omega) hw2)
    (cycleGraph_four_shift_ne_symm hn hc w 3 0 (by decide) (by decide) 2 (by simp; omega) hw3)
  have hw5 : c (shift w 5) = 1 := fin4_eq_one
    (cycleGraph_four_shift_ne hn hc w 4 5 (by decide) (by decide) 0 (by simp; omega) hw4)
    (cycleGraph_four_shift_ne hn hc w 3 5 (by decide) (by decide) 2 (by simp; omega) hw3)
    (cycleGraph_four_shift_ne hn hc w 0 5 (by decide) (by decide) 3 (by simp; omega) hw0)
  rcases hbranch with h3_7 | ⟨h1_3, _⟩
  · have hw6 : c (shift w 6) = 0 := fin4_eq_zero
      (cycleGraph_four_shift_ne hn hc w 5 6 (by decide) (by decide) 1 (by simp; omega) hw5)
      (cycleGraph_four_shift_ne hn hc w 3 6 (by decide) (by decide) 2 (by simp; omega) hw3)
      (cycleGraph_four_shift_ne hn hc w 0 6 (by decide) (by decide) 3 (by simp; omega) hw0)
    exact fin4_absurd
      (cycleGraph_four_shift_ne hn hc w 6 7 (by decide) (by decide) 0 (by simp; omega) hw6)
      (cycleGraph_four_shift_ne hn hc w 5 7 (by decide) (by decide) 1 (by simp; omega) hw5)
      (cycleGraph_four_shift_ne hn hc w 3 7 (by decide) (by decide) 2 (by simp; omega) hw3)
      (cycleGraph_four_shift_ne hn hc w 0 7 (by decide) (by decide) 3 (by simp; omega) hw0)
  · exact cycleGraph_four_shift_ne hn hc w 2 5 (by decide) (by decide) 1
      (by simp; omega) hw2 hw5

private lemma claim4_not_three_one {n : ℕ} [NeZero n] (hn : 9 ≤ n) {S : PackingSequence}
    (h0 : S 0 = 1) (h1 : 2 ≤ S 1) (h2 : 4 ≤ S 2) (h3 : 6 ≤ S 3)
    (hbranch : 7 ≤ S 3 ∨ (3 ≤ S 1 ∧ 5 ≤ S 2))
    {c : Fin n → Fin 4} (hc : (cycleGraph n).IsSPackingColoring S c)
    (hmax : ∀ c' : Fin n → Fin 4,
      (cycleGraph n).IsSPackingColoring S c' → zeroCount c' ≤ zeroCount c)
    (w : Fin n) (hw1 : c (shift w 1) = 0) (hw2 : c (shift w 2) = 3)
    (hw3 : c (shift w 3) = 1) (hw4 : c (shift w 4) = 0) :
    False := by
  have hw5 : c (shift w 5) = 2 := fin4_eq_two
    (cycleGraph_four_shift_ne hn hc w 4 5 (by decide) (by decide) 0 (by simp; omega) hw4)
    (cycleGraph_four_shift_ne hn hc w 3 5 (by decide) (by decide) 1 (by simp; omega) hw3)
    (cycleGraph_four_shift_ne hn hc w 2 5 (by decide) (by decide) 3 (by simp; omega) hw2)
  rcases hbranch with h3_7 | ⟨h1_3, h2_5⟩
  · have hw6_ne1 : c (shift w 6) ≠ 1 := by
      intro hw6
      have hw7 : c (shift w 7) = 0 := by
        have hthree := exists_zero_of_three_consecutive hn h0 hc hmax (shift w 5)
        rw [shift_succ w 5, shift_add_two w 5, hw5, hw6] at hthree
        rcases hthree with h | h | h
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact h
      let c' := reflectAt (shift w 8) c
      have hc' : (cycleGraph n).IsSPackingColoring S c' :=
        isSPackingColoring_cycleGraph_reflectAt (shift w 8) hc
      have h'1 : c' (shift 0 1) = 0 := by
        dsimp only [c']
        rw [reflectAt_shift w c 8 1 (by decide)]
        exact hw7
      have h'2 : c' (shift 0 2) = 1 := by
        dsimp only [c']
        rw [reflectAt_shift w c 8 2 (by decide)]
        exact hw6
      have h'3 : c' (shift 0 3) = 2 := by
        dsimp only [c']
        rw [reflectAt_shift w c 8 3 (by decide)]
        exact hw5
      have h'4 : c' (shift 0 4) = 0 := by
        dsimp only [c']
        rw [reflectAt_shift w c 8 4 (by decide)]
        exact hw4
      exact claim3_not_one_two hn h0 h1 h2 h3 (Or.inl h3_7) hc' 0 h'1 h'2 h'3 h'4
    have hw6 : c (shift w 6) = 0 := fin4_eq_zero hw6_ne1
      (cycleGraph_four_shift_ne hn hc w 5 6 (by decide) (by decide) 2 (by simp; omega) hw5)
      (cycleGraph_four_shift_ne hn hc w 2 6 (by decide) (by decide) 3 (by simp; omega) hw2)
    have hw7 : c (shift w 7) = 1 := fin4_eq_one
      (cycleGraph_four_shift_ne hn hc w 6 7 (by decide) (by decide) 0 (by simp; omega) hw6)
      (cycleGraph_four_shift_ne hn hc w 5 7 (by decide) (by decide) 2 (by simp; omega) hw5)
      (cycleGraph_four_shift_ne hn hc w 2 7 (by decide) (by decide) 3 (by simp; omega) hw2)
    have hw8 : c (shift w 8) = 0 := fin4_eq_zero
      (cycleGraph_four_shift_ne hn hc w 7 8 (by decide) (by decide) 1 (by simp; omega) hw7)
      (cycleGraph_four_shift_ne hn hc w 5 8 (by decide) (by decide) 2 (by simp; omega) hw5)
      (cycleGraph_four_shift_ne hn hc w 2 8 (by decide) (by decide) 3 (by simp; omega) hw2)
    exact fin4_absurd
      (cycleGraph_four_shift_ne hn hc w 8 9 (by decide) (by decide) 0 (by simp; omega) hw8)
      (cycleGraph_four_shift_ne hn hc w 7 9 (by decide) (by decide) 1 (by simp; omega) hw7)
      (cycleGraph_four_shift_ne hn hc w 5 9 (by decide) (by decide) 2 (by simp; omega) hw5)
      (cycleGraph_four_shift_ne hn hc w 2 9 (by decide) (by decide) 3 (by simp; omega) hw2)
  · have hw0 : c (shift w 0) = 2 := fin4_eq_two
      (cycleGraph_four_shift_ne_symm hn hc w 1 0 (by decide) (by decide) 0 (by simp; omega) hw1)
      (cycleGraph_four_shift_ne_symm hn hc w 3 0 (by decide) (by decide) 1 (by simp; omega) hw3)
      (cycleGraph_four_shift_ne_symm hn hc w 2 0 (by decide) (by decide) 3 (by simp; omega) hw2)
    exact cycleGraph_four_shift_ne hn hc w 0 5 (by decide) (by decide) 2
      (by simp; omega) hw0 hw5

private lemma claim5_not_three_two {n : ℕ} [NeZero n] (hn : 9 ≤ n) {S : PackingSequence}
    (h0 : S 0 = 1) (h1 : 2 ≤ S 1) (h2 : 4 ≤ S 2) (h3 : 6 ≤ S 3)
    {c : Fin n → Fin 4} (hc : (cycleGraph n).IsSPackingColoring S c)
    (w : Fin n) (_hw1 : c (shift w 1) = 0) (hw2 : c (shift w 2) = 3)
    (hw3 : c (shift w 3) = 2) (hw4 : c (shift w 4) = 0) :
    False := by
  have hw5 : c (shift w 5) = 1 := fin4_eq_one
    (cycleGraph_four_shift_ne hn hc w 4 5 (by decide) (by decide) 0 (by simp; omega) hw4)
    (cycleGraph_four_shift_ne hn hc w 3 5 (by decide) (by decide) 2 (by simp; omega) hw3)
    (cycleGraph_four_shift_ne hn hc w 2 5 (by decide) (by decide) 3 (by simp; omega) hw2)
  have hw6 : c (shift w 6) = 0 := fin4_eq_zero
    (cycleGraph_four_shift_ne hn hc w 5 6 (by decide) (by decide) 1 (by simp; omega) hw5)
    (cycleGraph_four_shift_ne hn hc w 3 6 (by decide) (by decide) 2 (by simp; omega) hw3)
    (cycleGraph_four_shift_ne hn hc w 2 6 (by decide) (by decide) 3 (by simp; omega) hw2)
  exact fin4_absurd
    (cycleGraph_four_shift_ne hn hc w 6 7 (by decide) (by decide) 0 (by simp; omega) hw6)
    (cycleGraph_four_shift_ne hn hc w 5 7 (by decide) (by decide) 1 (by simp; omega) hw5)
    (cycleGraph_four_shift_ne hn hc w 3 7 (by decide) (by decide) 2 (by simp; omega) hw3)
    (cycleGraph_four_shift_ne hn hc w 2 7 (by decide) (by decide) 3 (by simp; omega) hw2)

private theorem not_isSPackingColorable_cycleGraph_four_of_not_eight_dvd {n : ℕ}
    (hn : 9 ≤ n) (hndvd : ¬ (8 ∣ n)) {S : PackingSequence}
    (h0 : S 0 = 1) (h1 : 2 ≤ S 1) (h2 : 4 ≤ S 2) (h3 : 6 ≤ S 3)
    (hbranch : 7 ≤ S 3 ∨ (3 ≤ S 1 ∧ 5 ≤ S 2)) :
    ¬ (cycleGraph n).IsSPackingColorable S 4 := by
  classical
  have : NeZero n := ⟨by omega⟩
  rw [isSPackingColorable_iff]
  rintro ⟨c₀, hc₀⟩
  let valid : Finset (Fin n → Fin 4) :=
    Finset.univ.filter fun c ↦ (cycleGraph n).IsSPackingColoring S c
  have hc₀_mem : c₀ ∈ valid := Finset.mem_filter.mpr ⟨Finset.mem_univ c₀, hc₀⟩
  obtain ⟨c, hc_mem, hmax_mem⟩ := Finset.exists_max_image valid zeroCount ⟨c₀, hc₀_mem⟩
  have hc : (cycleGraph n).IsSPackingColoring S c := (Finset.mem_filter.mp hc_mem).2
  have hmax : ∀ c' : Fin n → Fin 4,
      (cycleGraph n).IsSPackingColoring S c' → zeroCount c' ≤ zeroCount c :=
    fun c' hc' ↦ hmax_mem c' (Finset.mem_filter.mpr ⟨Finset.mem_univ c', hc'⟩)
  obtain ⟨v, hv1, hv2⟩ := exists_two_consecutive_ne_zero hn hndvd h0 h1 h2 h3 hc
  let w : Fin n := v - 2
  have hw2_eq : shift w 2 = v := by simp [shift, w]
  have hw3_eq : shift w 3 = v + 1 := by
    rw [← shift_succ w 2, hw2_eq]
  have hw2_nz : c (shift w 2) ≠ 0 := hw2_eq ▸ hv1
  have hw3_nz : c (shift w 3) ≠ 0 := hw3_eq ▸ hv2
  have hw1 : c (shift w 1) = 0 := by
    rcases exists_zero_of_three_consecutive hn h0 hc hmax (shift w 1) with h | h | h
    · exact h
    · rw [shift_succ w 1] at h
      exact absurd h hw2_nz
    · rw [shift_add_two w 1] at h
      exact absurd h hw3_nz
  have hw4 : c (shift w 4) = 0 := by
    rcases exists_zero_of_three_consecutive hn h0 hc hmax (shift w 2) with h | h | h
    · exact absurd h hw2_nz
    · rw [shift_succ w 2] at h
      exact absurd h hw3_nz
    · rw [shift_add_two w 2] at h
      exact h
  let c' := reflectAt (shift w 5) c
  have hc' : (cycleGraph n).IsSPackingColoring S c' :=
    isSPackingColoring_cycleGraph_reflectAt (shift w 5) hc
  have hmax' : ∀ c'' : Fin n → Fin 4,
      (cycleGraph n).IsSPackingColoring S c'' → zeroCount c'' ≤ zeroCount c' := by
    intro c'' hc''
    rw [zeroCount_reflectAt]
    exact hmax c'' hc''
  have h'1 : c' (shift 0 1) = 0 := by
    dsimp only [c']
    rw [reflectAt_shift w c 5 1 (by decide)]
    exact hw4
  have h'2 : c' (shift 0 2) = c (shift w 3) :=
    reflectAt_shift w c 5 2 (by decide)
  have h'3 : c' (shift 0 3) = c (shift w 2) :=
    reflectAt_shift w c 5 3 (by decide)
  have h'4 : c' (shift 0 4) = 0 := by
    dsimp only [c']
    rw [reflectAt_shift w c 5 4 (by decide)]
    exact hw1
  have hadj : c (shift w 2) ≠ c (shift w 3) := by
    intro heq
    have hpos := S.pos_apply (c (shift w 2)).val
    exact cycleGraph_four_shift_ne hn hc w 2 3 (by decide) (by decide) (c (shift w 2))
      (by omega) rfl heq.symm
  rcases fin4_cases (c (shift w 2)) with ha | ha | ha | ha <;>
    rcases fin4_cases (c (shift w 3)) with hb | hb | hb | hb
  all_goals
    first
    | exact hw2_nz ha
    | exact hw3_nz hb
    | exact hadj (ha.trans hb.symm)
    | exact claim3_not_one_two hn h0 h1 h2 h3 hbranch hc w hw1 ha hb hw4
    | exact claim3_not_one_two hn h0 h1 h2 h3 hbranch hc' 0 h'1
        (h'2.trans hb) (h'3.trans ha) h'4
    | exact claim4_not_three_one hn h0 h1 h2 h3 hbranch hc hmax w hw1 ha hb hw4
    | exact claim4_not_three_one hn h0 h1 h2 h3 hbranch hc' hmax' 0 h'1
        (h'2.trans hb) (h'3.trans ha) h'4
    | exact claim5_not_three_two hn h0 h1 h2 h3 hc w hw1 ha hb hw4
    | exact claim5_not_three_two hn h0 h1 h2 h3 hc' 0 h'1
        (h'2.trans hb) (h'3.trans ha) h'4

end LargeCycles

/-! ### 4. Main Theorem (`\label{thm-4.3}`) -/

section MainTheorem

/-- Characterization of $\chi_S$-critical cycles for
`S ∈ InS4Bar3 1 2 4 7 ∪ InS4Bar3 1 3 4 7 ∪ InS4Bar3 1 3 5 6`: for `3 ≤ n`, `cycleGraph n` is
$\chi_S$-critical if and only if `¬ (8 ∣ n) ∧ n ≠ 4`. -/
theorem thm_4_3 {n : ℕ} (hn : 3 ≤ n) {S : PackingSequence}
    (hS : InS4Bar3 1 2 4 7 S ∨ InS4Bar3 1 3 4 7 S ∨ InS4Bar3 1 3 5 6 S) :
    (cycleGraph n).IsSPackingCritical S ↔ ¬ (8 ∣ n) ∧ n ≠ 4 := by
  have h0 : S 0 = 1 := by
    rcases hS with h | h | h <;> rw [inS4Bar3_iff] at h <;> exact h.1
  have h1_lo : 2 ≤ S 1 := by
    rcases hS with h | h | h <;> rw [inS4Bar3_iff] at h <;> omega
  have h1_hi : S 1 ≤ 3 := by
    rcases hS with h | h | h <;> rw [inS4Bar3_iff] at h <;> omega
  have h2_lo : 4 ≤ S 2 := by
    rcases hS with h | h | h <;> rw [inS4Bar3_iff] at h <;> omega
  have h2_hi : S 2 ≤ 7 := by
    rcases hS with h | h | h <;> rw [inS4Bar3_iff] at h <;> omega
  have h3_lo : 6 ≤ S 3 := by
    rcases hS with h | h | h <;> rw [inS4Bar3_iff] at h <;> omega
  have h3_hi : S 3 ≤ 7 := by
    rcases hS with h | h | h <;> rw [inS4Bar3_iff] at h <;> omega
  have hbranch : 7 ≤ S 3 ∨ (3 ≤ S 1 ∧ 5 ≤ S 2) := by
    rcases hS with h | h | h <;> rw [inS4Bar3_iff] at h <;> omega
  have hS_class : InSClass 4 S := by
    rw [inSClass_four_iff]
    refine ⟨h0, ?_, h2_lo, h2_hi, h3_hi⟩
    omega
  rcases Nat.eq_or_lt_of_le hn with rfl | hn4
  · rw [isSPackingCritical_cycleGraph_three_iff S]
    simp [h0]
  rcases Nat.eq_or_lt_of_le hn4 with rfl | hn5
  · have hpath : (pathGraph 4).spackingChromaticNumber S = 3 := by
      rw [thm_path (by decide) (by decide) hS_class]
      decide
    have hcyc : (cycleGraph 4).spackingChromaticNumber S ≤ 3 :=
      spackingChromaticNumber_le_of_isSPackingColorable
        (isSPackingColorable_cycleGraph_four_three h0)
    rw [isSPackingCritical_cycleGraph_iff (by decide) S, hpath]
    constructor
    · intro hlt
      exact absurd (lt_of_lt_of_le hlt hcyc) (lt_irrefl _)
    · rintro ⟨_, hne⟩
      exact absurd rfl hne
  rcases Nat.eq_or_lt_of_le hn5 with rfl | hn6
  · have hpath : (pathGraph 5).spackingChromaticNumber S = 3 := by
      rw [thm_path (by decide) (by decide) hS_class]
      decide
    rw [isSPackingCritical_cycleGraph_iff (by decide) S, hpath]
    refine ⟨fun _ ↦ by decide, fun _ ↦ ?_⟩
    by_contra! hle
    exact not_isSPackingColorable_cycleGraph_five_three h0 h1_lo h2_lo
      (spackingChromaticNumber_le_iff.mp hle)
  rcases Nat.eq_or_lt_of_le hn6 with rfl | hn7
  · have hpath : (pathGraph 6).spackingChromaticNumber S = 3 := by
      rw [thm_path (by decide) (by decide) hS_class]
      decide
    rw [isSPackingCritical_cycleGraph_iff (by decide) S, hpath]
    refine ⟨fun _ ↦ by decide, fun _ ↦ ?_⟩
    by_contra! hle
    exact not_isSPackingColorable_cycleGraph_six_three h0 h1_lo h2_lo
      (spackingChromaticNumber_le_iff.mp hle)
  rcases Nat.eq_or_lt_of_le hn7 with rfl | hn8
  · have hpath : (pathGraph 7).spackingChromaticNumber S = 3 := by
      rw [thm_path (by decide) (by decide) hS_class]
      decide
    rw [isSPackingCritical_cycleGraph_iff (by decide) S, hpath]
    refine ⟨fun _ ↦ by decide, fun _ ↦ ?_⟩
    by_contra! hle
    exact not_isSPackingColorable_cycleGraph_seven_three h0 h1_lo h2_lo
      (spackingChromaticNumber_le_iff.mp hle)
  · have hpath : (pathGraph n).spackingChromaticNumber S = 4 :=
      thm_path_of_le (k := 4) (by decide) (by omega) hS_class
    rw [isSPackingCritical_cycleGraph_iff (by omega) S, hpath]
    constructor
    · intro hlt
      refine ⟨fun hdvd ↦ ?_, by omega⟩
      have hcyc : (cycleGraph n).spackingChromaticNumber S ≤ 4 :=
        spackingChromaticNumber_le_of_isSPackingColorable
          (isSPackingColorable_cycleGraph_four_of_eight_dvd hdvd (by omega) h1_hi h2_hi h3_hi)
      exact absurd (lt_of_lt_of_le hlt hcyc) (lt_irrefl _)
    · rintro ⟨hndvd, _⟩
      have hn9 : 9 ≤ n := by
        by_contra! hle8
        have hn_eq8 : n = 8 := by omega
        subst hn_eq8
        exact hndvd (by decide)
      by_contra! hle
      exact not_isSPackingColorable_cycleGraph_four_of_not_eight_dvd hn9 hndvd
        h0 h1_lo h2_lo h3_lo hbranch (spackingChromaticNumber_le_iff.mp hle)

end MainTheorem

end Papers.arxiv_2604_02267
