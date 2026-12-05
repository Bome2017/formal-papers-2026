module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sota Miyazawa, Taichiro Takagi, "Novel
   energy preserving bijections between affine crystals for $U_q(\widehat{\mathfrak{sl}}_2)$ and
   integer partitions", arXiv:2605.30806 (v1), https://arxiv.org/abs/2605.30806. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_30806.BlockRemoval

/-!
# Confluence and Uniqueness of Block Removal

Formalizes the remainder of §6 (`Sect.Reverse`) of Miyazawa–Takagi (arXiv:2605.30806v1):
1. Predecessor characterization `exists_insertSpots_add_one_of_removeBlockAt`: if removing a
   removable block from a canonical word `w` yields `insertSpots a w₀ mult`, then `w` is obtained
   from `insertSpots a w₀ mult` by incrementing one spot multiplicity by `1`.
2. Non-`0011` criterion `not_zeroZeroOneOneProp_insertSpots_of_ne_zero` for positive
   multiplicities, surjectivity `insertSpots_surj_on_canon`, and uniqueness `insertSpots_unique`
   of `(w₀, mult)`.
3. Canonical leftmost-first removal algorithm `firstRemovableBlock` / `removeRemovableBlocks`,
   order-independence / confluence `eq_removeRemovableBlocks_of_isRemovableSeq` over all
   removable reduction sequences `IsRemovableSeq`, and Figure 6 verification
   (`witness_example_removingBlocks`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_30806

open Finset

/-! ### 1. Predecessor Characterization under `removeBlockAt` -/

private lemma gapPairs_eq_pair_symm (a : Fin 2) (w : List Bool) (mult : List ℕ) (k : ℕ) :
    let B₁ := bitAt a w (2 * k - 1)
    gapPairs a w mult k =
      repeatPair (!B₁) B₁ (multAtSpot a w mult (k, B₁)) ++
        repeatPair B₁ (!B₁) (multAtSpot a w mult (k, !B₁)) := by
  rw [gapPairs_def]; cases hb : bitAt a w (2 * k - 1) <;> simp

private lemma spot_eq_iff_blockAt_and_bits {a : Fin 2} {w₀ : List Bool}
    (k₀ : ℕ) (hk1 : 1 ≤ k₀) (b : Bool) :
    (if b then isBlockSpot01 a w₀ k₀ else isBlockSpot10 a w₀ k₀) ↔
      blockAt a w₀ k₀ ≠ (!b, b) ∧
        (bitAt a w₀ (2 * k₀ - 1) = b ∨ bitAt a w₀ (2 * k₀ - 2) = !b) := by
  cases b <;> simp [isBlockSpot01_def, isBlockSpot10_def, hk1]

private lemma mem_spotsOfWord_of_gap {a : Fin 2} {w₀ : List Bool}
    {k₀ : ℕ} (hk1 : 1 ≤ k₀) (hk2 : k₀ ≤ w₀.length / 2 + 1) (b : Bool)
    (hblk : blockAt a w₀ k₀ ≠ (!b, b))
    (hbit : bitAt a w₀ (2 * k₀ - 1) = b ∨ bitAt a w₀ (2 * k₀ - 2) = !b) :
    (k₀, b) ∈ spotsOfWord a w₀ :=
  mem_spotsOfWord_iff.mpr ⟨hk1, hk2, (spot_eq_iff_blockAt_and_bits k₀ hk1 b).mpr ⟨hblk, hbit⟩⟩

private lemma find_spot_idx {a : Fin 2} {w₀ : List Bool} {mult : List ℕ}
    (hm : mult.length = (spotsOfWord a w₀).length) {k₀ : ℕ} {b : Bool}
    (hmem : (k₀, b) ∈ spotsOfWord a w₀) :
    ∃ (idx : ℕ) (hidx : idx < mult.length),
      (spotsOfWord a w₀)[idx]'(hm ▸ hidx) = (k₀, b) ∧
      mult[idx] = multAtSpot a w₀ mult (k₀, b) := by
  obtain ⟨idx, his, hget⟩ := List.getElem_of_mem hmem
  exact ⟨idx, hm.symm ▸ his, hget, (multAtSpot_getElem hm his).symm.trans (by rw [hget])⟩

private lemma gapPairs_inc_spot {a : Fin 2} {w₀ : List Bool} {mult : List ℕ}
    (hm : mult.length = (spotsOfWord a w₀).length) {k₀ idx : ℕ} (hidx : idx < mult.length)
    {b : Bool} (hsp : (spotsOfWord a w₀)[idx]'(hm ▸ hidx) = (k₀, b)) :
    let B₁ := bitAt a w₀ (2 * k₀ - 1)
    let mult' := mult.set idx (mult[idx] + 1)
    (b = B₁ → gapPairs a w₀ mult' k₀ =
      repeatPair (!B₁) B₁ (multAtSpot a w₀ mult (k₀, B₁) + 1) ++
        repeatPair B₁ (!B₁) (multAtSpot a w₀ mult (k₀, !B₁))) ∧
    (b = !B₁ → gapPairs a w₀ mult' k₀ =
      repeatPair (!B₁) B₁ (multAtSpot a w₀ mult (k₀, B₁)) ++
        repeatPair B₁ (!B₁) (multAtSpot a w₀ mult (k₀, !B₁) + 1)) := by
  have his : idx < (spotsOfWord a w₀).length := hm ▸ hidx
  have h1 : multAtSpot a w₀ (mult.set idx (mult[idx] + 1)) (k₀, b) = mult[idx] + 1 := by
    rw [multAtSpot_set his hm, hsp]; simp
  have h2 : multAtSpot a w₀ (mult.set idx (mult[idx] + 1)) (k₀, !b) =
      multAtSpot a w₀ mult (k₀, !b) := by
    rw [multAtSpot_set his hm, hsp]; cases b <;> simp
  have hm_eq : mult[idx] = multAtSpot a w₀ mult (k₀, b) := by
    rw [← hsp, multAtSpot_getElem hm his]
  dsimp only
  rw [gapPairs_eq_pair_symm]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h, h1, hm_eq]; congr 2; rw [← hm_eq]; exact h2
  · have hb_eq : bitAt a w₀ (2 * k₀ - 1) = !b := by rw [h, Bool.not_not]
    rw [hb_eq, Bool.not_not, h1, h2, hm_eq]

private lemma isRemovableBlock_splice_symm {a : Fin 2} {u : List Bool} {x y Z : Bool}
    {v : List Bool} (hv : v.length % 2 = 0) (hu : u.length % 2 = a.val)
    (hrem : isRemovableBlock a (u ++ [x, y] ++ v) (v.length / 2 + 1))
    (hxy : (x, y) = (!Z, Z)) :
    blockAt a (u ++ [x, y] ++ v) (v.length / 2 + 2) ≠ (!Z, Z) ∧
      (bitAt a (u ++ [x, y] ++ v) (2 * (v.length / 2 + 1) + 1) = Z ∨
       bitAt a (u ++ [x, y] ++ v) (2 * (v.length / 2 + 1) - 2) = !Z) := by
  have hsp := isRemovableBlock_splice_iff (a := a) hv hu (x := x) (y := y)
  rcases (isRemovableBlock_def _ _ _).mp hrem with hr01 | hr10 <;> cases Z
  · obtain ⟨hfalse, _⟩ := hsp.1.mp hr01; rw [hxy] at hfalse; simp at hfalse
  · simpa [show v.length / 2 + 1 + 1 = v.length / 2 + 2 by omega] using hsp.1.mp hr01 |>.2
  · simpa [show v.length / 2 + 1 + 1 = v.length / 2 + 2 by omega] using hsp.2.mp hr10 |>.2
  · obtain ⟨hfalse, _⟩ := hsp.2.mp hr10; rw [hxy] at hfalse; simp at hfalse

private lemma blockAt_splice_left {a : Fin 2} {U₀ : List Bool} {p q x y : Bool} {v : List Bool}
    (_hU : (U₀ ++ [p, q]).length % 2 = a.val) (hv : v.length % 2 = 0) :
    let w := (U₀ ++ [p, q]) ++ [x, y] ++ v
    let k := v.length / 2 + 1
    blockAt a w (k + 1) = (p, q) ∧ bitAt a w (2 * k + 1) = q := by
  intro w k
  have hlen : w.length = U₀.length + 4 + v.length := by
    simp [w]; omega
  have h2k : 2 * k = v.length + 2 := by omega
  have hb2 : bitAt a w (2 * (k + 1)) = p := by
    rw [bitAt_eq_getElem! a w (by omega) (by omega),
      show w.length - 2 * (k + 1) = U₀.length by omega]
    simp [w, List.append_assoc]
  have hb1 : bitAt a w (2 * (k + 1) - 1) = q := by
    rw [bitAt_eq_getElem! a w (by omega) (by omega),
      show w.length - (2 * (k + 1) - 1) = U₀.length + 1 by omega]
    simp [w, List.append_assoc]
  refine ⟨by rw [blockAt_def, hb2, hb1], by simpa [show 2 * k + 1 = 2 * (k + 1) - 1 by omega]⟩

private lemma bitAt_splice_right_pair {a : Fin 2} {u : List Bool} {x y p q : Bool} {R' : List Bool}
    (hv : ([p, q] ++ R').length % 2 = 0) :
    let w := u ++ [x, y] ++ ([p, q] ++ R')
    let k := ([p, q] ++ R').length / 2 + 1
    bitAt a w (2 * k - 2) = p := by
  intro w k
  have hvlen : ([p, q] ++ R').length = R'.length + 2 := by simp
  have hlen : w.length = u.length + 4 + R'.length := by simp [w]; omega
  rw [bitAt_eq_getElem! a w (by omega) (by omega),
    show w.length - (2 * k - 2) = u.length + 2 by omega]
  simp [w, List.append_assoc]

private lemma bitAt_left_of_gap {a : Fin 2} {w₀ : List Bool} (hc₀ : IsCanonWord a w₀)
    {mult : List ℕ} {u : List Bool} {x y : Bool} {v : List Bool}
    (hv : v.length % 2 = 0) (hu : u.length % 2 = a.val)
    {k₀ : ℕ} (hk01 : 1 ≤ k₀) (hk02 : k₀ ≤ w₀.length / 2 + 1)
    (hu_eq : (k₀ = w₀.length / 2 + 1 ∧ u = l0Prefix a w₀) ∨
      (k₀ ≤ w₀.length / 2 ∧
        u = prefBelow a w₀ mult k₀ ++ [bitAt a w₀ (2 * k₀), bitAt a w₀ (2 * k₀ - 1)])) :
    let w := u ++ [x, y] ++ v
    let k := v.length / 2 + 1
    bitAt a w (2 * k + 1) = bitAt a w₀ (2 * k₀ - 1) ∧
    (k₀ ≤ w₀.length / 2 → blockAt a w (k + 1) = blockAt a w₀ k₀) := by
  intro w k
  rcases hu_eq with ⟨rfl, rfl⟩ | ⟨hle, rfl⟩
  · refine ⟨?_, fun h ↦ by omega⟩
    have hw₀ := ((isCanonWord_iff a w₀).mp hc₀).1
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
    · have hu0 : l0Prefix 0 w₀ = [] := by simp [l0Prefix_def]
      have hlen : ([] ++ [x, y] ++ v).length = v.length + 2 := by simp
      have hw0lt : w₀.length < 2 * (w₀.length / 2 + 1) - 1 := by simp at hw₀; omega
      have hpos1 : 0 < 2 * (v.length / 2 + 1) + 1 := by omega
      have hpos2 : 0 < 2 * (w₀.length / 2 + 1) - 1 := by omega
      dsimp only [w, k]
      rw [hu0, bitAt_of_gt 0 _ (by omega), groundBit_pos 0 hpos1,
        bitAt_of_gt 0 w₀ hw0lt, groundBit_pos 0 hpos2]
      simp only [Fin.val_zero, add_zero,
        show (2 * (v.length / 2 + 1) + 1) % 2 = 1 by omega,
        show (2 * (w₀.length / 2 + 1) - 1) % 2 = 1 by omega]
    · have hpos : 0 < w₀.length := by simp at hw₀; omega
      have hlen₀ : w₀.length = 2 * (w₀.length / 2) + 1 := by simp at hw₀; omega
      have hu1 : l0Prefix 1 w₀ = [w₀[0]!] := by simp [l0Prefix_def, hpos]
      have hlen : ([w₀[0]!] ++ [x, y] ++ v).length = 1 + 2 + v.length := by simp; omega
      dsimp only [w, k]
      rw [hu1, bitAt_eq_getElem! 1 _ (j := 2 * (v.length / 2 + 1) + 1) (by omega) (by omega),
        bitAt_eq_getElem! 1 w₀ (j := 2 * (w₀.length / 2 + 1) - 1)
          (by omega) (by simp at hw₀; omega),
        show ([w₀[0]!] ++ [x, y] ++ v).length - (2 * (v.length / 2 + 1) + 1) = 0 by omega,
        show w₀.length - (2 * (w₀.length / 2 + 1) - 1) = 0 by omega]
      rfl
  · obtain ⟨hblk, hbit⟩ := blockAt_splice_left (a := a) hu hv
      (U₀ := prefBelow a w₀ mult k₀) (p := bitAt a w₀ (2 * k₀)) (q := bitAt a w₀ (2 * k₀ - 1))
      (x := x) (y := y)
    exact ⟨hbit, fun _ ↦ hblk.trans (blockAt_def a w₀ k₀).symm⟩

private lemma bitAt_right_of_gap {a : Fin 2} {w₀ : List Bool} {mult : List ℕ}
    {u : List Bool} {x y : Bool} {k₀ : ℕ} (hk01 : 1 ≤ k₀) :
    let v := insertDownTo a w₀ mult (k₀ - 1)
    let w := u ++ [x, y] ++ v
    let k := v.length / 2 + 1
    bitAt a w (2 * k - 2) = bitAt a w₀ (2 * k₀ - 2) := by
  intro v w k
  rcases Nat.eq_or_lt_of_le hk01 with rfl | hk02
  · have hv0 : v = [] := by simp [v]
    simp [k, hv0]
  · obtain ⟨k', hk'⟩ : ∃ k', k₀ - 1 = k' + 1 := ⟨k₀ - 2, by omega⟩
    have hv_eq : v = [bitAt a w₀ (2 * (k' + 1)), bitAt a w₀ (2 * (k' + 1) - 1)] ++
        (gapPairs a w₀ mult (k' + 1) ++ insertDownTo a w₀ mult k') := by
      dsimp only [v]; rw [hk', insertDownTo_succ, List.append_assoc]
    have hv_mod : v.length % 2 = 0 := by simp [v, insertDownTo_length_mod_two]
    dsimp only [w, k]
    rw [hv_eq] at hv_mod ⊢
    simpa [show 2 * (k' + 1) = 2 * k₀ - 2 by omega] using
      bitAt_splice_right_pair (a := a) (u := u) (x := x) (y := y) hv_mod

private lemma exists_add_one_at_gap {a : Fin 2} {w₀ w u v : List Bool} {x y : Bool}
    {mult : List ℕ} {k k₀ : ℕ} {L R : List Bool}
    (hc : IsCanonWord a w) (hrem : isRemovableBlock a w k)
    (hsp : w = u ++ [x, y] ++ v) (hvlen : v.length = 2 * (k - 1)) (hk1 : 1 ≤ k)
    (hc₀ : IsCanonWord a w₀) (hm : mult.length = (spotsOfWord a w₀).length)
    (hk01 : 1 ≤ k₀) (hk02 : k₀ ≤ w₀.length / 2 + 1)
    (hLlen : L.length % 2 = 0) (hRlen : R.length % 2 = 0)
    (hgap : L ++ R = gapPairs a w₀ mult k₀)
    (hu_eq : u = (if k₀ = w₀.length / 2 + 1 then l0Prefix a w₀
      else prefBelow a w₀ mult k₀ ++
        [bitAt a w₀ (2 * k₀), bitAt a w₀ (2 * k₀ - 1)]) ++ L)
    (hv_eq : v = R ++ insertDownTo a w₀ mult (k₀ - 1)) :
    ∃ (idx : ℕ) (hidx : idx < mult.length),
      w = insertSpots a w₀ (mult.set idx (mult[idx] + 1)) := by
  subst hsp
  have hv_mod : v.length % 2 = 0 := by omega
  have hu_mod : u.length % 2 = a.val := by
    have hmod := ((isCanonWord_iff a _).mp hc).1
    simp only [List.length_append, List.length_cons, List.length_nil] at hmod
    have := a.isLt; omega
  have hk_eq : k = v.length / 2 + 1 := by omega
  rw [hk_eq] at hrem
  obtain ⟨Z, hxy⟩ : ∃ Z : Bool, (x, y) = (!Z, Z) := by
    rcases (isRemovableBlock_def _ _ _).mp hrem with hr01 | hr10
    · exact ⟨true, (isRemovableBlock_splice_iff hv_mod hu_mod).1.mp hr01 |>.1⟩
    · exact ⟨false, (isRemovableBlock_splice_iff hv_mod hu_mod).2.mp hr10 |>.1⟩
  have hrem_sym := isRemovableBlock_splice_symm hv_mod hu_mod hrem hxy
  set B₁ := bitAt a w₀ (2 * k₀ - 1)
  have hBne : B₁ ≠ !B₁ := by dsimp only [B₁]; cases bitAt a w₀ (2 * k₀ - 1) <;> decide
  set n₁ := multAtSpot a w₀ mult (k₀, B₁)
  set n₂ := multAtSpot a w₀ mult (k₀, !B₁)
  have hgap' : L ++ R = repeatPair (!B₁) B₁ n₁ ++ repeatPair B₁ (!B₁) n₂ := by
    rw [hgap, gapPairs_eq_pair_symm]
  have finish : ∀ (b₀ : Bool), (b₀ = B₁ ∨ b₀ = !B₁) → (k₀, b₀) ∈ spotsOfWord a w₀ →
      ((b₀ = B₁ → L ++ [x, y] ++ R =
        repeatPair (!B₁) B₁ (n₁ + 1) ++ repeatPair B₁ (!B₁) n₂) ∧
       (b₀ = !B₁ → L ++ [x, y] ++ R =
        repeatPair (!B₁) B₁ n₁ ++ repeatPair B₁ (!B₁) (n₂ + 1))) →
      ∃ (idx : ℕ) (hidx : idx < mult.length),
        u ++ [x, y] ++ v = insertSpots a w₀ (mult.set idx (mult[idx] + 1)) := by
    intro b₀ hb_cases hmem hLR
    obtain ⟨idx, hidx, hsp_idx, _⟩ := find_spot_idx hm hmem
    refine ⟨idx, hidx, ?_⟩
    obtain ⟨h1, h2⟩ := gapPairs_inc_spot hm hidx hsp_idx
    have hgap_new : L ++ [x, y] ++ R = gapPairs a w₀ (mult.set idx (mult[idx] + 1)) k₀ := by
      rcases hb_cases with rfl | rfl
      · exact (hLR.1 rfl).trans (h1 rfl).symm
      · exact (hLR.2 rfl).trans (h2 rfl).symm
    have hiset := insertSpots_set_gap hm hidx hsp_idx hk01 hk02 (mult[idx] + 1)
    rcases eq_or_lt_of_le hk02 with htop | hlt
    · rw [htop] at hgap_new
      rw [hiset.1 htop, hu_eq, ite_eq_left htop, hv_eq, htop,
        show w₀.length / 2 + 1 - 1 = w₀.length / 2 by omega, ← hgap_new]
      simp only [List.append_assoc]
    · have hle : k₀ ≤ w₀.length / 2 := Nat.lt_succ_iff.mp hlt
      rw [hiset.2 hle, hu_eq, ite_eq_right (by omega), hv_eq, ← hgap_new]
      simp only [List.append_assoc]
      rfl
  have hprefix_prop : ∀ P₀, u = P₀ ++ L → P₀.length % 2 = a.val ∧
      (L = [] → bitAt a (u ++ [x, y] ++ v) (2 * (v.length / 2 + 1) + 1) = B₁ ∧
        (k₀ ≤ w₀.length / 2 → blockAt a (u ++ [x, y] ++ v) (v.length / 2 + 2) = blockAt a w₀ k₀)) :=
    fun P₀ hP₀ ↦ by
      have hP₀_eq : P₀ = if k₀ = w₀.length / 2 + 1 then l0Prefix a w₀
          else prefBelow a w₀ mult k₀ ++
            [bitAt a w₀ (2 * k₀), bitAt a w₀ (2 * k₀ - 1)] :=
        List.append_cancel_right (hP₀.symm.trans hu_eq)
      have hP₀_mod : P₀.length % 2 = a.val := by
        have := congrArg List.length hP₀; rw [List.length_append] at this; omega
      refine ⟨hP₀_mod, fun hL0 ↦ ?_⟩
      subst hL0; rw [List.append_nil] at hP₀
      have hu_disj : (k₀ = w₀.length / 2 + 1 ∧ u = l0Prefix a w₀) ∨
          (k₀ ≤ w₀.length / 2 ∧
            u = prefBelow a w₀ mult k₀ ++ [bitAt a w₀ (2 * k₀), bitAt a w₀ (2 * k₀ - 1)]) := by
        by_cases htop : k₀ = w₀.length / 2 + 1
        · left; rw [hP₀, hP₀_eq, ite_eq_left htop]; exact ⟨htop, rfl⟩
        · right; rw [hP₀, hP₀_eq, ite_eq_right htop]; exact ⟨by omega, rfl⟩
      simpa [show v.length / 2 + 1 + 1 = v.length / 2 + 2 by omega] using
        bitAt_left_of_gap hc₀ (x := x) (y := y) hv_mod hu_mod hk01 hk02 hu_disj
  set P₀ := if k₀ = w₀.length / 2 + 1 then l0Prefix a w₀
    else prefBelow a w₀ mult k₀ ++ [bitAt a w₀ (2 * k₀), bitAt a w₀ (2 * k₀ - 1)]
  obtain ⟨_, hleft0⟩ := hprefix_prop P₀ hu_eq
  have hmem_of_pos : ∀ {b₀ : Bool}, 0 < multAtSpot a w₀ mult (k₀, b₀) →
      (k₀, b₀) ∈ spotsOfWord a w₀ := by
    intro b₀ hpos
    by_contra hnot
    have := multAtSpot_eq_zero_of_not_mem (mult := mult) hnot
    omega
  have hmem_B1_of_Lnil : L = [] → Z = B₁ → (k₀, B₁) ∈ spotsOfWord a w₀ := by
    intro hL0 hZ
    refine mem_spotsOfWord_of_gap hk01 hk02 B₁ ?_ (Or.inl rfl)
    intro hblk
    by_cases hle : k₀ ≤ w₀.length / 2
    · have := (hleft0 hL0).2 hle
      rw [hblk, ← hZ] at this
      exact hrem_sym.1 this
    · obtain rfl : k₀ = w₀.length / 2 + 1 := by omega
      have hw0mod := ((isCanonWord_iff a w₀).mp hc₀).1
      have hL0u : u = P₀ := by rw [hu_eq, hL0, List.append_nil]
      obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
      · have hB1t : B₁ = true := by
          simp only [Fin.val_zero] at hw0mod
          exact bitAt_top_zero_odd (by omega)
        have hunil : u = [] := by rw [hL0u]; simp [P₀, l0Prefix_def]
        have hwlen : (u ++ [x, y] ++ v).length = v.length + 2 := by simp [hunil]
        have hrem1 := hrem_sym.1
        rw [hZ, hB1t] at hrem1
        apply hrem1
        rw [blockAt_def, bitAt_top_zero_even (by omega), bitAt_top_zero_odd (by omega)]
        rfl
      · have hpos0 : 0 < w₀.length := by simp at hw0mod; omega
        have hP01 : P₀ = [w₀[0]!] := by
          dsimp only [P₀]; rw [ite_eq_left rfl, l0Prefix_def, ite_eq_left ⟨rfl, hpos0⟩]
        have hw0_fst : w₀[0]! = B₁ := by
          have hb := bitAt_eq_getElem! 1 w₀ (j := 2 * (w₀.length / 2 + 1) - 1)
            (by omega) (by simp at hw0mod; omega)
          rw [show w₀.length - (2 * (w₀.length / 2 + 1) - 1) = 0 by simp at hw0mod; omega] at hb
          exact hb.symm
        have hB1f : B₁ = false := by
          have hfst := congrArg Prod.fst hblk
          rw [blockAt_def, bitAt_top_one_even (by simp at hw0mod; omega)] at hfst
          change true = (!B₁ : Bool) at hfst
          cases hB : B₁ <;> simp [hB] at hfst ⊢
        have hrem1 := hrem_sym.1
        rw [hZ, hB1f] at hrem1
        apply hrem1
        have hu1 : u = [false] := by rw [hL0u, hP01, hw0_fst, hB1f]
        have hwlen : (u ++ [x, y] ++ v).length = v.length + 3 := by simp [hu1]
        rw [blockAt_def, bitAt_top_one_even (by omega),
          bitAt_eq_getElem! 1 (u ++ [x, y] ++ v) (j := 2 * (v.length / 2 + 2) - 1)
            (by omega) (by omega),
          show (u ++ [x, y] ++ v).length - (2 * (v.length / 2 + 2) - 1) = 0 by omega, hu1]
        rfl
  rcases even_split_append hLlen (by simp) hgap' with
      ⟨L', hL_eq, hR_eq, hL'm⟩ | ⟨R', hP₁_eq, hR_eq, hR'm⟩
  · obtain ⟨n₂₁, n₂₂, hn₂sum, rfl, rfl⟩ := repeatPair_split hL'm hR_eq
    rcases eq_or_ne Z (!B₁) with rfl | hZne
    · have hmem : (k₀, !B₁) ∈ spotsOfWord a w₀ := by
        rcases Nat.eq_zero_or_pos n₂ with hn20 | hn2pos
        · have hn21 : n₂₁ = 0 := by omega
          have hn22 : n₂₂ = 0 := by omega
          have hR0 : repeatPair B₁ (!B₁) n₂₂ = [] := by rw [hn22, repeatPair_zero]
          have hL1 : L = repeatPair (!B₁) B₁ n₁ := by
            rw [hL_eq, hn21, repeatPair_zero, List.append_nil]
          have hbit_u : bitAt a (u ++ [x, y] ++ v) (2 * (v.length / 2 + 1) + 1) = B₁ := by
            rcases Nat.eq_zero_or_pos n₁ with hn10 | hn1pos
            · rw [hn10, repeatPair_zero] at hL1; exact (hleft0 hL1).1
            · obtain ⟨n₁', hn₁'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₁ ≠ 0)
              have hu_sp : u = (P₀ ++ repeatPair (!B₁) B₁ n₁') ++ [!B₁, B₁] := by
                rw [hu_eq, hL1, hn₁', repeatPair_succ_right, List.append_assoc]
              have hP'mod : u.length % 2 = a.val := hu_mod
              rw [hu_sp] at hP'mod ⊢
              exact (blockAt_splice_left hP'mod hv_mod
                (U₀ := P₀ ++ repeatPair (!B₁) B₁ n₁')
                (p := !B₁) (q := B₁) (x := x) (y := y)).2
          have hbit_r : bitAt a (u ++ [x, y] ++ v) (2 * (v.length / 2 + 1) - 2) = B₁ := by
            rcases hrem_sym.2 with h | h
            · rw [hbit_u] at h; exact absurd h hBne
            · exact by simpa using h
          have hbit_w0 : bitAt a w₀ (2 * k₀ - 2) = B₁ := by
            have hv0 : v = insertDownTo a w₀ mult (k₀ - 1) := by
              rw [hv_eq, hR0, List.nil_append]
            have hb := bitAt_right_of_gap (a := a) (w₀ := w₀) (mult := mult) (u := u)
              (x := x) (y := y) hk01
            dsimp only at hb; rw [← hv0] at hb; exact hb.symm.trans hbit_r
          refine mem_spotsOfWord_of_gap hk01 hk02 (!B₁) ?_ (Or.inr (by simp [hbit_w0]))
          intro hblk
          have := congrArg Prod.snd hblk; rw [blockAt_def] at this
          exact hBne this
        · exact hmem_of_pos hn2pos
      refine finish (!B₁) (Or.inr rfl) hmem ⟨fun h ↦ absurd h hBne.symm, fun _ ↦ ?_⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      rw [Bool.not_not, hL_eq, List.append_assoc, List.append_assoc,
        show (repeatPair B₁ (!B₁) n₂₁ ++ ([B₁, !B₁] ++ repeatPair B₁ (!B₁) n₂₂)) =
          repeatPair B₁ (!B₁) (n₂ + 1) by
          rw [show [B₁, !B₁] = repeatPair B₁ (!B₁) 1 by rw [repeatPair_succ, repeatPair_zero],
            ← List.append_assoc, ← repeatPair_add, ← repeatPair_add,
            show n₂₁ + 1 + n₂₂ = n₂ + 1 by omega]]
    · obtain rfl : Z = B₁ := by
        cases hB : bitAt a w₀ (2 * k₀ - 1) <;> cases Z <;> simp [B₁, hB] at hZne ⊢
      rcases Nat.eq_zero_or_pos n₂₁ with hn21_0 | hn21_pos
      · rw [hn21_0, repeatPair_zero, List.append_nil] at hL_eq
        rcases Nat.eq_zero_or_pos n₁ with hn1_0 | hn1_pos
        · have hL0 : L = [] := by rw [hL_eq, hn1_0, repeatPair_zero]
          have hmem := hmem_B1_of_Lnil hL0 rfl
          refine finish B₁ (Or.inl rfl) hmem ⟨fun _ ↦ ?_, fun h ↦ absurd h hBne⟩
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
          rw [hL0, List.nil_append,
            show [(!B₁ : Bool), B₁] ++ repeatPair B₁ (!B₁) n₂₂ =
              repeatPair (!B₁) B₁ (n₁ + 1) ++ repeatPair B₁ (!B₁) n₂ by
              rw [hn1_0, show (0 + 1 : ℕ) = 1 from rfl, repeatPair_succ, repeatPair_zero,
                hR_eq, hn21_0, repeatPair_zero, List.nil_append]]
        · exfalso
          obtain ⟨n₁', hn₁'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₁ ≠ 0)
          have hu_sp : u = (P₀ ++ repeatPair (!B₁) B₁ n₁') ++ [!B₁, B₁] := by
            rw [hu_eq, hL_eq, hn₁', repeatPair_succ_right, List.append_assoc]
          have hP'mod : u.length % 2 = a.val := hu_mod
          rw [hu_sp] at hP'mod
          have hblk := (blockAt_splice_left hP'mod hv_mod
            (U₀ := P₀ ++ repeatPair (!B₁) B₁ n₁')
            (p := !B₁) (q := B₁) (x := x) (y := y)).1
          rw [← hu_sp, show v.length / 2 + 1 + 1 = v.length / 2 + 2 by omega] at hblk
          exact hrem_sym.1 hblk
      · exfalso
        obtain ⟨n₂₁', hn₂₁'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₂₁ ≠ 0)
        have hu_sp : u =
          (P₀ ++ repeatPair (!B₁) B₁ n₁ ++ repeatPair B₁ (!B₁) n₂₁') ++ [B₁, !B₁] := by
          rw [hu_eq, hL_eq, hn₂₁', repeatPair_succ_right]; simp only [List.append_assoc]
        have hP'mod : u.length % 2 = a.val := hu_mod
        rw [hu_sp] at hP'mod
        have hbit_l := (blockAt_splice_left hP'mod hv_mod
          (U₀ := P₀ ++ repeatPair (!B₁) B₁ n₁ ++ repeatPair B₁ (!B₁) n₂₁')
          (p := B₁) (q := !B₁) (x := x) (y := y)).2
        rw [← hu_sp] at hbit_l
        have hbit_r : bitAt a (u ++ [x, y] ++ v) (2 * (v.length / 2 + 1) - 2) = !B₁ := by
          rcases hrem_sym.2 with h | h
          · rw [hbit_l] at h; exact absurd h hBne.symm
          · exact h
        rcases Nat.eq_zero_or_pos n₂₂ with hn22_0 | hn22_pos
        · have hn2pos : 0 < n₂ := by omega
          have hmem : (k₀, !B₁) ∈ spotsOfWord a w₀ := hmem_of_pos hn2pos
          have hmsp := (mem_spotsOfWord_iff.mp hmem).2.2
          have hbit_w0 : bitAt a w₀ (2 * k₀ - 2) = B₁ := by
            cases hB : B₁
            · have hm' := (isBlockSpot01_def a w₀ k₀).mp (by simpa [hB] using hmsp)
              rcases hm'.2.2 with h | h
              · have : B₁ = bitAt a w₀ (2 * k₀ - 1) :=
                rfl; rw [hB] at this; rw [h] at this; simp at this
              · rw [h]
            · have hm' := (isBlockSpot10_def a w₀ k₀).mp (by simpa [hB] using hmsp)
              rcases hm'.2.2 with h | h
              · have : B₁ = bitAt a w₀ (2 * k₀ - 1) :=
                rfl; rw [hB] at this; rw [h] at this; simp at this
              · rw [h]
          have hv0 : v = insertDownTo a w₀ mult (k₀ - 1) := by
            rw [hv_eq, hn22_0, repeatPair_zero, List.nil_append]
          have hb := bitAt_right_of_gap (a := a) (w₀ := w₀) (mult := mult) (u := u)
            (x := x) (y := y) hk01
          dsimp only at hb; rw [← hv0] at hb
          rw [hb, hbit_w0] at hbit_r
          exact hBne hbit_r
        · obtain ⟨n₂₂', hn₂₂'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₂₂ ≠ 0)
          have hv_sp : v = [B₁, !B₁] ++ (repeatPair B₁ (!B₁) n₂₂' ++
              insertDownTo a w₀ mult (k₀ - 1)) := by
            rw [hv_eq, hn₂₂', repeatPair_succ]; simp only [List.cons_append, List.nil_append]
          have hv_mod' : ([B₁, !B₁] ++ (repeatPair B₁ (!B₁) n₂₂' ++
              insertDownTo a w₀ mult (k₀ - 1))).length % 2 = 0 := by rw [← hv_sp]; exact hv_mod
          have hbr := bitAt_splice_right_pair (a := a) (u := u) (x := x) (y := y) hv_mod'
          rw [← hv_sp] at hbr
          rw [hbr] at hbit_r
          exact hBne hbit_r
  · obtain ⟨n₁₁, n₁₂, hn₁sum, rfl, rfl⟩ := repeatPair_split hLlen hP₁_eq
    rcases eq_or_ne Z B₁ with rfl | hZne
    · have hmem : (k₀, B₁) ∈ spotsOfWord a w₀ := by
        rcases Nat.eq_zero_or_pos n₁ with hn10 | hn1pos
        · have hn11 : n₁₁ = 0 := by omega
          exact hmem_B1_of_Lnil (by rw [hn11, repeatPair_zero]) rfl
        · exact hmem_of_pos hn1pos
      refine finish B₁ (Or.inl rfl) hmem ⟨fun _ ↦ ?_, fun h ↦ absurd h hBne⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
      rw [hR_eq, ← List.append_assoc,
        show repeatPair (!B₁) B₁ n₁₁ ++ [!B₁, B₁] ++ repeatPair (!B₁) B₁ n₁₂ =
          repeatPair (!B₁) B₁ (n₁ + 1) by
          rw [show [!B₁, B₁] = repeatPair (!B₁) B₁ 1 by rw [repeatPair_succ, repeatPair_zero],
            ← repeatPair_add, ← repeatPair_add, show n₁₁ + 1 + n₁₂ = n₁ + 1 by omega]]
    · obtain rfl : Z = !B₁ := by
        cases hB : bitAt a w₀ (2 * k₀ - 1) <;> cases Z <;> simp [B₁, hB] at hZne ⊢
      rcases Nat.eq_zero_or_pos n₁₂ with hn12_0 | hn12_pos
      · rw [hn12_0, repeatPair_zero, List.nil_append] at hR_eq
        have hn11 : n₁₁ = n₁ := by omega
        subst hn11
        have hmem : (k₀, !B₁) ∈ spotsOfWord a w₀ := by
          rcases Nat.eq_zero_or_pos n₂ with hn20 | hn2pos
          · have hR0 : R = [] := by rw [hR_eq, hn20, repeatPair_zero]
            have hbit_u : bitAt a (u ++ [x, y] ++ v) (2 * (v.length / 2 + 1) + 1) = B₁ := by
              rcases Nat.eq_zero_or_pos n₁ with hn10 | hn1pos
              · exact (hleft0 (by rw [hn10, repeatPair_zero])).1
              · obtain ⟨n₁', hn₁'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₁ ≠ 0)
                have hu_sp : u = (P₀ ++ repeatPair (!B₁) B₁ n₁') ++ [!B₁, B₁] := by
                  rw [hu_eq, hn₁', repeatPair_succ_right, List.append_assoc]
                have hP'mod : u.length % 2 = a.val := hu_mod
                rw [hu_sp] at hP'mod ⊢
                exact (blockAt_splice_left hP'mod hv_mod
                  (U₀ := P₀ ++ repeatPair (!B₁) B₁ n₁')
                  (p := !B₁) (q := B₁) (x := x) (y := y)).2
            have hbit_r : bitAt a (u ++ [x, y] ++ v) (2 * (v.length / 2 + 1) - 2) = B₁ := by
              rcases hrem_sym.2 with h | h
              · rw [hbit_u] at h; exact absurd h hBne
              · simpa using h
            have hbit_w0 : bitAt a w₀ (2 * k₀ - 2) = B₁ := by
              have hv0 : v = insertDownTo a w₀ mult (k₀ - 1) := by
                rw [hv_eq, hR0, List.nil_append]
              have hb := bitAt_right_of_gap (a := a) (w₀ := w₀) (mult := mult) (u := u)
                (x := x) (y := y) hk01
              dsimp only at hb; rw [← hv0] at hb; exact hb.symm.trans hbit_r
            refine mem_spotsOfWord_of_gap hk01 hk02 (!B₁) ?_ (Or.inr (by simp [hbit_w0]))
            intro hblk
            have := congrArg Prod.snd hblk; rw [blockAt_def] at this
            exact hBne this
          · exact hmem_of_pos hn2pos
        refine finish (!B₁) (Or.inr rfl) hmem ⟨fun h ↦ absurd h hBne.symm, fun _ ↦ ?_⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj hxy
        rw [hR_eq, Bool.not_not, List.append_assoc]
        rw [show ([B₁, !B₁] : List Bool) ++ repeatPair B₁ (!B₁) n₂ =
            repeatPair B₁ (!B₁) (n₂ + 1) by rw [repeatPair_succ]; rfl]
      · exfalso
        obtain ⟨n₁₂', hn₁₂'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₁₂ ≠ 0)
        have hv_sp : v = [!B₁, B₁] ++ (repeatPair (!B₁) B₁ n₁₂' ++
            repeatPair B₁ (!B₁) n₂ ++ insertDownTo a w₀ mult (k₀ - 1)) := by
          rw [hv_eq, hR_eq, hn₁₂', repeatPair_succ]
          simp only [List.append_assoc, List.cons_append, List.nil_append]
        have hv_mod' : ([!B₁, B₁] ++ (repeatPair (!B₁) B₁ n₁₂' ++
            repeatPair B₁ (!B₁) n₂ ++ insertDownTo a w₀ mult (k₀ - 1))).length % 2 = 0 := by
          rw [← hv_sp]; exact hv_mod
        have hbr := bitAt_splice_right_pair (a := a) (u := u) (x := x) (y := y) hv_mod'
        rw [← hv_sp] at hbr
        have hbit_u : bitAt a (u ++ [x, y] ++ v) (2 * (v.length / 2 + 1) + 1) = B₁ := by
          rcases Nat.eq_zero_or_pos n₁₁ with rfl | hn11_pos
          · exact (hleft0 (by simp)).1
          · obtain ⟨n₁₁', hn₁₁'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n₁₁ ≠ 0)
            have hu_sp : u = (P₀ ++ repeatPair (!B₁) B₁ n₁₁') ++ [!B₁, B₁] := by
              rw [hu_eq, hn₁₁', repeatPair_succ_right, List.append_assoc]
            have hP'mod : u.length % 2 = a.val := hu_mod
            rw [hu_sp] at hP'mod ⊢
            exact (blockAt_splice_left hP'mod hv_mod
              (U₀ := P₀ ++ repeatPair (!B₁) B₁ n₁₁')
              (p := !B₁) (q := B₁) (x := x) (y := y)).2
        rcases hrem_sym.2 with h | h
        · rw [hbit_u] at h; exact hBne h
        · rw [hbr] at h; exact hBne (by simpa using h.symm)

private lemma isRemovableBlock_bounds {a : Fin 2} {w : List Bool} {k : ℕ}
    (h : isRemovableBlock a w k) : 1 ≤ k ∧ k ≤ w.length / 2 := by
  rcases (isRemovableBlock_def a w k).mp h with h01 | h10
  · have hd := (isDeterminateBlock01_def a w k).mp ((isRemovableBlock01_def a w k).mp h01).1
    exact ⟨hd.1, hd.2.1⟩
  · have hd := (isDeterminateBlock10_def a w k).mp ((isRemovableBlock10_def a w k).mp h10).1
    exact ⟨hd.1, hd.2.1⟩

theorem exists_insertSpots_add_one_of_removeBlockAt {a : Fin 2} {w w₀ : List Bool}
    {mult : List ℕ} {k : ℕ} (hc : IsCanonWord a w) (hrem : isRemovableBlock a w k)
    (hc₀ : IsCanonWord a w₀) (hm : mult.length = (spotsOfWord a w₀).length)
    (hrem_eq : removeBlockAt w k = insertSpots a w₀ mult) :
    ∃ (idx : ℕ) (hidx : idx < mult.length),
      w = insertSpots a w₀ (mult.set idx (mult[idx] + 1)) := by
  obtain ⟨hk1, hkm⟩ := isRemovableBlock_bounds hrem
  obtain ⟨hsp, huv, hvlen⟩ := removeBlockAt_splice (a := a) hk1 hkm
  set u := w.take (w.length - 2 * k); set v := w.drop (w.length - 2 * (k - 1))
  set x := bitAt a w (2 * k); set y := bitAt a w (2 * k - 1)
  have hw_mod : w.length % 2 = a.val := ((isCanonWord_iff a w).mp hc).1
  have hv_mod : v.length % 2 = 0 := by omega
  have hu_mod : u.length % 2 = a.val := by
    have hlen := congrArg List.length hsp
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    have := a.isLt; omega
  have hw₀_mod := ((isCanonWord_iff a w₀).mp hc₀).1
  obtain ⟨u', hu_eq, hu'_mod⟩ : ∃ u', u = l0Prefix a w₀ ++ u' ∧ u'.length % 2 = 0 := by
    fin_cases a
    · exact ⟨u, by simp [l0Prefix_def], hu_mod⟩
    · have hpos0 : 0 < w₀.length := by simp at hw₀_mod; omega
      rcases u with _ | ⟨u₀, u'⟩
      · simp at hu_mod
      · have h1 := congrArg List.head? (huv.symm.trans (hrem_eq.trans (by
          rw [insertSpots_def, ← l0Prefix_def])))
        rw [l0Prefix_def, ite_eq_left ⟨rfl, hpos0⟩] at h1
        have hhead : u₀ = w₀[0]! := by simpa using h1
        refine ⟨u', ?_, by simp at hu_mod ⊢; omega⟩
        rw [l0Prefix_def, ite_eq_left ⟨rfl, hpos0⟩, hhead]; rfl
  have heq_tail : u' ++ v =
      gapPairs a w₀ mult (w₀.length / 2 + 1) ++ insertDownTo a w₀ mult (w₀.length / 2) := by
    have h1 := huv.symm.trans (hrem_eq.trans (by rw [insertSpots_def, ← l0Prefix_def]))
    rw [hu_eq, List.append_assoc, List.append_assoc] at h1
    exact List.append_cancel_left h1
  have aux : ∀ (j : ℕ), 1 ≤ j → j ≤ w₀.length / 2 →
      ∀ (R₀ : List Bool), R₀.length % 2 = 0 → R₀ ≠ [] →
        R₀ ++ v = insertDownTo a w₀ mult j → u = prefBelow a w₀ mult j ++ R₀ →
        ∃ (idx : ℕ) (hidx : idx < mult.length),
          w = insertSpots a w₀ (mult.set idx (mult[idx] + 1)) := by
    intro j; induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj1 hj2 R₀ hR₀m hR₀ne hdown hu_pref
      obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
      rw [insertDownTo_succ, List.append_assoc] at hdown
      rcases R₀ with _ | ⟨r₀, _ | ⟨r₁, L₀⟩⟩
      · exact absurd rfl hR₀ne
      · simp at hR₀m
      · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hdown
        rcases hdown with ⟨rfl, rfl, htail⟩
        have hL₀m : L₀.length % 2 = 0 := by simp at hR₀m ⊢; omega
        have hu_pref' : u = (if j' + 1 = w₀.length / 2 + 1 then l0Prefix a w₀
            else prefBelow a w₀ mult (j' + 1) ++
              [bitAt a w₀ (2 * (j' + 1)), bitAt a w₀ (2 * (j' + 1) - 1)]) ++ L₀ := by
          rw [ite_eq_right (by omega), hu_pref]; simp only [List.append_assoc, List.cons_append,
            List.nil_append]
        rcases even_split_append hL₀m (by simp) htail with
            ⟨R₁, hL₀_eq, hv_rec, hR₁m⟩ | ⟨R, hgap_eq, hv_eq, hRm⟩
        · by_cases hR₁nil : R₁ = []
          · subst hR₁nil; rw [List.append_nil] at hL₀_eq; rw [List.nil_append] at hv_rec
            exact exists_add_one_at_gap (R := []) hc hrem hsp hvlen hk1 hc₀ hm hj1 (by omega)
              hL₀m rfl (by rw [hL₀_eq, List.append_nil]) hu_pref'
              (by rw [Nat.add_sub_cancel, hv_rec, List.nil_append])
          · have hj'pos : 1 ≤ j' := by
              by_contra hlt; obtain rfl : j' = 0 := by omega
              simp only [insertDownTo_zero, List.nil_eq, List.append_eq_nil_iff] at hv_rec
              exact hR₁nil hv_rec.1
            have hu_next : u = prefBelow a w₀ mult j' ++ R₁ := by
              rw [prefBelow_succ_step a w₀ mult (by omega : j' < w₀.length / 2),
                hu_pref, hL₀_eq]
              simp only [List.append_assoc, List.cons_append, List.nil_append]
            exact ih j' (by omega) hj'pos (by omega) R₁ hR₁m hR₁nil hv_rec.symm hu_next
        · exact exists_add_one_at_gap hc hrem hsp hvlen hk1 hc₀ hm hj1 (by omega) hL₀m hRm
            hgap_eq.symm hu_pref' hv_eq
  rcases even_split_append hu'_mod (by simp) heq_tail with
      ⟨R₁, hu'_eq, hv_rec, hR₁m⟩ | ⟨R, hgap_eq, hv_eq, hRm⟩
  · by_cases hR₁nil : R₁ = []
    · subst hR₁nil; rw [List.append_nil] at hu'_eq; rw [List.nil_append] at hv_rec
      have hu_top : u = (if w₀.length / 2 + 1 = w₀.length / 2 + 1 then l0Prefix a w₀
          else prefBelow a w₀ mult (w₀.length / 2 + 1) ++
            [bitAt a w₀ (2 * (w₀.length / 2 + 1)), bitAt a w₀ (2 * (w₀.length / 2 + 1) - 1)]) ++
          u' := by
        rw [ite_eq_left rfl]; exact hu_eq
      exact exists_add_one_at_gap (R := []) hc hrem hsp hvlen hk1 hc₀ hm (by omega) le_rfl hu'_mod
        rfl (by rw [hu'_eq, List.append_nil]) hu_top (by rw [Nat.add_sub_cancel, hv_rec,
          List.nil_append])
    · have hm_pos : 1 ≤ w₀.length / 2 := by
        by_contra hlt; have hm0 : w₀.length / 2 = 0 := by omega
        rw [hm0, insertDownTo_zero] at hv_rec
        cases R₁ <;> simp at hv_rec; contradiction
      have hu_pref : u = prefBelow a w₀ mult (w₀.length / 2) ++ R₁ := by
        rw [hu_eq, hu'_eq, prefBelow_def, insertAbove_of_le _ _ _ le_rfl,
          List.append_nil, List.append_assoc]
      exact aux (w₀.length / 2) hm_pos le_rfl R₁ hR₁m hR₁nil hv_rec.symm hu_pref
  · have hu_top : u = (if w₀.length / 2 + 1 = w₀.length / 2 + 1 then l0Prefix a w₀
        else prefBelow a w₀ mult (w₀.length / 2 + 1) ++
          [bitAt a w₀ (2 * (w₀.length / 2 + 1)), bitAt a w₀ (2 * (w₀.length / 2 + 1) - 1)]) ++
        u' := by
      rw [ite_eq_left rfl]; exact hu_eq
    exact exists_add_one_at_gap hc hrem hsp hvlen hk1 hc₀ hm (by omega) le_rfl hu'_mod hRm
      hgap_eq.symm hu_top hv_eq

/-! ### 2. `ZeroZeroOneOneProp` Criterion, Surjectivity, and Uniqueness -/

private lemma not_zeroZeroOneOneProp_of_suffix_01 {P : List Bool} :
    ¬ ZeroZeroOneOneProp (P ++ [false, true]) := by
  intro hz
  have hi : P.length + 1 < (P ++ [false, true]).length := by simp
  have h0 : (P ++ [false, true])[P.length]! = false := by
    rw [getElem!_append_right' le_rfl, Nat.sub_self]; rfl
  have h1 : (P ++ [false, true])[P.length + 1]! = true := by
    rw [getElem!_append_right' (Nat.le_succ _), show P.length + 1 - P.length = 1 by omega]; rfl
  have h := (zeroZeroOneOneProp_def _).mp hz P.length hi h0 h1
  simp at h

private lemma not_zeroZeroOneOneProp_of_010 {P S : List Bool} :
    ¬ ZeroZeroOneOneProp (P ++ [false, true, false] ++ S) := by
  intro hz
  have hi : P.length + 1 < (P ++ [false, true, false] ++ S).length := by simp
  have h0 : (P ++ [false, true, false] ++ S)[P.length]! = false := by
    rw [List.append_assoc, getElem!_append_right' le_rfl, Nat.sub_self]; rfl
  have h1 : (P ++ [false, true, false] ++ S)[P.length + 1]! = true := by
    rw [List.append_assoc, getElem!_append_right' (Nat.le_succ _),
      show P.length + 1 - P.length = 1 by omega]; rfl
  have h2 : (P ++ [false, true, false] ++ S)[P.length + 2]! = false := by
    rw [List.append_assoc, getElem!_append_right' (by omega),
      show P.length + 2 - P.length = 2 by omega]; rfl
  have h := (zeroZeroOneOneProp_def _).mp hz P.length hi h0 h1
  rw [h2] at h; simp at h

private lemma not_zeroZeroOneOneProp_of_101 {P S : List Bool} :
    ¬ ZeroZeroOneOneProp (P ++ [true, false, true] ++ S) := by
  intro hz
  have hi : (P.length + 1) + 1 < (P ++ [true, false, true] ++ S).length := by simp; omega
  have hm1 : (P ++ [true, false, true] ++ S)[P.length + 1 - 1]! = true := by
    rw [List.append_assoc, Nat.add_sub_cancel, getElem!_append_right' le_rfl, Nat.sub_self]; rfl
  have h0 : (P ++ [true, false, true] ++ S)[P.length + 1]! = false := by
    rw [List.append_assoc, getElem!_append_right' (Nat.le_succ _),
      show P.length + 1 - P.length = 1 by omega]; rfl
  have h1 : (P ++ [true, false, true] ++ S)[(P.length + 1) + 1]! = true := by
    rw [List.append_assoc, getElem!_append_right' (by omega),
      show P.length + 1 + 1 - P.length = 2 by omega]; rfl
  have h := (zeroZeroOneOneProp_def _).mp hz (P.length + 1) hi h0 h1
  rw [hm1] at h; simp at h

/-- If `insertSpots a w₀ mult` satisfies `ZeroZeroOneOneProp`, then every spot multiplicity in
`mult` is `0`. -/
theorem not_zeroZeroOneOneProp_insertSpots_of_ne_zero {a : Fin 2} {w₀ : List Bool}
    (hc₀ : IsCanonWord a w₀) {mult : List ℕ} (hm : mult.length = (spotsOfWord a w₀).length)
    (hzero : ZeroZeroOneOneProp (insertSpots a w₀ mult)) :
    mult = List.replicate (spotsOfWord a w₀).length 0 := by
  by_contra hne
  have hex : ∃ idx, ∃ hidx : idx < mult.length, 0 < mult[idx] := by
    by_contra! hall
    apply hne
    refine List.ext_getElem (hm.trans (List.length_replicate).symm) fun i hi₁ _ ↦ ?_
    rw [List.getElem_replicate]
    exact Nat.eq_zero_of_le_zero (hall i hi₁)
  obtain ⟨idx, hidx, hpos⟩ := hex
  have his : idx < (spotsOfWord a w₀).length := hm ▸ hidx
  rcases hsp : (spotsOfWord a w₀)[idx] with ⟨k₀, b₀⟩
  have hmem := mem_spotsOfWord_iff.mp (hsp ▸ List.getElem_mem his)
  obtain ⟨hk01, hk02, hspot⟩ := hmem
  have hm_eq : multAtSpot a w₀ mult (k₀, b₀) = mult[idx] := by
    rw [← hsp, multAtSpot_getElem hm his]
  have hpos_m : 0 < multAtSpot a w₀ mult (k₀, b₀) := hm_eq.symm ▸ hpos
  have hsplit : ∃ P₀ S₀ : List Bool,
      insertSpots a w₀ mult = P₀ ++ gapPairs a w₀ mult k₀ ++ S₀ ∧
      (P₀ = [] → a = 0 ∧ k₀ = w₀.length / 2 + 1) ∧
      (P₀ ≠ [] → ∃ P₁, P₀ = P₁ ++ [bitAt a w₀ (2 * k₀ - 1)]) ∧
      (k₀ = 1 ↔ S₀ = []) ∧
      (2 ≤ k₀ → ∃ S₁, S₀ = [bitAt a w₀ (2 * k₀ - 2)] ++ S₁) := by
    have hw₀ := ((isCanonWord_iff a w₀).mp hc₀).1
    rcases eq_or_lt_of_le hk02 with htop | hlt
    · refine ⟨l0Prefix a w₀, insertDownTo a w₀ mult (k₀ - 1), ?_, ?_, ?_, ?_, ?_⟩
      · rw [insertSpots_def, ← l0Prefix_def, htop, Nat.add_sub_cancel]
      · intro hnil
        obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
        · exact ⟨rfl, htop⟩
        · have hpos0 : 0 < w₀.length := by simp at hw₀; omega
          simp [l0Prefix_def, hpos0] at hnil
      · intro hne
        obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
        · simp [l0Prefix_def] at hne
        · have hpos0 : 0 < w₀.length := by simp at hw₀; omega
          refine ⟨[], ?_⟩
          rw [l0Prefix_def, ite_eq_left ⟨rfl, hpos0⟩, List.nil_append, htop,
            show 2 * (w₀.length / 2 + 1) - 1 = w₀.length by simp at hw₀; omega,
            bitAt_eq_getElem! 1 w₀ (by omega) le_rfl, Nat.sub_self]
      · constructor
        · intro hk1; rw [hk1]; simp
        · intro hdown
          by_contra hk1_ne
          have hnil : insertDownTo a w₀ mult (k₀ - 1) ≠ [] := by
            rw [show k₀ - 1 = (k₀ - 2) + 1 by omega, insertDownTo_succ]; simp
          exact absurd hdown hnil
      · intro hk2
        refine ⟨bitAt a w₀ (2 * k₀ - 3) ::
          (gapPairs a w₀ mult (k₀ - 1) ++ insertDownTo a w₀ mult (k₀ - 2)), ?_⟩
        rw [show k₀ - 1 = (k₀ - 2) + 1 by omega, insertDownTo_succ,
          show 2 * (k₀ - 2 + 1) = 2 * k₀ - 2 by omega,
          show 2 * k₀ - 2 - 1 = 2 * k₀ - 3 by omega]
        simp only [List.cons_append, List.nil_append]
    · have hle : k₀ ≤ w₀.length / 2 := Nat.lt_succ_iff.mp hlt
      refine ⟨prefBelow a w₀ mult k₀ ++ [bitAt a w₀ (2 * k₀), bitAt a w₀ (2 * k₀ - 1)],
          insertDownTo a w₀ mult (k₀ - 1), ?_, fun h ↦ by simp at h, ?_, ?_, ?_⟩
      · rw [insertSpots_split a w₀ mult hle,
          show k₀ = (k₀ - 1) + 1 by omega, insertDownTo_succ, Nat.sub_add_cancel hk01]
        simp only [List.append_assoc]
      · intro _
        exact ⟨prefBelow a w₀ mult k₀ ++ [bitAt a w₀ (2 * k₀)], by simp [List.append_assoc]⟩
      · constructor
        · intro hk1; rw [hk1]; simp
        · intro hdown
          by_contra hk1_ne
          have hnil : insertDownTo a w₀ mult (k₀ - 1) ≠ [] := by
            rw [show k₀ - 1 = (k₀ - 2) + 1 by omega, insertDownTo_succ]; simp
          exact absurd hdown hnil
      · intro hk2
        refine ⟨bitAt a w₀ (2 * k₀ - 3) ::
          (gapPairs a w₀ mult (k₀ - 1) ++ insertDownTo a w₀ mult (k₀ - 2)), ?_⟩
        rw [show k₀ - 1 = (k₀ - 2) + 1 by omega, insertDownTo_succ,
          show 2 * (k₀ - 2 + 1) = 2 * k₀ - 2 by omega,
          show 2 * k₀ - 2 - 1 = 2 * k₀ - 3 by omega]
        simp only [List.cons_append, List.nil_append]
  obtain ⟨P₀, S₀, heq, hP0_nil, hP0_ne, hS0_nil, hS0_ge⟩ := hsplit
  have hzero' : ZeroZeroOneOneProp (P₀ ++ gapPairs a w₀ mult k₀ ++ S₀) := heq ▸ hzero
  set c := multAtSpot a w₀ mult (k₀, false)
  set d := multAtSpot a w₀ mult (k₀, true)
  cases b₀
  · obtain ⟨d', hd'⟩ : ∃ c', c = c' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hspot10 : isBlockSpot10 a w₀ k₀ := by simpa using hspot
    cases hb1 : bitAt a w₀ (2 * k₀ - 1)
    · have hgap_eq : gapPairs a w₀ mult k₀ =
          [true, false] ++ (repeatPair true false d' ++ repeatPair false true d) := by
        rw [gapPairs_def, ite_eq_left hb1]
        change repeatPair true false c ++ repeatPair false true d = _
        rw [hd', repeatPair_succ]; simp
      have hP0_nonnil : P₀ ≠ [] := by
        intro hnil
        obtain ⟨rfl, rfl⟩ := hP0_nil hnil
        have htop : bitAt 0 w₀ (2 * (w₀.length / 2 + 1) - 1) = true := by
          have hw0m := ((isCanonWord_iff 0 w₀).mp hc₀).1
          simp only [Fin.val_zero] at hw0m
          exact bitAt_top_zero_odd (by omega)
        rw [htop] at hb1; simp at hb1
      obtain ⟨P₁, rfl⟩ := hP0_ne hP0_nonnil
      rw [hb1, hgap_eq] at hzero'
      exact not_zeroZeroOneOneProp_of_010
        (P := P₁) (S := repeatPair true false d' ++ repeatPair false true d ++ S₀)
        (by simpa [List.append_assoc] using hzero')
    · have hb0 : bitAt a w₀ (2 * k₀ - 2) = true := by
        rcases ((isBlockSpot10_def a w₀ k₀).mp hspot10).2.2 with h | h
        · rw [hb1] at h; simp at h
        · exact h
      have hk2 : 2 ≤ k₀ := by
        by_contra hlt; obtain rfl : k₀ = 1 := by omega
        simp at hb0
      obtain ⟨S₁, rfl⟩ := hS0_ge hk2
      have hgap_eq : gapPairs a w₀ mult k₀ =
          (repeatPair false true d ++ repeatPair true false d') ++ [true, false] := by
        rw [gapPairs_def, ite_eq_right (by rw [hb1]; decide)]
        change repeatPair false true d ++ repeatPair true false c = _
        rw [hd', repeatPair_succ_right]; simp [List.append_assoc]
      rw [hb0, hgap_eq] at hzero'
      exact not_zeroZeroOneOneProp_of_101
        (P := P₀ ++ repeatPair false true d ++ repeatPair true false d') (S := S₁)
        (by simpa [List.append_assoc] using hzero')
  · obtain ⟨d', hd'⟩ : ∃ d', d = d' + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
    have hspot01 : isBlockSpot01 a w₀ k₀ := by simpa using hspot
    cases hb1 : bitAt a w₀ (2 * k₀ - 1)
    · have hb0 : bitAt a w₀ (2 * k₀ - 2) = false := by
        rcases ((isBlockSpot01_def a w₀ k₀).mp hspot01).2.2 with h | h
        · rw [hb1] at h; simp at h
        · exact h
      have hgap_eq : gapPairs a w₀ mult k₀ =
          (repeatPair true false c ++ repeatPair false true d') ++ [false, true] := by
        rw [gapPairs_def, ite_eq_left hb1]
        change repeatPair true false c ++ repeatPair false true d = _
        rw [hd', repeatPair_succ_right]; simp [List.append_assoc]
      rcases Nat.eq_or_lt_of_le hk01 with rfl | hk2
      · have hS0 : S₀ = [] := hS0_nil.mp rfl
        rw [hS0, List.append_nil, hgap_eq] at hzero'
        exact not_zeroZeroOneOneProp_of_suffix_01
          (P := P₀ ++ repeatPair true false c ++ repeatPair false true d')
          (by simpa [List.append_assoc] using hzero')
      · obtain ⟨S₁, rfl⟩ := hS0_ge (by omega)
        rw [hb0, hgap_eq] at hzero'
        exact not_zeroZeroOneOneProp_of_010
          (P := P₀ ++ repeatPair true false c ++ repeatPair false true d') (S := S₁)
          (by simpa [List.append_assoc] using hzero')
    · have hgap_eq : gapPairs a w₀ mult k₀ =
          [false, true] ++ (repeatPair false true d' ++ repeatPair true false c) := by
        rw [gapPairs_def, ite_eq_right (by rw [hb1]; decide)]
        change repeatPair false true d ++ repeatPair true false c = _
        rw [hd', repeatPair_succ]; simp
      have hP0_nonnil : P₀ ≠ [] := by
        intro hnil
        obtain ⟨rfl, rfl⟩ := hP0_nil hnil
        exact not_isBlockSpot01_zero_top ((isCanonWord_iff 0 w₀).mp hc₀).1 hspot01
      obtain ⟨P₁, rfl⟩ := hP0_ne hP0_nonnil
      rw [hb1, hgap_eq] at hzero'
      exact not_zeroZeroOneOneProp_of_101
        (P := P₁) (S := repeatPair false true d' ++ repeatPair true false c ++ S₀)
        (by simpa [List.append_assoc] using hzero')

/-- Every canonical word `w` is obtained via `insertSpots a w₀ mult` from a canonical
`ZeroZeroOneOneProp` word `w₀` and a matching multiplicity vector `mult`. -/
theorem insertSpots_surj_on_canon {a : Fin 2} :
    ∀ (n : ℕ) {w : List Bool}, w.length ≤ n → IsCanonWord a w →
      ∃ (w₀ : List Bool) (mult : List ℕ),
        IsCanonWord a w₀ ∧ ZeroZeroOneOneProp w₀ ∧
          mult.length = (spotsOfWord a w₀).length ∧ w = insertSpots a w₀ mult := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro w hlen hc
    by_cases hz : ZeroZeroOneOneProp w
    · exact ⟨w, List.replicate (spotsOfWord a w).length 0, hc, hz, List.length_replicate,
        (insertSpots_zero ((isCanonWord_iff a w).mp hc).1).symm⟩
    · obtain ⟨k, hrem⟩ : ∃ k, isRemovableBlock a w k := by
        by_contra! hnoR
        exact hz ((noRemovable_iff_zeroZeroOneOneProp hc).mp hnoR)
      obtain ⟨hk1, hkm⟩ := isRemovableBlock_bounds hrem
      have hlen_rem := removeBlockAt_length hk1 hkm
      have hc_rem := isCanonWord_removeBlockAt hc hrem
      obtain ⟨w₀, mult, hc₀, hz₀, hm, hrem_eq⟩ :=
        ih (removeBlockAt w k).length (by omega) le_rfl hc_rem
      obtain ⟨idx, hidx, hw_eq⟩ :=
        exists_insertSpots_add_one_of_removeBlockAt hc hrem hc₀ hm hrem_eq
      exact ⟨w₀, mult.set idx (mult[idx] + 1), hc₀, hz₀, by simp [hm], hw_eq⟩

private lemma list_sum_set_lt {l : List ℕ} {idx : ℕ} (hidx : idx < l.length) (hpos : 0 < l[idx]) :
    (l.set idx (l[idx] - 1)).sum < l.sum := by
  induction idx generalizing l with
  | zero =>
    rcases l with _ | ⟨x, xs⟩
    · simp at hidx
    · simp only [List.set_cons_zero, List.sum_cons, List.getElem_cons_zero] at hpos ⊢; omega
  | succ i ih =>
    rcases l with _ | ⟨x, xs⟩
    · simp at hidx
    · simp only [List.set_cons_succ, List.sum_cons, List.getElem_cons_succ] at hpos ⊢
      have := ih (l := xs) (by simp at hidx; omega) hpos
      omega

private lemma getElem_le_sum_list : ∀ (l : List ℕ) (i : ℕ) (hi : i < l.length), l[i] ≤ l.sum
  | _ :: _, 0, _ => by simp
  | _ :: xs, i + 1, hi => by
    have := getElem_le_sum_list xs i (by simp at hi; omega)
    simp; omega

/-- Uniqueness of `(w₀, mult)` in `insertSpots a w₀ mult` for canonical `ZeroZeroOneOneProp`
words `w₀`. -/
theorem insertSpots_unique {a : Fin 2} :
    ∀ (s : ℕ) {w₁ w₂ : List Bool} {mult₁ mult₂ : List ℕ},
      mult₁.sum ≤ s →
      IsCanonWord a w₁ → ZeroZeroOneOneProp w₁ → mult₁.length = (spotsOfWord a w₁).length →
      IsCanonWord a w₂ → ZeroZeroOneOneProp w₂ → mult₂.length = (spotsOfWord a w₂).length →
      insertSpots a w₁ mult₁ = insertSpots a w₂ mult₂ →
      w₁ = w₂ ∧ mult₁ = mult₂ := by
  intro s; induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro w₁ w₂ mult₁ mult₂ hs hc₁ hz₁ hm₁ hc₂ hz₂ hm₂ heq
    rcases Nat.eq_zero_or_pos mult₁.sum with h0 | hpos
    · have hm1z : mult₁ = List.replicate (spotsOfWord a w₁).length 0 := by
        refine List.ext_getElem (hm₁.trans (List.length_replicate).symm) fun i hi _ ↦ ?_
        rw [List.getElem_replicate]
        have hle := getElem_le_sum_list mult₁ i hi
        omega
      have hw1 : insertSpots a w₁ mult₁ = w₁ := by
        rw [hm1z, insertSpots_zero ((isCanonWord_iff a w₁).mp hc₁).1]
      have hz2' : ZeroZeroOneOneProp (insertSpots a w₂ mult₂) := by rw [← heq, hw1]; exact hz₁
      have hm2z : mult₂ = List.replicate (spotsOfWord a w₂).length 0 :=
        not_zeroZeroOneOneProp_insertSpots_of_ne_zero hc₂ hm₂ hz2'
      have hw2 : insertSpots a w₂ mult₂ = w₂ := by
        rw [hm2z, insertSpots_zero ((isCanonWord_iff a w₂).mp hc₂).1]
      have hw_eq : w₁ = w₂ := by rw [← hw1, heq, hw2]
      refine ⟨hw_eq, ?_⟩
      rw [hm1z, hm2z, hw_eq]
    · have hne1 : mult₁ ≠ List.replicate (spotsOfWord a w₁).length 0 := by
        intro heq1
        have hsum0 : mult₁.sum = 0 := by simp [heq1]
        omega
      have hnotz : ¬ ZeroZeroOneOneProp (insertSpots a w₁ mult₁) := fun hz ↦
        hne1 (not_zeroZeroOneOneProp_insertSpots_of_ne_zero hc₁ hm₁ hz)
      have hc_ins : IsCanonWord a (insertSpots a w₁ mult₁) := isCanonWord_insertSpots hc₁ mult₁
      obtain ⟨k, hrem1⟩ : ∃ k, isRemovableBlock a (insertSpots a w₁ mult₁) k := by
        by_contra! hnoR
        exact hnotz ((noRemovable_iff_zeroZeroOneOneProp hc_ins).mp hnoR)
      have hrem2 : isRemovableBlock a (insertSpots a w₂ mult₂) k := heq ▸ hrem1
      obtain ⟨idx₁, hidx₁, hpos₁, hstep₁⟩ := removeBlockAt_insertSpots hc₁ hz₁ hm₁ hrem1
      obtain ⟨idx₂, hidx₂, hpos₂, hstep₂⟩ := removeBlockAt_insertSpots hc₂ hz₂ hm₂ hrem2
      have hlt : (mult₁.set idx₁ (mult₁[idx₁] - 1)).sum < s := by
        have := list_sum_set_lt hidx₁ hpos₁; omega
      have hstep_eq : insertSpots a w₁ (mult₁.set idx₁ (mult₁[idx₁] - 1)) =
          insertSpots a w₂ (mult₂.set idx₂ (mult₂[idx₂] - 1)) := by
        rw [← hstep₁, heq, hstep₂]
      obtain ⟨hw_eq, _⟩ := ih _ hlt le_rfl hc₁ hz₁ (by simp [hm₁]) hc₂ hz₂ (by simp [hm₂]) hstep_eq
      subst hw_eq
      exact ⟨rfl, insertSpots_injective heq hm₁ hm₂⟩

/-! ### 3. Canonical Block-Removal Algorithm, Confluence, and Figure 6 -/

/-- Finds the index `k ∈ {1, ..., w.length / 2}` of a removable block in `w`, if one exists. -/
def firstRemovableBlock (a : Fin 2) (w : List Bool) : Option ℕ :=
  ((List.range (w.length / 2)).map (· + 1)).find? fun k ↦ decide (isRemovableBlock a w k)

theorem firstRemovableBlock_def (a : Fin 2) (w : List Bool) :
    firstRemovableBlock a w =
      ((List.range (w.length / 2)).map (· + 1)).find? fun k ↦ decide (isRemovableBlock a w k) :=
  (rfl)

theorem isRemovableBlock_of_firstRemovableBlock_eq_some {a : Fin 2} {w : List Bool} {k : ℕ}
    (h : firstRemovableBlock a w = some k) :
    1 ≤ k ∧ k ≤ w.length / 2 ∧ isRemovableBlock a w k := by
  rw [firstRemovableBlock_def, List.find?_eq_some_iff_append] at h
  obtain ⟨hk, _, _, hs, _⟩ := h
  have hmem : k ∈ (List.range (w.length / 2)).map (· + 1) := by
    rw [hs]; simp
  rw [List.mem_map] at hmem
  obtain ⟨j, hj, rfl⟩ := hmem
  rw [List.mem_range] at hj
  exact ⟨by omega, by omega, of_decide_eq_true hk⟩

theorem firstRemovableBlock_eq_none_iff {a : Fin 2} {w : List Bool} :
    firstRemovableBlock a w = none ↔ ∀ k, ¬ isRemovableBlock a w k := by
  rw [firstRemovableBlock_def, List.find?_eq_none]
  refine ⟨fun h k hk ↦ ?_, fun h k hk ↦ ?_⟩
  · obtain ⟨hk1, hkm⟩ := isRemovableBlock_bounds hk
    have hmem : k ∈ (List.range (w.length / 2)).map (· + 1) :=
      List.mem_map.mpr ⟨k - 1, List.mem_range.mpr (by omega), by omega⟩
    exact absurd (decide_eq_true hk) (h k hmem)
  · simp [h k]

/-- Repeatedly removes removable `01` and `10` blocks from `w` until none remain. -/
def removeRemovableBlocks (a : Fin 2) (w : List Bool) : List Bool :=
  match h : firstRemovableBlock a w with
  | none => w
  | some k =>
    have hk := isRemovableBlock_of_firstRemovableBlock_eq_some h
    have _hlt : (removeBlockAt w k).length < w.length := by
      have := removeBlockAt_length hk.1 hk.2.1; omega
    removeRemovableBlocks a (removeBlockAt w k)
termination_by w.length

theorem removeRemovableBlocks_of_none {a : Fin 2} {w : List Bool}
    (h : firstRemovableBlock a w = none) : removeRemovableBlocks a w = w := by
  conv_lhs => rw [removeRemovableBlocks]
  split <;> simp_all

theorem removeRemovableBlocks_of_some {a : Fin 2} {w : List Bool} {k : ℕ}
    (h : firstRemovableBlock a w = some k) :
    removeRemovableBlocks a w = removeRemovableBlocks a (removeBlockAt w k) := by
  conv_lhs => rw [removeRemovableBlocks]
  split <;> simp_all

/-- Multi-step removable-block reduction relation: `IsRemovableSeq a w w'` holds when `w'` is
reached from `w` by zero or more applications of `removeBlockAt` at removable blocks. -/
inductive IsRemovableSeq (a : Fin 2) : List Bool → List Bool → Prop
  | refl (w : List Bool) : IsRemovableSeq a w w
  | step {w w' : List Bool} (k : ℕ) (hrem : isRemovableBlock a w k)
      (hrest : IsRemovableSeq a (removeBlockAt w k) w') : IsRemovableSeq a w w'

theorem isRemovableSeq_trans {a : Fin 2} {w₁ w₂ w₃ : List Bool}
    (h12 : IsRemovableSeq a w₁ w₂) (h23 : IsRemovableSeq a w₂ w₃) :
    IsRemovableSeq a w₁ w₃ := by
  induction h12 with
  | refl => exact h23
  | step k hrem _ ih => exact IsRemovableSeq.step k hrem (ih h23)

theorem isCanonWord_of_isRemovableSeq {a : Fin 2} {w w' : List Bool}
    (hc : IsCanonWord a w) (hseq : IsRemovableSeq a w w') : IsCanonWord a w' := by
  induction hseq with
  | refl => exact hc
  | step k hrem _ ih => exact ih (isCanonWord_removeBlockAt hc hrem)

theorem reduceZeroOne_of_isRemovableSeq {a : Fin 2} {w w' : List Bool}
    (hseq : IsRemovableSeq a w w') : reduceZeroOne w' = reduceZeroOne w := by
  induction hseq with
  | refl => rfl
  | step k hrem _ ih => exact ih.trans (reduceZeroOne_removeBlockAt hrem)

theorem isRemovableSeq_removeRemovableBlocks (a : Fin 2) (w : List Bool) :
    IsRemovableSeq a w (removeRemovableBlocks a w) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w with
  | ind n ih =>
    cases h : firstRemovableBlock a w with
    | none =>
      rw [removeRemovableBlocks_of_none h]
      exact IsRemovableSeq.refl w
    | some k =>
      have hk := isRemovableBlock_of_firstRemovableBlock_eq_some h
      have hlen := removeBlockAt_length hk.1 hk.2.1
      rw [removeRemovableBlocks_of_some h]
      exact IsRemovableSeq.step k hk.2.2
        (ih (removeBlockAt w k).length (by omega) _ rfl)

theorem zeroZeroOneOneProp_removeRemovableBlocks {a : Fin 2} {w : List Bool}
    (hc : IsCanonWord a w) : ZeroZeroOneOneProp (removeRemovableBlocks a w) := by
  induction hn : w.length using Nat.strong_induction_on generalizing w hc with
  | ind n ih =>
    cases h : firstRemovableBlock a w with
    | none =>
      rw [removeRemovableBlocks_of_none h]
      exact (noRemovable_iff_zeroZeroOneOneProp hc).mp (firstRemovableBlock_eq_none_iff.mp h)
    | some k =>
      have hk := isRemovableBlock_of_firstRemovableBlock_eq_some h
      have hlen := removeBlockAt_length hk.1 hk.2.1
      rw [removeRemovableBlocks_of_some h]
      exact ih (removeBlockAt w k).length (by omega) (isCanonWord_removeBlockAt hc hk.2.2) rfl

theorem isCanonWord_removeRemovableBlocks {a : Fin 2} {w : List Bool} (hc : IsCanonWord a w) :
    IsCanonWord a (removeRemovableBlocks a w) :=
  isCanonWord_of_isRemovableSeq hc (isRemovableSeq_removeRemovableBlocks a w)

theorem reduceZeroOne_removeRemovableBlocks (a : Fin 2) (w : List Bool) :
    reduceZeroOne (removeRemovableBlocks a w) = reduceZeroOne w :=
  reduceZeroOne_of_isRemovableSeq (isRemovableSeq_removeRemovableBlocks a w)

private lemma eq_of_isRemovableSeq_insertSpots {a : Fin 2} {w₀ w' : List Bool}
    (hc₀ : IsCanonWord a w₀) (hz₀ : ZeroZeroOneOneProp w₀)
    {w : List Bool} (hseq : IsRemovableSeq a w w') (hz' : ZeroZeroOneOneProp w') :
    ∀ (mult : List ℕ), mult.length = (spotsOfWord a w₀).length →
      w = insertSpots a w₀ mult → w' = w₀ := by
  induction hseq with
  | refl u =>
    intro mult hm hu
    rw [hu] at hz'
    have hmz := not_zeroZeroOneOneProp_insertSpots_of_ne_zero hc₀ hm hz'
    rw [hu, hmz, insertSpots_zero ((isCanonWord_iff a w₀).mp hc₀).1]
  | @step u w' k hrem hrest ih =>
    intro mult hm hu
    rw [hu] at hrem
    obtain ⟨idx, hidx, _, hstep⟩ := removeBlockAt_insertSpots hc₀ hz₀ hm hrem
    exact ih hz' (mult.set idx (mult[idx] - 1)) (by simp [hm]) (by rw [hu, hstep])

/-- Confluence / order-independence of block removal: any sequence of removable-block deletions
from a canonical word `w` ending at a `ZeroZeroOneOneProp` word `w'` (equivalently, one with no
removable blocks) reaches `removeRemovableBlocks a w`. -/
theorem eq_removeRemovableBlocks_of_isRemovableSeq {a : Fin 2} {w w' : List Bool}
    (hc : IsCanonWord a w) (hseq : IsRemovableSeq a w w') (hz' : ZeroZeroOneOneProp w') :
    w' = removeRemovableBlocks a w := by
  obtain ⟨w₀, mult, hc₀, hz₀, hm, hw⟩ := insertSpots_surj_on_canon w.length le_rfl hc
  have h1 := eq_of_isRemovableSeq_insertSpots hc₀ hz₀ hseq hz' mult hm hw
  have h2 := eq_of_isRemovableSeq_insertSpots hc₀ hz₀
    (isRemovableSeq_removeRemovableBlocks a w) (zeroZeroOneOneProp_removeRemovableBlocks hc)
    mult hm hw
  exact h1.trans h2.symm

/-- `removeRemovableBlocks a` recovers `w₀` from `insertSpots a w₀ mult`. -/
theorem removeRemovableBlocks_eq_of_insertSpots {a : Fin 2} {w₀ : List Bool}
    (hc₀ : IsCanonWord a w₀) (hz₀ : ZeroZeroOneOneProp w₀)
    {mult : List ℕ} (hm : mult.length = (spotsOfWord a w₀).length) :
    removeRemovableBlocks a (insertSpots a w₀ mult) = w₀ :=
  eq_of_isRemovableSeq_insertSpots hc₀ hz₀
    (isRemovableSeq_removeRemovableBlocks a _)
    (zeroZeroOneOneProp_removeRemovableBlocks (isCanonWord_insertSpots hc₀ mult))
    mult hm rfl

private def removeBlockSeq (a : Fin 2) (u : List Bool) : List ℕ → Option (List Bool)
  | [] => some u
  | k :: ks => if isRemovableBlock a u k then removeBlockSeq a (removeBlockAt u k) ks else none

private lemma isRemovableSeq_of_removeBlockSeq {a : Fin 2} :
    ∀ (ks : List ℕ) (u v : List Bool),
      removeBlockSeq a u ks = some v → IsRemovableSeq a u v
  | [], u, v, h => by
    simp only [removeBlockSeq, Option.some.injEq] at h
    rw [h]
    exact IsRemovableSeq.refl v
  | k :: ks, u, v, h => by
    simp only [removeBlockSeq] at h
    split_ifs at h with hk
    exact IsRemovableSeq.step k hk (isRemovableSeq_of_removeBlockSeq ks _ v h)

/-- Verification of Figure 6 (`fig.removingBlocks`, §6) on $\lambda = (15, 10, 6, 3, 2, 1, 1)$:
both the canonical `removeRemovableBlocks` outputs and the exact two-stage parallel reduction
sequences match $p_{R_a\uplus D_a}(\lambda)$. -/
theorem witness_example_removingBlocks :
    let p0 : List Bool :=
      [false, false, true, false, true, false, false, true, false, true, true, false,
       true, false, false, true, false, false, true, false, true, true, false, true]
    let p0_mid : List Bool :=
      [false, false, true, false, false, true, true, false, false, false, true, true]
    let p0_end : List Bool :=
      [false, false, false, true, true, false, false, false, true, true]
    let p1 : List Bool :=
      [false, false, true, false, true, false, false, true, false, false, true, false,
       false, false, true, false, false, false, true, false, true]
    let p1_mid : List Bool :=
      [false, false, true, false, false, false, false, false, false, false, true]
    let p1_end : List Bool :=
      [false, false, false, false, false, false, false]
    removeRemovableBlocks 0 p0 = p0_end ∧
    removeRemovableBlocks 1 p1 = p1_end ∧
    IsRemovableSeq 0 p0 p0_mid ∧
    IsRemovableSeq 0 p0_mid p0_end ∧
    IsRemovableSeq 1 p1 p1_mid ∧
    IsRemovableSeq 1 p1_mid p1_end := by
  dsimp only
  let p0 : List Bool :=
    [false, false, true, false, true, false, false, true, false, true, true, false,
     true, false, false, true, false, false, true, false, true, true, false, true]
  let p0_mid : List Bool :=
    [false, false, true, false, false, true, true, false, false, false, true, true]
  let p0_end : List Bool :=
    [false, false, false, true, true, false, false, false, true, true]
  let p1 : List Bool :=
    [false, false, true, false, true, false, false, true, false, false, true, false,
     false, false, true, false, false, false, true, false, true]
  let p1_mid : List Bool :=
    [false, false, true, false, false, false, false, false, false, false, true]
  let p1_end : List Bool :=
    [false, false, false, false, false, false, false]
  have hp0_seq1 : IsRemovableSeq 0 p0 p0_mid := by
    refine isRemovableSeq_of_removeBlockSeq [11, 9, 7, 5, 3, 1] p0 p0_mid ?_
    simp only [removeBlockSeq, removeBlockAt_def, isRemovableBlock_def, isRemovableBlock01_def,
      isRemovableBlock10_def, isDeterminateBlock01_def, isDeterminateBlock10_def,
      blockAt_def, bitAt_def, groundBit_def]
    decide
  have hp0_seq2 : IsRemovableSeq 0 p0_mid p0_end := by
    refine isRemovableSeq_of_removeBlockSeq [5] p0_mid p0_end ?_
    simp only [removeBlockSeq, removeBlockAt_def, isRemovableBlock_def, isRemovableBlock01_def,
      isRemovableBlock10_def, isDeterminateBlock01_def, isDeterminateBlock10_def,
      blockAt_def, bitAt_def, groundBit_def]
    decide
  have hp1_seq1 : IsRemovableSeq 1 p1 p1_mid := by
    refine isRemovableSeq_of_removeBlockSeq [10, 7, 6, 4, 2] p1 p1_mid ?_
    simp only [removeBlockSeq, removeBlockAt_def, isRemovableBlock_def, isRemovableBlock01_def,
      isRemovableBlock10_def, isDeterminateBlock01_def, isDeterminateBlock10_def,
      blockAt_def, bitAt_def, groundBit_def]
    decide
  have hp1_seq2 : IsRemovableSeq 1 p1_mid p1_end := by
    refine isRemovableSeq_of_removeBlockSeq [5, 1] p1_mid p1_end ?_
    simp only [removeBlockSeq, removeBlockAt_def, isRemovableBlock_def, isRemovableBlock01_def,
      isRemovableBlock10_def, isDeterminateBlock01_def, isDeterminateBlock10_def,
      blockAt_def, bitAt_def, groundBit_def]
    decide
  have hc0 : IsCanonWord 0 p0 :=
    (isCanonWord_iff 0 p0).mpr ⟨by decide, fun ⟨t, ht⟩ ↦ by simp [p0] at ht⟩
  have hc1 : IsCanonWord 1 p1 :=
    (isCanonWord_iff 1 p1).mpr ⟨by decide, fun ⟨t, ht⟩ ↦ by simp [p1] at ht⟩
  have hz0 : ZeroZeroOneOneProp p0_end := by
    rw [show p0_end = doubleZeroOne [false, false, true, false, false, true] by
      simp only [doubleZeroOne_cons_false_false, doubleZeroOne_cons_false_true,
        doubleZeroOne_nil]; rfl]
    exact zeroZeroOneOneProp_doubleZeroOne _
  have hz1 : ZeroZeroOneOneProp p1_end := by
    rw [show p1_end = doubleZeroOne [false, false, false, false, false, false, false] by
      simp only [doubleZeroOne_cons_false_false, doubleZeroOne_cons_false_singleton]; rfl]
    exact zeroZeroOneOneProp_doubleZeroOne _
  refine ⟨?_, ?_, hp0_seq1, hp0_seq2, hp1_seq1, hp1_seq2⟩
  · exact (eq_removeRemovableBlocks_of_isRemovableSeq hc0
      (isRemovableSeq_trans hp0_seq1 hp0_seq2) hz0).symm
  · exact (eq_removeRemovableBlocks_of_isRemovableSeq hc1
      (isRemovableSeq_trans hp1_seq1 hp1_seq2) hz1).symm

end Papers.arxiv_2605_30806

