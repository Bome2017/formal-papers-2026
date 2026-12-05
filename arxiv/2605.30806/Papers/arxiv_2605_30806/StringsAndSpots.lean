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


public import Papers.arxiv_2605_30806.StringsAndSpotsBase

/-!
# Bit Strings for $R_a(\lambda) \uplus D_a(\lambda)$, Blocks, Spots, and Strings

Formalizes §4, §5.1, and the spot-structure analysis of §5.2 of Miyazawa–Takagi
(arXiv:2605.30806v1):
1. The doubled bit strings $p_{R_a \uplus D_a}(\lambda)$ (`pRPlusDWord`) and
   $p'_{R_a \uplus D_a}(\lambda)$ (`pPrimeRPlusDWord`), their length, crystal weight, left-energy,
   and `ZeroZeroOneOneProp` identities, together with `witness_example_R_a_plus_D_a`.
2. Right-aligned 2-bit blocks (`blockAt`), `01`- and `10`-spots (`isBlockSpot01`,
   `isBlockSpot10`), maximal strings (`IsString`, `stringsOfWord`), the 4-type classification
   (`isString_blocks_form`), the string left-energy formula (`stringLeftEnergy_eq`,
   `leftEnergyWord_zero_eq_sum_strings`, `leftEnergyWord_one_eq_sum_strings`), and the spinon
   count identity (`count_false_sub_count_true_eq_spinons`).
3. Exact spot structure (`spotsAtGap`, `spotsOfWord`) on canonical `ZeroZeroOneOneProp` words:
   `#strings = n`, `2n + a` alternating spots (`spotsOfWord_length`, `spotsOfWord_alternates`),
   and `spotsOfWord_nodup`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2605_30806

open YoungDiagram Finset
open scoped BigOperators

private lemma bitAt_eq_getElem! (a : Fin 2) (w : List Bool) {j : ℕ}
    (hj1 : 1 ≤ j) (hj2 : j ≤ w.length) : bitAt a w j = w[w.length - j]! := by
  rw [bitAt_of_mem a w hj1 hj2, getElem!_pos w (w.length - j) (by omega)]

private lemma bitAt_gt_zero_even {w : List Bool} {k : ℕ} (hk : w.length < 2 * k) :
    bitAt 0 w (2 * k) = false := by
  rw [bitAt_of_gt 0 w hk, groundBit_pos 0 (by omega),
    decide_eq_false (by simp only [Fin.val_zero]; omega)]

private lemma bitAt_gt_zero_odd {w : List Bool} {k : ℕ} (hk : w.length < 2 * k - 1) :
    bitAt 0 w (2 * k - 1) = true := by
  rw [bitAt_of_gt 0 w hk, groundBit_pos 0 (by omega),
    decide_eq_true (by simp only [Fin.val_zero]; omega)]

private lemma bitAt_gt_one_even {w : List Bool} {k : ℕ} (hk : w.length < 2 * k) :
    bitAt 1 w (2 * k) = true := by
  rw [bitAt_of_gt 1 w hk, groundBit_pos 1 (by omega),
    decide_eq_true (by simp only [Fin.val_one]; omega)]

private lemma bitAt_gt_one_odd {w : List Bool} {k : ℕ} (hk : w.length < 2 * k - 1) :
    bitAt 1 w (2 * k - 1) = false := by
  rw [bitAt_of_gt 1 w hk, groundBit_pos 1 (by omega),
    decide_eq_false (by simp only [Fin.val_one]; omega)]


private lemma bits_of_no_spot01 {a : Fin 2} {w : List Bool} {k : ℕ}
    (hk : 1 ≤ k) (hno : blockAt a w k ≠ (false, true)) (hns : ¬ isBlockSpot01 a w k) :
    bitAt a w (2 * k - 1) = false ∧ bitAt a w (2 * k - 2) = true := by
  rw [isBlockSpot01_def] at hns; by_contra h
  exact hns ⟨hk, hno, by cases bitAt a w (2 * k - 1) <;> cases bitAt a w (2 * k - 2) <;> simp_all⟩


/-! ### 3. Spots structure for `ZeroZeroOneOneProp` words -/

/-- Spots emitted at gap `k` (immediately to the right of block `B_k`) in left-to-right order;
`false` represents a `10`-spot and `true` represents a `01`-spot. -/
def spotsAtGap (a : Fin 2) (w : List Bool) (k : ℕ) : List (ℕ × Bool) :=
  let s10 := if isBlockSpot10 a w k then [(k, false)] else []
  let s01 := if isBlockSpot01 a w k then [(k, true)] else []
  if bitAt a w (2 * k - 1) = false then s10 ++ s01 else s01 ++ s10

theorem spotsAtGap_def (a : Fin 2) (w : List Bool) (k : ℕ) :
    spotsAtGap a w k =
      let s10 := if isBlockSpot10 a w k then [(k, false)] else []
      let s01 := if isBlockSpot01 a w k then [(k, true)] else []
      if bitAt a w (2 * k - 1) = false then s10 ++ s01 else s01 ++ s10 := (rfl)

/-- Concatenation of `spotsAtGap a w k` for `k` descending from `m` down to `1`. -/
def spotsDownTo (a : Fin 2) (w : List Bool) : ℕ → List (ℕ × Bool)
  | 0 => []
  | m + 1 => spotsAtGap a w (m + 1) ++ spotsDownTo a w m

@[simp] theorem spotsDownTo_zero (a : Fin 2) (w : List Bool) :
    spotsDownTo a w 0 = [] := (rfl)

@[simp] theorem spotsDownTo_succ (a : Fin 2) (w : List Bool) (m : ℕ) :
    spotsDownTo a w (m + 1) = spotsAtGap a w (m + 1) ++ spotsDownTo a w m := (rfl)

/-- Ordered list of all `10`- and `01`-spots in `w` from left (`k = w.length / 2 + 1`) to right
(`k = 1`). -/
def spotsOfWord (a : Fin 2) (w : List Bool) : List (ℕ × Bool) :=
  spotsDownTo a w (w.length / 2 + 1)

theorem spotsOfWord_def (a : Fin 2) (w : List Bool) :
    spotsOfWord a w = spotsDownTo a w (w.length / 2 + 1) := (rfl)

private lemma mem_spotsAtGap_iff (a : Fin 2) (w : List Bool) (k : ℕ) (x : ℕ × Bool) :
    x ∈ spotsAtGap a w k ↔
      (x = (k, false) ∧ isBlockSpot10 a w k) ∨ (x = (k, true) ∧ isBlockSpot01 a w k) := by
  rw [spotsAtGap_def]; dsimp only
  split_ifs <;> simp only [List.mem_append, List.mem_cons, List.not_mem_nil] <;> tauto

private lemma spotsAtGap_nodup (a : Fin 2) (w : List Bool) (k : ℕ) :
    (spotsAtGap a w k).Nodup := by
  rw [spotsAtGap_def]; dsimp only
  by_cases h10 : isBlockSpot10 a w k <;> by_cases h01 : isBlockSpot01 a w k <;>
    cases bitAt a w (2 * k - 1) <;> simp [h10, h01]

private lemma mem_spotsDownTo_iff (a : Fin 2) (w : List Bool) (m : ℕ) (x : ℕ × Bool) :
    x ∈ spotsDownTo a w m ↔
      1 ≤ x.1 ∧ x.1 ≤ m ∧ (if x.2 then isBlockSpot01 a w x.1 else isBlockSpot10 a w x.1) := by
  induction m with
  | zero => simp; omega
  | succ m ih =>
    rw [spotsDownTo_succ, List.mem_append, mem_spotsAtGap_iff, ih]
    rcases x with ⟨k, b⟩
    refine ⟨fun h ↦ ?_, fun ⟨hk1, hk2, hsp⟩ ↦ ?_⟩
    · rcases h with (⟨h, h10⟩ | ⟨h, h01⟩) | ⟨hk1, hk2, hsp⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨by omega, le_rfl, h10⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨by omega, le_rfl, h01⟩
      · exact ⟨hk1, by omega, hsp⟩
    · rcases eq_or_ne k (m + 1) with rfl | hne
      · left; cases b <;> [left; right] <;> exact ⟨rfl, hsp⟩
      · right; exact ⟨hk1, by omega, hsp⟩

private lemma spotsDownTo_nodup (a : Fin 2) (w : List Bool) (m : ℕ) :
    (spotsDownTo a w m).Nodup := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [spotsDownTo_succ, List.nodup_append]
    refine ⟨spotsAtGap_nodup a w (m + 1), ih, fun x hx1 y hx2 hxy ↦ ?_⟩
    subst hxy; rw [mem_spotsAtGap_iff] at hx1; rw [mem_spotsDownTo_iff] at hx2
    rcases hx1 with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> dsimp only at hx2 <;> omega

theorem spotsOfWord_nodup (a : Fin 2) (w : List Bool) : (spotsOfWord a w).Nodup :=
  spotsDownTo_nodup a w (w.length / 2 + 1)

theorem mem_spotsOfWord_iff {a : Fin 2} {w : List Bool} {k : ℕ} {b : Bool} :
    (k, b) ∈ spotsOfWord a w ↔
      1 ≤ k ∧ k ≤ w.length / 2 + 1 ∧
        (if b then isBlockSpot01 a w k else isBlockSpot10 a w k) :=
  mem_spotsDownTo_iff a w (w.length / 2 + 1) (k, b)

theorem isString_len_le_two_of_zeroZeroOneOneProp {a : Fin 2} {w : List Bool}
    (hcanon : IsCanonWord a w) (hz : ZeroZeroOneOneProp w) {u v : ℕ}
    (huv : (u, v) ∈ stringsOfWord a w) :
    u ≤ v + 1 ∧
      (u = v + 1 ↔ blockAt a w (v + 1) = (false, false) ∧ blockAt a w v = (true, true)) := by
  have hs := mem_stringsOfWord_iff.mp huv
  obtain ⟨hv1, hvu, hu, hno, hns, hL, hR⟩ := isString_iff_boundaries.mp hs
  have hz_at : ∀ (h2u : 2 * (v + 1) ≤ w.length),
      bitAt a w (2 * v + 1) = false → bitAt a w (2 * v) = true →
      bitAt a w (2 * (v + 1)) = false ∧ bitAt a w (2 * v - 1) = true := by
    intro h2u h21 h20; let i := w.length - (2 * v + 1)
    have h := (zeroZeroOneOneProp_def w).mp hz i (by omega)
      (by rwa [← bitAt_eq_getElem! a w (by omega) (by omega)])
      (by rw [show i + 1 = w.length - 2 * v by omega,
        ← bitAt_eq_getElem! a w (by omega) (by omega)]; exact h20)
    exact ⟨by rw [bitAt_eq_getElem! a w (by omega) h2u,
        show w.length - 2 * (v + 1) = i - 1 by omega]; exact h.2.2.1,
      by rw [bitAt_eq_getElem! a w (by omega) (by omega),
        show w.length - (2 * v - 1) = i + 2 by omega]; exact h.2.2.2⟩
  have hle : u ≤ v + 1 := by
    by_contra hgt
    have hm := (isString_blocks_form hs).1 (v + 1) (by omega) (by omega)
    have hv := ((isString_blocks_form hs).2.1 (by omega)).2
    have h22 : bitAt a w (2 * (v + 1)) = true := by simpa [blockAt_def] using congrArg Prod.fst hm
    have h21 : bitAt a w (2 * v + 1) = false := by
      simpa [blockAt_def, show 2 * (v + 1) - 1 = 2 * v + 1 by omega] using congrArg Prod.snd hm
    have h20 : bitAt a w (2 * v) = true := by
      rcases hv with h | h <;> simpa [blockAt_def] using congrArg Prod.fst h
    have hp := (hz_at (by omega) h21 h20).1; rw [h22] at hp; simp at hp
  refine ⟨hle, ⟨fun heq ↦ ?_, fun ⟨hb1, hb2⟩ ↦ ?_⟩⟩
  · subst heq; have hforms := (isString_blocks_form hs).2.1 (by omega)
    have h21 : bitAt a w (2 * v + 1) = false := by rcases hforms.1 with h | h <;>
      simpa [blockAt_def, show 2 * (v + 1) - 1 = 2 * v + 1 by omega] using congrArg Prod.snd h
    have h20 : bitAt a w (2 * v) = true := by
      rcases hforms.2 with h | h <;> simpa [blockAt_def] using congrArg Prod.fst h
    obtain ⟨hp, hn⟩ := hz_at (by omega) h21 h20
    rw [blockAt_def, blockAt_def]
    exact ⟨Prod.ext hp (by simpa [show 2 * (v + 1) - 1 = 2 * v + 1 by omega] using h21),
      Prod.ext h20 hn⟩
  · by_contra hne; have huv_eq : u = v := by omega
    rcases hR with hu_top | hblk01 | hsp01
    · have hmod := ((isCanonWord_iff a w).mp hcanon).1; rw [huv_eq] at hu_top; rw [hu_top] at hb1
      obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
      · have h2 := bitAt_gt_zero_odd (w := w) (k := w.length / 2 + 1) (by omega)
        rw [blockAt_def, h2] at hb1; simp at hb1
      · have h1 := bitAt_gt_one_even (w := w) (k := w.length / 2 + 1) (by omega)
        rw [blockAt_def, h1] at hb1; simp at hb1
    · rw [huv_eq, hb1] at hblk01; simp at hblk01
    · rw [huv_eq, isBlockSpot01_def] at hsp01
      have h1 := congrArg Prod.snd hb1; have h2 := congrArg Prod.fst hb2
      simp only [blockAt_def, show 2 * (v + 1) - 1 = 2 * v + 1 by omega] at h1 h2
      rcases hsp01.2.2 with h | h <;>
        [rw [show 2 * (v + 1) - 1 = 2 * v + 1 by omega, h1] at h;
         rw [show 2 * (v + 1) - 2 = 2 * v by omega, h2] at h] <;> simp at h

private lemma stringsOfWord_length_eq_filter_card (a : Fin 2) (w : List Bool) :
    (stringsOfWord a w).length =
      ((Ico 1 (w.length / 2 + 1)).filter (isBlockSpot01 a w)).card := by
  have aux : ∀ l : List (ℕ × ℕ), l.Pairwise (fun x y ↦ y.1 < x.2) →
      (∀ x ∈ l, x.2 ≤ x.1) → (l.map Prod.snd).Nodup := by
    intro l hpw hle; induction l with
    | nil => simp
    | cons p t ih =>
      rw [List.pairwise_cons] at hpw; rw [List.map_cons, List.nodup_cons]
      refine ⟨fun hm ↦ ?_, ih hpw.2 fun x hx ↦ hle x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨q, hq, _⟩ := List.mem_map.mp hm
      have := hpw.1 q hq; have := hle q (List.mem_cons_of_mem _ hq); omega
  have hnodup := aux (stringsOfWord a w) (stringsOfWord_pairwise a w)
    fun x hx ↦ (stringsOfWord_bounds a w x hx).2.1
  rw [← List.length_map Prod.snd, ← List.toFinset_card_of_nodup hnodup]
  congr 1; ext k
  simp only [List.mem_toFinset, List.mem_map, Prod.exists, Finset.mem_filter, Finset.mem_Ico]
  refine ⟨fun ⟨u, v, huv, heq⟩ ↦ ?_, fun ⟨⟨hk1, hk2⟩, hsp⟩ ↦ ?_⟩
  · subst v; have hs := isString_iff_boundaries.mp (mem_stringsOfWord_iff.mp huv)
    refine ⟨⟨hs.1, by omega⟩, ?_⟩
    rw [isBlockSpot01_def]
    rcases hs.2.2.2.2.2.1 with rfl | hblk | hsp
    · exact ⟨le_rfl, hs.2.2.2.1 1 le_rfl hs.2.1, Or.inr (by simp)⟩
    · refine ⟨hs.1, hs.2.2.2.1 k le_rfl hs.2.1, Or.inr ?_⟩
      simpa [blockAt_def, show 2 * (k - 1) = 2 * k - 2 by omega] using congrArg Prod.fst hblk
    · exact (isBlockSpot01_def a w _).mp hsp
  · have hblk : blockAt a w k ≠ (false, true) := ((isBlockSpot01_def a w k).mp hsp).2.1
    by_contra! hnot
    obtain ⟨⟨u, v⟩, huv, hv, hu⟩ := by_contra fun hno ↦
      hblk ((blockAt_eq_zero_one_of_not_in_strings hk1 (by omega)).mp hno)
    rcases eq_or_ne v k with hvk | hne
    · exact hnot u v huv hvk
    · exact ((isString_def a w u v).mp (mem_stringsOfWord_iff.mp huv)).2.2.2.2.1 k
        (by omega) hu hsp

private lemma card_not_spot01_eq_numZeroOne {a : Fin 2} {w : List Bool}
    (hcanon : IsCanonWord a w) :
    ((Ico 1 (w.length / 2 + 1)).filter (fun k ↦ ¬ isBlockSpot01 a w k)).card = numZeroOne w := by
  obtain ⟨hmod, hno⟩ := (isCanonWord_iff a w).mp hcanon
  let m := w.length / 2; have hlen : w.length = 2 * m + a.val := by omega
  let t := (range (w.length - 1)).filter (fun i ↦ hRight w[i]! w[i + 1]! = 1)
  have hget : ∀ j, 1 ≤ j → j ≤ w.length → w[w.length - j]! = bitAt a w j :=
    fun j hj1 hj2 ↦ (bitAt_eq_getElem! a w hj1 hj2).symm
  have hnum : numZeroOne w = t.card := by
    rw [numZeroOne_def, ← sum_filter_add_sum_filter_not (range (w.length - 1))
      (fun i ↦ hRight w[i]! w[i + 1]! = 1)]
    have h1 : ∑ i ∈ t, hRight w[i]! w[i + 1]! = t.card := by
      rw [card_eq_sum_ones]; exact sum_congr rfl fun i hi ↦ (mem_filter.mp hi).2
    have h0 : ∑ i ∈ (range (w.length - 1)).filter (fun i ↦ ¬ hRight w[i]! w[i + 1]! = 1),
        hRight w[i]! w[i + 1]! = 0 := sum_eq_zero fun i hi ↦ by
      have hne := (mem_filter.mp hi).2
      cases hx : w[i]! <;> cases hy : w[i + 1]! <;> rw [hx, hy] at hne <;> simp_all
    change _ = t.card; rw [show (range (w.length - 1)).filter _ = t from rfl, h1, h0, add_zero]
  have hi_pair : ∀ i ∈ t, 1 ≤ i ∧ i + 1 < w.length ∧ w[i]! = false ∧ w[i + 1]! = true := by
    intro i hi; simp only [t, mem_filter, mem_range] at hi
    have h01 : w[i]! = false ∧ w[i + 1]! = true := by
      cases hx : w[i]! <;> cases hy : w[i + 1]! <;> rw [hx, hy] at hi <;> simp_all
    have hipos : 1 ≤ i := by
      by_contra hi0; obtain rfl : i = 0 := by omega
      rcases w with _ | ⟨x, _ | ⟨y, u⟩⟩
      · simp at hi
      · simp at hi
      · simp only [Nat.zero_add, List.getElem!_cons_zero, List.getElem!_cons_succ] at h01
        exact absurd ⟨u, h01.1 ▸ h01.2 ▸ rfl⟩ hno
    exact ⟨hipos, by omega, h01.1, h01.2⟩
  rw [hnum]; refine Finset.card_nbij'
    (fun k ↦ if bitAt a w (2 * k - 1) then w.length - 2 * k else w.length - (2 * k - 1))
    (fun i ↦ (w.length - i + 1) / 2) ?_ ?_ (fun k hk ↦ by
      simp only [mem_coe, mem_filter, mem_Ico] at hk; dsimp only; split_ifs <;> omega) ?_
  · intro k hk; simp only [mem_coe, mem_filter, mem_Ico] at hk
    obtain ⟨⟨hk1, hkm⟩, hns⟩ := hk; dsimp only
    by_cases h1 : bitAt a w (2 * k - 1) = true
    · rw [ite_eq_left h1]
      have hblk : blockAt a w k = (false, true) := by_contra fun hne ↦
        hns ((isBlockSpot01_def a w k).mpr ⟨hk1, hne, Or.inl h1⟩)
      have hw0 : w[w.length - 2 * k]! = false := by
        rw [hget _ (by omega) (by omega)]; simpa [blockAt_def] using congrArg Prod.fst hblk
      have hw1 : w[w.length - 2 * k + 1]! = true := by
        rw [show w.length - 2 * k + 1 = w.length - (2 * k - 1) by omega,
          hget _ (by omega) (by omega)]; exact h1
      simp only [mem_coe, t, mem_filter, mem_range, hw0, hw1, hRight_false_true]
      exact ⟨by omega, trivial⟩
    · have h1f : bitAt a w (2 * k - 1) = false := Bool.eq_false_iff.mpr h1
      rw [ite_eq_right (by rw [h1f]; decide)]
      have hne : blockAt a w k ≠ (false, true) := fun h ↦ by
        have := congrArg Prod.snd h; simp [blockAt_def, h1f] at this
      have hbits := bits_of_no_spot01 hk1 hne hns
      have hk2 : 2 ≤ k := by
        by_contra hlt; obtain rfl : k = 1 := by omega
        simp at hbits
      have hw0 : w[w.length - (2 * k - 1)]! = false := by
        rw [hget _ (by omega) (by omega)]; exact hbits.1
      have hw1 : w[w.length - (2 * k - 1) + 1]! = true := by
        rw [show w.length - (2 * k - 1) + 1 = w.length - (2 * k - 2) by omega,
          hget _ (by omega) (by omega)]; exact hbits.2
      simp only [mem_coe, t, mem_filter, mem_range, hw0, hw1, hRight_false_true]
      exact ⟨by omega, trivial⟩
  · intro i hi; obtain ⟨hipos, hi1, hw0, hw1⟩ := hi_pair i (mem_coe.mp hi)
    have hlen_m : w.length / 2 = m := by omega
    let j := w.length - i; have hj : 2 ≤ j ∧ j ≤ 2 * m := by have := a.2; omega
    let k := (j + 1) / 2; have hk_bounds : 1 ≤ k ∧ k < w.length / 2 + 1 := by omega
    refine mem_coe.mpr (mem_filter.mpr ⟨mem_Ico.mpr hk_bounds, ?_⟩)
    rcases Nat.mod_two_eq_zero_or_one j with hev | hodd
    · have hb1 : bitAt a w (2 * k) = false := by
        rw [← hget _ (by omega) (by omega), show w.length - 2 * k = i by omega]; exact hw0
      have hb2 : bitAt a w (2 * k - 1) = true := by
        rw [← hget _ (by omega) (by omega), show w.length - (2 * k - 1) = i + 1 by omega]
        exact hw1
      rw [isBlockSpot01_def, blockAt_def]
      intro hsp; exact hsp.2.1 (Prod.ext hb1 hb2)
    · have hb1 : bitAt a w (2 * k - 1) = false := by
        rw [← hget _ (by omega) (by omega), show w.length - (2 * k - 1) = i by omega]; exact hw0
      have hb2 : bitAt a w (2 * k - 2) = true := by
        rw [← hget _ (by omega) (by omega), show w.length - (2 * k - 2) = i + 1 by omega]
        exact hw1
      rw [isBlockSpot01_def]
      rintro ⟨_, _, hdisj⟩
      rcases hdisj with h | h <;> [rw [hb1] at h; rw [hb2] at h] <;> simp at h
  · intro i hi; obtain ⟨hipos, hi1, hw0, hw1⟩ := hi_pair i (mem_coe.mp hi)
    let j := w.length - i; have hj : 2 ≤ j ∧ j ≤ 2 * m := by have := a.2; omega
    let k := (j + 1) / 2; dsimp only
    rcases Nat.mod_two_eq_zero_or_one j with hev | hodd
    · have hb : bitAt a w (2 * k - 1) = true := by
        rw [← hget _ (by omega) (by omega), show w.length - (2 * k - 1) = i + 1 by omega]
        exact hw1
      rw [ite_eq_left hb]; omega
    · have hb : bitAt a w (2 * k - 1) = false := by
        rw [← hget _ (by omega) (by omega), show w.length - (2 * k - 1) = i by omega]; exact hw0
      rw [ite_eq_right (by rw [hb]; decide)]; omega

theorem stringsOfWord_length_of_zeroZeroOneOneProp {a : Fin 2} {w : List Bool}
    (hcanon : IsCanonWord a w) (hz : ZeroZeroOneOneProp w) :
    (stringsOfWord a w).length = (collapseDoubleZeroOne w).length / 2 := by
  have h1 := stringsOfWord_length_eq_filter_card a w
  have h2 := card_not_spot01_eq_numZeroOne hcanon
  have hsum := Finset.card_filter_add_card_filter_not (s := Ico 1 (w.length / 2 + 1))
    (isBlockSpot01 a w)
  rw [Nat.card_Ico, Nat.add_sub_cancel] at hsum
  have hlen := length_doubleZeroOne (collapseDoubleZeroOne w)
  have hmod := length_doubleZeroOne_mod_two (collapseDoubleZeroOne w)
  rw [doubleZeroOne_collapseDoubleZeroOne hz] at hlen hmod
  rw [← numZeroOne_doubleZeroOne (collapseDoubleZeroOne w),
    doubleZeroOne_collapseDoubleZeroOne hz] at hlen
  have hw := ((isCanonWord_iff a w).mp hcanon).1; omega

private lemma not_triple_010 {a : Fin 2} {w : List Bool} (hz : ZeroZeroOneOneProp w)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ w.length / 2) :
    ¬ (bitAt a w (2 * k) = false ∧ bitAt a w (2 * k - 1) = true ∧
      bitAt a w (2 * k - 2) = false) := by
  intro ⟨hb2, hb1, hb0⟩; let i := w.length - 2 * k
  have h := (zeroZeroOneOneProp_def w).mp hz i (by omega)
    (by rwa [← bitAt_eq_getElem! a w (by omega) (by omega)])
    (by rw [show i + 1 = w.length - (2 * k - 1) by omega,
      ← bitAt_eq_getElem! a w (by omega) (by omega)]; exact hb1)
  have hn := h.2.2.2
  rw [show i + 2 = w.length - (2 * k - 2) by omega,
    ← bitAt_eq_getElem! a w (by omega) (by omega), hb0] at hn; simp at hn

private lemma not_triple_101 {a : Fin 2} {w : List Bool} (hz : ZeroZeroOneOneProp w)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ w.length / 2) :
    ¬ (bitAt a w (2 * k) = true ∧ bitAt a w (2 * k - 1) = false ∧
      bitAt a w (2 * k - 2) = true) := by
  intro ⟨hb2, hb1, hb0⟩
  have hk2' : 2 ≤ k := by
    by_contra hlt; obtain rfl : k = 1 := by omega
    simp at hb0
  let i := w.length - (2 * k - 1)
  have h := (zeroZeroOneOneProp_def w).mp hz i (by omega)
    (by rwa [← bitAt_eq_getElem! a w (by omega) (by omega)])
    (by rw [show i + 1 = w.length - (2 * k - 2) by omega,
      ← bitAt_eq_getElem! a w (by omega) (by omega)]; exact hb0)
  have hp := h.2.2.1
  rw [show i - 1 = w.length - 2 * k by omega,
    ← bitAt_eq_getElem! a w (by omega) (by omega), hb2] at hp; simp at hp

private lemma spotsAtGap_eq_table_of_le (a : Fin 2) {w : List Bool} (hz : ZeroZeroOneOneProp w)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k ≤ w.length / 2) :
    spotsAtGap a w k =
      match bitAt a w (2 * k), bitAt a w (2 * k - 2) with
      | false, false => [(k, false), (k, true)]
      | false, true => [(k, false)]
      | true, false => [(k, true)]
      | true, true => [(k, true), (k, false)] := by
  have h010 := not_triple_010 (a := a) hz hk1 hk2
  have h101 := not_triple_101 (a := a) hz hk1 hk2
  rw [spotsAtGap_def]; dsimp only
  simp only [isBlockSpot10_def, isBlockSpot01_def, blockAt_def, hk1, true_and]
  cases h2 : bitAt a w (2 * k) <;> cases h1 : bitAt a w (2 * k - 1) <;>
    cases h0 : bitAt a w (2 * k - 2) <;> simp_all

private lemma spotsAtGap_top_eq_zero {w : List Bool} (hw : w.length % 2 = 0) :
    spotsAtGap 0 w (w.length / 2 + 1) =
      if bitAt 0 w (2 * (w.length / 2)) then [(w.length / 2 + 1, false)] else [] := by
  rw [spotsAtGap_def]; dsimp only; rw [ite_eq_right (not_isBlockSpot01_zero_top hw)]
  have h10 : isBlockSpot10 0 w (w.length / 2 + 1) ↔ bitAt 0 w (2 * (w.length / 2)) = true := by
    rw [isBlockSpot10_zero_top_iff hw]
    rcases w with _ | ⟨x, _ | ⟨y, u⟩⟩
    · simp
    · simp at hw
    · have hlen : 2 * ((x :: y :: u).length / 2) = (x :: y :: u).length := by simp at hw ⊢; omega
      rw [bitAt_eq_getElem! 0 (x :: y :: u) (by simp; omega) (by omega),
        show (x :: y :: u).length - 2 * ((x :: y :: u).length / 2) = 0 by omega]; simp
  rw [bitAt_gt_zero_odd (w := w) (k := w.length / 2 + 1) (by omega)]
  simp only [Bool.true_eq_false, ↓reduceIte, List.nil_append]
  by_cases hb : bitAt 0 w (2 * (w.length / 2)) = true
  · rw [ite_eq_left (h10.mpr hb), ite_eq_left hb]
  · rw [ite_eq_right (by rw [h10]; exact hb), ite_eq_right hb]

private lemma spotsAtGap_top_eq_one {w : List Bool} (hw : IsCanonWord 1 w) :
    spotsAtGap 1 w (w.length / 2 + 1) =
      if bitAt 1 w (2 * (w.length / 2)) then
        [(w.length / 2 + 1, true), (w.length / 2 + 1, false)]
      else [(w.length / 2 + 1, true)] := by
  obtain ⟨hmod, hno⟩ := (isCanonWord_iff 1 w).mp hw
  rw [spotsAtGap_def]; dsimp only; rw [ite_eq_left (isBlockSpot01_one_top hw)]
  rcases w with _ | ⟨x, _ | ⟨y, u⟩⟩
  · simp at hmod
  · have h10 : ¬ isBlockSpot10 1 [x] 1 := by
      simpa using (isBlockSpot10_one_top_iff hmod).not.mpr (by simp)
    simp only [List.length_singleton, Nat.reduceDiv, Nat.zero_add, Nat.mul_one,
      Nat.add_one_sub_one, Nat.mul_zero, h10, ↓reduceIte, List.nil_append, List.append_nil,
      bitAt_zero, Bool.false_eq_true]
    split_ifs <;> rfl
  · have h2m : 2 * ((x :: y :: u).length / 2) = (x :: y :: u).length - 1 := by
      simp at hmod ⊢; omega
    have hb2 : bitAt 1 (x :: y :: u) (2 * ((x :: y :: u).length / 2)) = y := by
      rw [bitAt_eq_getElem! 1 (x :: y :: u) (by simp; omega) (by omega),
        show (x :: y :: u).length - 2 * ((x :: y :: u).length / 2) = 1 by omega]; rfl
    have hb1 : bitAt 1 (x :: y :: u) (2 * ((x :: y :: u).length / 2 + 1) - 1) = x := by
      rw [bitAt_eq_getElem! 1 (x :: y :: u) (by simp; omega) (by omega),
        show (x :: y :: u).length - (2 * ((x :: y :: u).length / 2 + 1) - 1) = 0 by omega]; rfl
    simp only [isBlockSpot10_one_top_iff hmod, hb1, hb2]
    cases x <;> cases y <;> first | exact absurd ⟨u, rfl⟩ hno | simp

theorem spotsAtGap_eq_table {a : Fin 2} {w : List Bool}
    (hcanon : IsCanonWord a w) (hz : ZeroZeroOneOneProp w) {k : ℕ}
    (hk1 : 1 ≤ k) (hk2 : k ≤ w.length / 2 + 1) :
    spotsAtGap a w k =
      if k ≤ w.length / 2 then
        match bitAt a w (2 * k), bitAt a w (2 * k - 2) with
        | false, false => [(k, false), (k, true)]
        | false, true => [(k, false)]
        | true, false => [(k, true)]
        | true, true => [(k, true), (k, false)]
      else if a = 0 then
        if bitAt 0 w (2 * (w.length / 2)) then [(k, false)] else []
      else
        if bitAt 1 w (2 * (w.length / 2)) then [(k, true), (k, false)] else [(k, true)] := by
  by_cases hk : k ≤ w.length / 2
  · rw [ite_eq_left hk, spotsAtGap_eq_table_of_le a hz hk1 hk]; rfl
  · obtain rfl : k = w.length / 2 + 1 := by omega
    rw [ite_eq_right hk]
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
    · rw [ite_eq_left rfl, spotsAtGap_top_eq_zero ((isCanonWord_iff 0 w).mp hcanon).1]
    · rw [ite_eq_right (by decide), spotsAtGap_top_eq_one hcanon]

private def IsAltChain (s e : Bool) (l : List (ℕ × Bool)) : Prop :=
  ∃ h : 0 < l.length, l[0].2 = s ∧ l[l.length - 1].2 = e ∧
    ∀ i (hi : i + 1 < l.length), l[i + 1].2 = !(l[i].2)

private lemma isAltChain_append {s₁ e₁ s₂ e₂ : Bool} {l₁ l₂ : List (ℕ × Bool)}
    (h1 : IsAltChain s₁ e₁ l₁) (h2 : IsAltChain s₂ e₂ l₂) (hlink : s₂ = !e₁) :
    IsAltChain s₁ e₂ (l₁ ++ l₂) := by
  obtain ⟨hl1, hs1, he1, halt1⟩ := h1; obtain ⟨hl2, hs2, he2, halt2⟩ := h2
  refine ⟨by rw [List.length_append]; omega, ?_, ?_, fun i hi ↦ ?_⟩
  · rw [List.getElem_append_left hl1]; exact hs1
  · rw [List.getElem_append_right (by rw [List.length_append]; omega)]
    simp only [show (l₁ ++ l₂).length - 1 - l₁.length = l₂.length - 1 by
      rw [List.length_append]; omega, he2]
  · rw [List.length_append] at hi
    by_cases hi1 : i + 1 < l₁.length
    · rw [List.getElem_append_left hi1, List.getElem_append_left (by omega)]; exact halt1 i hi1
    · by_cases heq : i + 1 = l₁.length
      · rw [List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
        simp only [show i + 1 - l₁.length = 0 by omega]
        simp only [show i = l₁.length - 1 by omega, hs2, hlink, he1]
      · rw [List.getElem_append_right (by omega), List.getElem_append_right (by omega)]
        simp only [show i + 1 - l₁.length = (i - l₁.length) + 1 by omega]
        exact halt2 (i - l₁.length) (by omega)

private lemma spotsDownTo_alt (a : Fin 2) {w : List Bool} (hz : ZeroZeroOneOneProp w)
    {m : ℕ} (hm1 : 1 ≤ m) (hm2 : m ≤ w.length / 2) :
    IsAltChain (bitAt a w (2 * m)) true (spotsDownTo a w m) := by
  induction m, hm1 using Nat.le_induction with
  | base =>
    rw [spotsDownTo_succ, spotsDownTo_zero, List.append_nil,
      spotsAtGap_eq_table_of_le a hz le_rfl hm2, show 2 * 1 - 2 = 0 by rfl, bitAt_zero]
    cases bitAt a w (2 * 1) <;>
      exact ⟨by simp, rfl, rfl, fun i hi ↦ by rcases i with _ | i <;> simp at hi ⊢⟩
  | succ k hk1 ih =>
    rw [spotsDownTo_succ]
    have hstep : IsAltChain (bitAt a w (2 * (k + 1))) (!(bitAt a w (2 * k)))
        (spotsAtGap a w (k + 1)) := by
      rw [spotsAtGap_eq_table_of_le a hz (by omega) hm2, show 2 * (k + 1) - 2 = 2 * k by omega]
      cases bitAt a w (2 * (k + 1)) <;> cases bitAt a w (2 * k) <;>
        exact ⟨by simp, rfl, rfl, fun i hi ↦ by rcases i with _ | i <;> simp at hi ⊢⟩
    exact isAltChain_append hstep (ih (by omega)) (Bool.not_not _).symm

private lemma spotsOfWord_nil (a : Fin 2) :
    spotsOfWord a [] = if a = 0 then [] else [(1, true)] := by
  fin_cases a <;> simp [spotsOfWord_def, spotsAtGap_def, isBlockSpot01_def, isBlockSpot10_def,
    blockAt_def, bitAt_def, groundBit_def]

private lemma spotsOfWord_alt {a : Fin 2} {w : List Bool}
    (hcanon : IsCanonWord a w) (hz : ZeroZeroOneOneProp w) (hne : w ≠ []) :
    IsAltChain (if a.val = 0 then false else true) true (spotsOfWord a w) := by
  rw [spotsOfWord_def, spotsDownTo_succ]
  obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
  · have hw0 := ((isCanonWord_iff 0 w).mp hcanon).1
    have hm1 : 1 ≤ w.length / 2 := by
      cases w with | nil => exact absurd rfl hne | cons _ u => simp at hw0 ⊢; omega
    rw [spotsAtGap_top_eq_zero hw0]; have hlo := spotsDownTo_alt 0 hz hm1 le_rfl
    cases hb : bitAt 0 w (2 * (w.length / 2))
    · simp only [Bool.false_eq_true, ↓reduceIte, List.nil_append]; simpa [hb] using hlo
    · simp only [↓reduceIte]
      exact isAltChain_append ⟨by simp, rfl, rfl, fun _ hi ↦ by simp at hi⟩ hlo (by simp [hb])
  · rw [spotsAtGap_top_eq_one hcanon]
    rcases Nat.eq_zero_or_pos (w.length / 2) with hm0 | hm1
    · rw [hm0, spotsDownTo_zero, List.append_nil]; simp only [Nat.mul_zero, bitAt_zero,
        Bool.false_eq_true, ↓reduceIte]
      exact ⟨by simp, rfl, rfl, fun _ hi ↦ by simp at hi⟩
    · have hlo := spotsDownTo_alt 1 hz hm1 le_rfl
      cases hb : bitAt 1 w (2 * (w.length / 2))
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact isAltChain_append ⟨by simp, rfl, rfl, fun _ hi ↦ by simp at hi⟩ hlo (by simp [hb])
      · simp only [↓reduceIte]
        exact isAltChain_append ⟨by simp, rfl, rfl, fun i hi ↦ by
          rcases i with _ | i <;> simp at hi ⊢⟩ hlo (by simp [hb])

private lemma altChain_eval {s e : Bool} : ∀ {l : List (ℕ × Bool)}, IsAltChain s e l →
    ∀ idx (hidx : idx < l.length),
      l[idx].2 = if s then (idx % 2 == 0) else (idx % 2 == 1) := by
  intro l ⟨_, hs, _, halt⟩ idx; induction idx with
  | zero => intro _; cases s <;> simpa using hs
  | succ idx ih =>
    intro hidx; rw [halt idx hidx, ih (by omega)]
    cases s <;> rcases Nat.mod_two_eq_zero_or_one idx with h | h <;> simp [Nat.add_mod, h]

theorem spotsOfWord_alternates {a : Fin 2} {w : List Bool}
    (hcanon : IsCanonWord a w) (hz : ZeroZeroOneOneProp w)
    {idx : ℕ} (hidx : idx < (spotsOfWord a w).length) :
    (spotsOfWord a w)[idx].2 = if a.val = 0 then (idx % 2 == 1) else (idx % 2 == 0) := by
  have hne : w ≠ [] := by
    intro rfl; fin_cases a
    · rw [spotsOfWord_nil] at hidx; simp at hidx
    · have := ((isCanonWord_iff 1 []).mp hcanon).1; simp at this
  have halt := altChain_eval (spotsOfWord_alt hcanon hz hne) idx hidx
  fin_cases a <;> simpa using halt

private lemma countP_alt_bool (s : Bool) : ∀ l : List Bool,
    (∀ i (hi : i < l.length), l[i] = if s then (i % 2 == 0) else (i % 2 == 1)) →
    2 * l.countP (· = true) =
      if l.length % 2 = 0 then l.length else if s then l.length + 1 else l.length - 1
  | [], _ => by simp
  | [b], h => by
    have h0 : b = s := by simpa using h 0 (by simp)
    cases s <;> simp_all
  | b₁ :: b₂ :: rest, h => by
    have h0 : b₁ = s := by simpa using show b₁ = _ from h 0 (by simp)
    have h1 : b₂ = !s := by simpa using show b₂ = _ from h 1 (by simp)
    have hrest : ∀ i (hi : i < rest.length),
        rest[i] = if s then (i % 2 == 0) else (i % 2 == 1) := fun i hi ↦ by
      simpa [Nat.add_mod_right] using show rest[i] = _ from h (i + 2) (by simp; omega)
    have ih := countP_alt_bool s rest hrest
    have hcnt : (b₁ :: b₂ :: rest).countP (· = true) = rest.countP (· = true) + 1 := by
      simp only [List.countP_cons, h0, h1]; cases s <;> simp
    rw [List.length_cons, List.length_cons, hcnt, show (rest.length + 2) % 2 = rest.length % 2 by
      omega]
    split_ifs at ih ⊢ <;> omega

theorem spotsOfWord_length {a : Fin 2} {w : List Bool}
    (hcanon : IsCanonWord a w) (hz : ZeroZeroOneOneProp w) :
    (spotsOfWord a w).length = 2 * ((collapseDoubleZeroOne w).length / 2) + a.val := by
  rcases eq_or_ne w [] with rfl | hne
  · obtain rfl : a = 0 := Fin.ext (by simpa using ((isCanonWord_iff a []).mp hcanon).1.symm)
    simp [spotsOfWord_nil]
  · obtain ⟨hlS, _, heS, _⟩ := spotsOfWord_alt hcanon hz hne
    have hcbool := countP_alt_bool (if a.val = 0 then false else true)
      ((spotsOfWord a w).map Prod.snd) fun i hi ↦ by
        rw [List.length_map] at hi; simpa using spotsOfWord_alternates hcanon hz hi
    rw [List.length_map, List.countP_map] at hcbool
    have hparity : (spotsOfWord a w).length % 2 = a.val := by
      have hlval := spotsOfWord_alternates hcanon hz (Nat.sub_lt hlS Nat.zero_lt_one)
      rw [heS] at hlval
      obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
      · rcases Nat.mod_two_eq_zero_or_one ((spotsOfWord 0 w).length - 1) with hm | hm <;>
          simp [hm] at hlval
        omega
      · rcases Nat.mod_two_eq_zero_or_one ((spotsOfWord 1 w).length - 1) with hm | hm <;>
          simp [hm] at hlval
        omega
    have hsub : (spotsOfWord a w).countP ((· = true) ∘ Prod.snd) =
        ((Ico 1 (w.length / 2 + 2)).filter (isBlockSpot01 a w)).card := by
      rw [List.countP_eq_length_filter,
        ← List.toFinset_card_of_nodup ((spotsOfWord_nodup a w).filter _)]
      refine Finset.card_nbij' Prod.fst (fun k ↦ (k, true)) (fun x hx ↦ by
        rw [mem_coe, List.mem_toFinset, List.mem_filter] at hx; rcases x with ⟨k, b⟩
        obtain rfl : b = true := by simpa using hx.2
        have hm := mem_spotsOfWord_iff.mp hx.1
        exact mem_coe.mpr (mem_filter.mpr ⟨mem_Ico.mpr ⟨hm.1, by omega⟩, by simpa using hm.2.2⟩))
        (fun k hk ↦ by
          rw [mem_coe, mem_filter, mem_Ico] at hk
          rw [mem_coe, List.mem_toFinset, List.mem_filter]
          exact ⟨mem_spotsOfWord_iff.mpr ⟨hk.1.1, by omega, hk.2⟩, rfl⟩)
        (fun x hx ↦ by
          rw [mem_coe, List.mem_toFinset, List.mem_filter] at hx; rcases x with ⟨k, b⟩
          obtain rfl : b = true := by simpa using hx.2
          rfl) (fun _ _ ↦ rfl)
    have hlen_str := stringsOfWord_length_of_zeroZeroOneOneProp hcanon hz
    rw [stringsOfWord_length_eq_filter_card] at hlen_str
    have hico : Ico 1 (w.length / 2 + 2) =
        insert (w.length / 2 + 1) (Ico 1 (w.length / 2 + 1)) := by ext x; simp [mem_Ico]; omega
    have hcnt : (spotsOfWord a w).countP ((· = true) ∘ Prod.snd) =
        (collapseDoubleZeroOne w).length / 2 + a.val := by
      rw [hsub, hico, Finset.filter_insert]
      obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
      · rw [ite_eq_right (not_isBlockSpot01_zero_top ((isCanonWord_iff 0 w).mp hcanon).1)]
        exact hlen_str
      · rw [ite_eq_left (isBlockSpot01_one_top hcanon), Finset.card_insert_of_notMem (by simp),
          hlen_str]; simp
    rw [hcnt, hparity] at hcbool
    obtain rfl | rfl : a = 0 ∨ a = 1 := by fin_cases a <;> [left; right] <;> rfl
    · simp at hcbool ⊢; omega
    · simp at hcbool; omega

end Papers.arxiv_2605_30806
