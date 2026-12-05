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

public import Papers.arxiv_2604_02267.CycleBlocks

import PaperLib.Combinatorics.SimpleGraph.Bandwidth.DistancePowers
import PaperLib.Combinatorics.SimpleGraph.GraphBurning
import PaperLib.Combinatorics.SimpleGraph.PathCycleSubgraph

/-!
# Exact Small Cycle and Small Path Evaluations

Cardinality lower bounds and exact $S$-packing chromatic numbers for small cycles
`C_3, ..., C_7`, `C_{11}` (under `S_{1,3,5,5}`), and small paths `P_3, ..., P_7` and `P_n`
(`n >= 8`) for Section 4 of *S-packing chromatic critical paths and cycles* (`arXiv:2604.02267`).

## Main declarations

* Small-cycle evaluations: `spackingChromaticNumber_cycleGraph_three`,
  `spackingChromaticNumber_cycleGraph_four`, `spackingChromaticNumber_cycleGraph_five`,
  `spackingChromaticNumber_cycleGraph_six`, `spackingChromaticNumber_cycleGraph_seven_of_two`,
  `spackingChromaticNumber_cycleGraph_seven_of_three`,
  `spackingChromaticNumber_cycleGraph_eleven_of_1355`.
* Small-path evaluations: `spackingChromaticNumber_pathGraph_three_of_inS1`,
  `spackingChromaticNumber_pathGraph_four_of_ge`,
  `spackingChromaticNumber_pathGraph_of_ge_four_le_seven`,
  `spackingChromaticNumber_pathGraph_five_of_ge`,
  `spackingChromaticNumber_pathGraph_six_of_ge`,
  `spackingChromaticNumber_pathGraph_seven_of_ge`,
  `four_le_spackingChromaticNumber_pathGraph_eight`,
  `spackingChromaticNumber_pathGraph_of_eight_le`.

## Source correspondence

Corresponds to the small-cycle and small-path evaluations in Section 4 (Tables 1 and 2,
`\\label{tab:smallcases}` and `\\label{tab:smallcases1}`) of
`S-critical-A.tex` (`arXiv:2604.02267`).
-/

public section

namespace Papers.arxiv_2604_02267

open SimpleGraph

/-! ### 2. Exact Small Cycle and Small Path Evaluations -/

section SmallCases

private lemma sum_nat_le_getLast_of_step {d : ℕ} :
    ∀ {L : List ℕ} (hne : L ≠ [])
      (_hstep : ∀ i : ℕ, (hi : i + 1 < L.length) → L[i] + d ≤ L[i + 1]),
      L[0]'(List.length_pos_of_ne_nil hne) + (L.length - 1) * d ≤ L.getLast hne
  | [], hne, _ => absurd rfl hne
  | [x], _, _ => by simp
  | x :: y :: t, _, hstep => by
    have hxy : x + d ≤ y := hstep 0 (by simp)
    have htail := sum_nat_le_getLast_of_step (L := y :: t) (List.cons_ne_nil _ _)
      fun i hi ↦ hstep (i + 1) (by simpa using hi)
    have hlast : (x :: y :: t).getLast (List.cons_ne_nil x (y :: t)) =
        (y :: t).getLast (List.cons_ne_nil y t) := List.getLast_cons _
    simp only [List.length_cons, List.getElem_cons_zero] at htail ⊢
    rw [Nat.add_sub_cancel] at htail ⊢
    have h1 : (t.length + 1) * d = t.length * d + d := Nat.succ_mul t.length d
    rw [hlast, h1]
    omega

private lemma list_pairwise_lt_step {L : List ℕ} (hp : L.Pairwise (· < ·)) {i j : ℕ}
    (hi : i < L.length) (hj : j < L.length) (hij : i < j) : L[i] < L[j] :=
  List.pairwise_iff_getElem.mp hp i j hi hj hij

private lemma length_filter_range_eq_card_filter {n : ℕ} (p : Fin n → Bool) :
    ((List.range n).filter (fun i ↦ if hi : i < n then p ⟨i, hi⟩ else false)).length =
      (Finset.univ.filter fun i : Fin n ↦ p i = true).card := by
  let L := (List.range n).filter (fun i ↦ if hi : i < n then p ⟨i, hi⟩ else false)
  have hnodup : L.Nodup := List.nodup_range.filter _
  change L.length = _
  rw [← List.toFinset_card_of_nodup hnodup]
  let f : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  rw [← Finset.card_map f]
  congr 1
  ext x
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range, L, Finset.mem_map,
    Finset.mem_filter, Finset.mem_univ, true_and, f]
  constructor
  · rintro ⟨hx, hpx⟩
    simp only [hx, ↓reduceDIte] at hpx
    exact ⟨⟨x, hx⟩, hpx, rfl⟩
  · rintro ⟨v, hpv, rfl⟩
    refine ⟨v.isLt, ?_⟩
    exact dite_eq_iff.mpr (Or.inl ⟨v.isLt, by simpa using hpv⟩)

/-- Cardinality bound for each color class on `cycleGraph n`: if `c : Fin n → Fin m` is an
$S$-packing coloring (`1 ≤ n`), every color `col` appears at most `max 1 (n / (S col.val + 1))`
times. -/
private lemma card_color_le_max_div_cycleGraph {n m : ℕ} (_hn : 1 ≤ n) {S : PackingSequence}
    {c : Fin n → Fin m} (hc : (cycleGraph n).IsSPackingColoring S c) (col : Fin m) :
    (Finset.univ.filter fun i : Fin n ↦ c i = col).card ≤ max 1 (n / (S col.val + 1)) := by
  let F : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ c i = col
  by_cases hcard : F.card ≤ 1
  · exact le_trans hcard (le_max_left _ _)
  · have h2 : 2 ≤ F.card := by omega
    let L : List ℕ := (List.range n).filter
      (fun i ↦ if hi : i < n then decide (c ⟨i, hi⟩ = col) else false)
    have hLlen : L.length = F.card := by
      simpa [F] using length_filter_range_eq_card_filter (fun i ↦ decide (c i = col))
    have hLne : L ≠ [] := by intro h; simp [h] at hLlen; omega
    have hLp : L.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    have hLmem : ∀ {x : ℕ}, x ∈ L → ∃ hx : x < n, c ⟨x, hx⟩ = col := by
      intro x hx
      simp only [L, List.mem_filter, List.mem_range] at hx
      have hx1 := hx.1
      have hx2 := hx.2
      simp only [hx1, ↓reduceDIte, decide_eq_true_eq] at hx2
      exact ⟨hx1, hx2⟩
    have hc_lt := isSPackingColoring_cycleGraph_lt_iff.mp hc
    have hstep : ∀ i : ℕ, (hi : i + 1 < L.length) →
        L[i] + (S col.val + 1) ≤ L[i + 1] := by
      intro i hi
      obtain ⟨hxi, hci⟩ := hLmem (List.getElem_mem (by omega : i < L.length))
      obtain ⟨hxj, hcj⟩ := hLmem (List.getElem_mem hi)
      have hlt : (⟨L[i], hxi⟩ : Fin n) < ⟨L[i + 1], hxj⟩ :=
        Fin.lt_def.mpr (list_pairwise_lt_step hLp (by omega) hi (Nat.lt_succ_self i))
      have hdist := lt_of_lt_of_le (hc_lt ⟨L[i], hxi⟩ ⟨L[i + 1], hxj⟩ hlt (by rw [hci, hcj]))
        (min_le_left _ _)
      rw [hci] at hdist
      dsimp at hdist
      omega
    have hsum := sum_nat_le_getLast_of_step hLne hstep
    obtain ⟨hx0, hc0⟩ := hLmem (List.getElem_mem (by omega : 0 < L.length))
    have hlast_mem : L.getLast hLne ∈ L := List.getLast_mem hLne
    obtain ⟨hxl, hcl⟩ := hLmem hlast_mem
    have h0last : (⟨L[0], hx0⟩ : Fin n) < ⟨L.getLast hLne, hxl⟩ := by
      refine Fin.lt_def.mpr ?_
      dsimp
      rw [List.getLast_eq_getElem]
      exact list_pairwise_lt_step hLp (by omega) (by omega) (by omega)
    have hwrap := lt_of_lt_of_le (hc_lt ⟨L[0], hx0⟩ ⟨L.getLast hLne, hxl⟩ h0last (by rw [hc0, hcl]))
      (min_le_right _ _)
    rw [hc0] at hwrap
    dsimp at hwrap
    have hmul : L.length * (S col.val + 1) ≤ n := by
      have h1 :
          L.length * (S col.val + 1) = (L.length - 1) * (S col.val + 1) + (S col.val + 1) := by
        cases hlen : L.length with
        | zero => omega
        | succ k => simp [Nat.succ_mul]
      omega
    rw [hLlen] at hmul
    exact le_trans (Nat.le_div_iff_mul_le (Nat.succ_pos _) |>.mpr hmul) (le_max_right _ _)

private lemma max_one_div_le {n a k : ℕ} (hk : 1 ≤ k) (hn : n < (a + 1) * (k + 1)) :
    max 1 (n / (a + 1)) ≤ k := by
  rw [Nat.mul_comm] at hn
  have hd : n / (a + 1) ≤ k :=
    Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul (Nat.succ_pos a)).mpr hn)
  omega

private lemma not_isSPackingColorable_cycleGraph_of_card_sum_lt {n m : ℕ} (hn : 1 ≤ n)
    {S : PackingSequence} (hsum : ∑ col : Fin m, max 1 (n / (S col.val + 1)) < n) :
    ¬ (cycleGraph n).IsSPackingColorable S m := by
  intro h
  obtain ⟨c, hc⟩ := isSPackingColorable_iff.mp h
  have hcard : n = ∑ col : Fin m, (Finset.univ.filter fun i : Fin n ↦ c i = col).card := by
    have := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    simpa [Finset.card_univ, Fintype.card_fin] using this
  have hle : (∑ col : Fin m, (Finset.univ.filter fun i : Fin n ↦ c i = col).card) ≤
      ∑ col : Fin m, max 1 (n / (S col.val + 1)) :=
    Finset.sum_le_sum fun col _ ↦ card_color_le_max_div_cycleGraph hn hc col
  omega

/-- For every packing sequence `S`, `(cycleGraph 3).spackingChromaticNumber S = 3`. -/
theorem spackingChromaticNumber_cycleGraph_three {S : PackingSequence} :
    (cycleGraph 3).spackingChromaticNumber S = 3 := by
  refine le_antisymm ?_ ?_
  · simpa using (cycleGraph 3).spackingChromaticNumber_le_card S
  · change ((3 : ℕ) : ℕ∞) ≤ (cycleGraph 3).spackingChromaticNumber S
    rw [le_spackingChromaticNumber_iff]
    intro m hm
    obtain ⟨c, hc⟩ := isSPackingColorable_iff.mp hm
    have hinj : Function.Injective c := by
      intro u v heq
      by_contra hne
      have hdist := (isSPackingColoring_iff_edist.mp hc) hne heq
      have hadj : (cycleGraph 3).Adj u v := by rw [cycleGraph_three_eq_top]; exact hne
      rw [edist_eq_one_iff_adj.mpr hadj] at hdist
      exact absurd hdist (not_lt_of_ge (Nat.cast_le.mpr (S.pos_apply _)))
    simpa using Fintype.card_le_of_injective c hinj

/-- Whenever `S 0 = 1` and `2 ≤ S 1`, `(cycleGraph 4).spackingChromaticNumber S = 3`. -/
theorem spackingChromaticNumber_cycleGraph_four {S : PackingSequence}
    (hS0 : S 0 = 1) (hS1 : 2 ≤ S 1) :
    (cycleGraph 4).spackingChromaticNumber S = 3 := by
  refine le_antisymm ?_ ?_
  · change (cycleGraph 4).spackingChromaticNumber S ≤ ((3 : ℕ) : ℕ∞)
    rw [spackingChromaticNumber_le_iff, isSPackingColorable_iff]
    refine ⟨wordColor [0, 1, 0, 2], isSPackingColoring_cycleGraph_of_list_le
      (fun i ↦ if i = 0 then 1 else 4) [0, 1, 0, 2] (fun c ↦ ?_) (by decide)⟩
    fin_cases c
    · left; simp [hS0]
    · right; decide
    · right; decide
  · change ((3 : ℕ) : ℕ∞) ≤ (cycleGraph 4).spackingChromaticNumber S
    rw [le_spackingChromaticNumber_iff]
    intro m hm
    by_contra! hm3
    refine not_isSPackingColorable_cycleGraph_of_card_sum_lt (n := 4) (m := 2) (by decide) ?_
      (hm.mono (by omega))
    have h0 : max 1 (4 / (S 0 + 1)) ≤ 2 := max_one_div_le (by decide) (by rw [hS0]; decide)
    have h1 : max 1 (4 / (S 1 + 1)) ≤ 1 := max_one_div_le le_rfl (by nlinarith)
    rw [Fin.sum_univ_two]
    change max 1 (4 / (S 0 + 1)) + max 1 (4 / (S 1 + 1)) < 4
    omega

/-- Whenever `S 0 = 1` and `2 ≤ S 1`, `(cycleGraph 5).spackingChromaticNumber S = 4`. -/
theorem spackingChromaticNumber_cycleGraph_five {S : PackingSequence}
    (hS0 : S 0 = 1) (hS1 : 2 ≤ S 1) :
    (cycleGraph 5).spackingChromaticNumber S = 4 := by
  refine le_antisymm ?_ ?_
  · change (cycleGraph 5).spackingChromaticNumber S ≤ ((4 : ℕ) : ℕ∞)
    rw [spackingChromaticNumber_le_iff, isSPackingColorable_iff]
    refine ⟨wordColor [0, 1, 0, 2, 3], isSPackingColoring_cycleGraph_of_list_le
      (fun i ↦ if i = 0 then 1 else 5) [0, 1, 0, 2, 3] (fun c ↦ ?_) (by decide)⟩
    fin_cases c
    · left; simp [hS0]
    · right; decide
    · right; decide
    · right; decide
  · change ((4 : ℕ) : ℕ∞) ≤ (cycleGraph 5).spackingChromaticNumber S
    rw [le_spackingChromaticNumber_iff]
    intro m hm
    by_contra! hm4
    refine not_isSPackingColorable_cycleGraph_of_card_sum_lt (n := 5) (m := 3) (by decide) ?_
      (hm.mono (by omega))
    have hS2 : 2 ≤ S 2 := le_trans hS1 (S.mono_apply (by decide))
    have h0 : max 1 (5 / (S 0 + 1)) ≤ 2 := max_one_div_le (by decide) (by rw [hS0]; decide)
    have h1 : max 1 (5 / (S 1 + 1)) ≤ 1 := max_one_div_le le_rfl (by nlinarith)
    have h2 : max 1 (5 / (S 2 + 1)) ≤ 1 := max_one_div_le le_rfl (by nlinarith)
    rw [Fin.sum_univ_three]
    change max 1 (5 / (S 0 + 1)) + max 1 (5 / (S 1 + 1)) + max 1 (5 / (S 2 + 1)) < 5
    omega

private lemma cycle6_no_3_2 (x0 x1 x2 x3 x4 x5 y0 y1 y2 y3 y4 y5 : ℕ)
    (hx_sum : x0 + x1 + x2 + x3 + x4 + x5 = 3)
    (hy_sum : y0 + y1 + y2 + y3 + y4 + y5 = 2)
    (hx01 : x0 + x1 ≤ 1) (hx12 : x1 + x2 ≤ 1) (hx23 : x2 + x3 ≤ 1)
    (hx34 : x3 + x4 ≤ 1) (hx45 : x4 + x5 ≤ 1) (hx50 : x5 + x0 ≤ 1)
    (hy02 : y0 + y2 ≤ 1) (hy24 : y2 + y4 ≤ 1) (hy04 : y0 + y4 ≤ 1)
    (hy13 : y1 + y3 ≤ 1) (hy35 : y3 + y5 ≤ 1) (hy15 : y1 + y5 ≤ 1)
    (hxy0 : x0 + y0 ≤ 1) (hxy1 : x1 + y1 ≤ 1) (hxy2 : x2 + y2 ≤ 1)
    (hxy3 : x3 + y3 ≤ 1) (hxy4 : x4 + y4 ≤ 1) (hxy5 : x5 + y5 ≤ 1) : False := by
  have hx0_le : x0 ≤ 1 := by omega
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hx0_le with rfl | rfl
  · have hx5 : x5 = 1 := by omega
    have hx4 : x4 = 0 := by omega
    have hx3 : x3 = 1 := by omega
    have hx2 : x2 = 0 := by omega
    have hx1 : x1 = 1 := by omega
    omega
  · have hx1 : x1 = 0 := by omega
    have hx5 : x5 = 0 := by omega
    have hx4 : x4 = 1 := by omega
    have hx3 : x3 = 0 := by omega
    have hx2 : x2 = 1 := by omega
    omega

/-- Whenever `S 0 = 1`, `2 ≤ S 1`, and `3 ≤ S 2`,
`(cycleGraph 6).spackingChromaticNumber S = 4`. -/
theorem spackingChromaticNumber_cycleGraph_six {S : PackingSequence}
    (hS0 : S 0 = 1) (hS1 : 2 ≤ S 1) (hS2 : 3 ≤ S 2) :
    (cycleGraph 6).spackingChromaticNumber S = 4 := by
  refine le_antisymm ?_ ?_
  · change (cycleGraph 6).spackingChromaticNumber S ≤ ((4 : ℕ) : ℕ∞)
    rw [spackingChromaticNumber_le_iff, isSPackingColorable_iff]
    refine ⟨wordColor [0, 1, 0, 2, 0, 3], isSPackingColoring_cycleGraph_of_list_le
      (fun i ↦ if i = 0 then 1 else 6) [0, 1, 0, 2, 0, 3] (fun c ↦ ?_) (by decide)⟩
    fin_cases c
    · left; simp [hS0]
    · right; decide
    · right; decide
    · right; decide
  · change ((4 : ℕ) : ℕ∞) ≤ (cycleGraph 6).spackingChromaticNumber S
    rw [le_spackingChromaticNumber_iff]
    intro m hm
    by_contra! hm4
    obtain ⟨c, hc⟩ := isSPackingColorable_iff.mp (hm.mono (by omega : m ≤ 3))
    have hc_lt := isSPackingColoring_cycleGraph_lt_iff.mp hc
    have hcard0 : (Finset.univ.filter fun i : Fin 6 ↦ c i = 0).card ≤ 3 :=
      le_trans (card_color_le_max_div_cycleGraph (by decide) hc 0)
        (max_one_div_le (by decide) (by change 6 < (S 0 + 1) * 4; rw [hS0]; decide))
    have hcard1 : (Finset.univ.filter fun i : Fin 6 ↦ c i = 1).card ≤ 2 :=
      le_trans (card_color_le_max_div_cycleGraph (by decide) hc 1)
        (max_one_div_le (by decide) (by change 6 < (S 1 + 1) * 3; omega))
    have hcard2 : (Finset.univ.filter fun i : Fin 6 ↦ c i = 2).card ≤ 1 :=
      le_trans (card_color_le_max_div_cycleGraph (by decide) hc 2)
        (max_one_div_le le_rfl (by change 6 < (S 2 + 1) * 2; omega))
    have htot := Finset.card_eq_sum_card_fiberwise (f := c) (s := Finset.univ) (t := Finset.univ)
      (fun _ _ ↦ Finset.mem_univ _)
    rw [Finset.card_univ, Fintype.card_fin, Fin.sum_univ_three] at htot
    have h0eq : (Finset.univ.filter fun i : Fin 6 ↦ c i = 0).card = 3 := by
      change 6 = _ + _ + _ at htot; omega
    have h1eq : (Finset.univ.filter fun i : Fin 6 ↦ c i = 1).card = 2 := by
      change 6 = _ + _ + _ at htot; omega
    let x : Fin 6 → ℕ := fun i ↦ if c i = 0 then 1 else 0
    let y : Fin 6 → ℕ := fun i ↦ if c i = 1 then 1 else 0
    have hxy : ∀ i : Fin 6, x i + y i ≤ 1 := fun i ↦ by
      dsimp [x, y]; split_ifs with a b
      · exact absurd (a.symm.trans b) (by decide)
      all_goals omega
    have hx_sum : x 0 + x 1 + x 2 + x 3 + x 4 + x 5 = 3 := by
      rw [Finset.card_filter, Fin.sum_univ_six] at h0eq; dsimp [x] at h0eq ⊢; omega
    have hy_sum : y 0 + y 1 + y 2 + y 3 + y 4 + y 5 = 2 := by
      rw [Finset.card_filter, Fin.sum_univ_six] at h1eq; dsimp [y] at h1eq ⊢; omega
    have hx_pair : ∀ u v : Fin 6, (cycleGraph 6).Adj u v → x u + x v ≤ 1 := by
      intro u v hadj; dsimp [x]; split_ifs with hu hv
      · have hd := (isSPackingColoring_iff_edist.mp hc) hadj.ne (by rw [hu, hv])
        rw [edist_eq_one_iff_adj.mpr hadj, hu, Fin.val_zero, hS0] at hd
        exact absurd hd (lt_irrefl _)
      all_goals omega
    have hy_pair : ∀ u v : Fin 6, u < v → min (v.val - u.val) (6 - (v.val - u.val)) ≤ 2 →
        y u + y v ≤ 1 := by
      intro u v huv hle; dsimp [y]; split_ifs with hu hv
      · have hd := hc_lt u v huv (by rw [hu, hv])
        rw [hu, Fin.val_one] at hd; omega
      all_goals omega
    exact cycle6_no_3_2 (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)
      (y 0) (y 1) (y 2) (y 3) (y 4) (y 5)
      hx_sum hy_sum
      (hx_pair 0 1 (by decide)) (hx_pair 1 2 (by decide)) (hx_pair 2 3 (by decide))
      (hx_pair 3 4 (by decide)) (hx_pair 4 5 (by decide)) (hx_pair 5 0 (by decide))
      (hy_pair 0 2 (by decide) (by decide)) (hy_pair 2 4 (by decide) (by decide))
      (hy_pair 0 4 (by decide) (by decide)) (hy_pair 1 3 (by decide) (by decide))
      (hy_pair 3 5 (by decide) (by decide)) (hy_pair 1 5 (by decide) (by decide))
      (hxy 0) (hxy 1) (hxy 2) (hxy 3) (hxy 4) (hxy 5)

/-- Whenever `S 0 = 1`, `S 1 = 2`, and `3 ≤ S 2`,
`(cycleGraph 7).spackingChromaticNumber S = 4`. -/
theorem spackingChromaticNumber_cycleGraph_seven_of_two {S : PackingSequence}
    (hS0 : S 0 = 1) (hS1 : S 1 = 2) (hS2 : 3 ≤ S 2) :
    (cycleGraph 7).spackingChromaticNumber S = 4 := by
  refine le_antisymm ?_ ?_
  · change (cycleGraph 7).spackingChromaticNumber S ≤ ((4 : ℕ) : ℕ∞)
    rw [spackingChromaticNumber_le_iff, isSPackingColorable_iff]
    refine ⟨wordColor [0, 1, 0, 2, 1, 0, 3], isSPackingColoring_cycleGraph_of_list_le
      (fun i ↦ if i = 0 then 1 else if i = 1 then 2 else 7)
      [0, 1, 0, 2, 1, 0, 3] (fun c ↦ ?_) (by decide)⟩
    fin_cases c
    · left; simp [hS0]
    · left; simp [hS1]
    · right; decide
    · right; decide
  · change ((4 : ℕ) : ℕ∞) ≤ (cycleGraph 7).spackingChromaticNumber S
    rw [le_spackingChromaticNumber_iff]
    intro m hm
    by_contra! hm4
    refine not_isSPackingColorable_cycleGraph_of_card_sum_lt (n := 7) (m := 3) (by decide) ?_
      (hm.mono (by omega))
    have h0 : max 1 (7 / (S 0 + 1)) ≤ 3 := max_one_div_le (by decide) (by rw [hS0]; decide)
    have h1 : max 1 (7 / (S 1 + 1)) ≤ 2 := max_one_div_le (by decide) (by rw [hS1]; decide)
    have h2 : max 1 (7 / (S 2 + 1)) ≤ 1 := max_one_div_le le_rfl (by omega)
    rw [Fin.sum_univ_three]
    change max 1 (7 / (S 0 + 1)) + max 1 (7 / (S 1 + 1)) + max 1 (7 / (S 2 + 1)) < 7
    omega

/-- Whenever `S 0 = 1`, `3 ≤ S 1`, `4 ≤ S 2`, and `4 ≤ S 3`,
`(cycleGraph 7).spackingChromaticNumber S = 5`. -/
theorem spackingChromaticNumber_cycleGraph_seven_of_three {S : PackingSequence}
    (hS0 : S 0 = 1) (hS1 : 3 ≤ S 1) (hS2 : 4 ≤ S 2) (hS3 : 4 ≤ S 3) :
    (cycleGraph 7).spackingChromaticNumber S = 5 := by
  refine le_antisymm ?_ ?_
  · change (cycleGraph 7).spackingChromaticNumber S ≤ ((5 : ℕ) : ℕ∞)
    rw [spackingChromaticNumber_le_iff, isSPackingColorable_iff]
    refine ⟨wordColor [0, 1, 0, 2, 0, 3, 4], isSPackingColoring_cycleGraph_of_list_le
      (fun i ↦ if i = 0 then 1 else 7) [0, 1, 0, 2, 0, 3, 4] (fun c ↦ ?_) (by decide)⟩
    fin_cases c
    · left; simp [hS0]
    · right; decide
    · right; decide
    · right; decide
    · right; decide
  · change ((5 : ℕ) : ℕ∞) ≤ (cycleGraph 7).spackingChromaticNumber S
    rw [le_spackingChromaticNumber_iff]
    intro m hm
    by_contra! hm5
    refine not_isSPackingColorable_cycleGraph_of_card_sum_lt (n := 7) (m := 4) (by decide) ?_
      (hm.mono (by omega))
    have h0 : max 1 (7 / (S 0 + 1)) ≤ 3 := max_one_div_le (by decide) (by rw [hS0]; decide)
    have h1 : max 1 (7 / (S 1 + 1)) ≤ 1 := max_one_div_le le_rfl (by omega)
    have h2 : max 1 (7 / (S 2 + 1)) ≤ 1 := max_one_div_le le_rfl (by omega)
    have h3 : max 1 (7 / (S 3 + 1)) ≤ 1 := max_one_div_le le_rfl (by omega)
    rw [Fin.sum_univ_four]
    change max 1 (7 / (S 0 + 1)) + max 1 (7 / (S 1 + 1)) +
      max 1 (7 / (S 2 + 1)) + max 1 (7 / (S 3 + 1)) < 7
    omega

/-- For `S ∈ InS4 1 3 5 5`, `(cycleGraph 11).spackingChromaticNumber S = 6`. -/
theorem spackingChromaticNumber_cycleGraph_eleven_of_1355 {S : PackingSequence}
    (hS : InS4 1 3 5 5 S) :
    (cycleGraph 11).spackingChromaticNumber S = 6 := by
  obtain ⟨hS0, hS1, hS2, hS3⟩ := (inS4_iff 1 3 5 5 S).mp hS
  refine le_antisymm ?_ ?_
  · change (cycleGraph 11).spackingChromaticNumber S ≤ ((6 : ℕ) : ℕ∞)
    rw [spackingChromaticNumber_le_iff, isSPackingColorable_iff]
    refine ⟨wordColor [0, 1, 0, 2, 0, 1, 0, 3, 0, 4, 5], isSPackingColoring_cycleGraph_of_list_le
      (fun i ↦ if i = 0 then 1 else if i = 1 then 3 else 11)
      [0, 1, 0, 2, 0, 1, 0, 3, 0, 4, 5] (fun c ↦ ?_) (by decide)⟩
    fin_cases c
    · left; simp [hS0]
    · left; simp [hS1]
    · right; decide
    · right; decide
    · right; decide
    · right; decide
  · change ((6 : ℕ) : ℕ∞) ≤ (cycleGraph 11).spackingChromaticNumber S
    rw [le_spackingChromaticNumber_iff]
    intro m hm
    by_contra! hm6
    refine not_isSPackingColorable_cycleGraph_of_card_sum_lt (n := 11) (m := 5) (by decide) ?_
      (hm.mono (by omega))
    have hS4 : 5 ≤ S 4 := hS3 ▸ S.mono_apply (by decide)
    have h0 : max 1 (11 / (S 0 + 1)) ≤ 5 := max_one_div_le (by decide) (by rw [hS0]; decide)
    have h1 : max 1 (11 / (S 1 + 1)) ≤ 2 := max_one_div_le (by decide) (by rw [hS1]; decide)
    have h2 : max 1 (11 / (S 2 + 1)) ≤ 1 := max_one_div_le le_rfl (by omega)
    have h3 : max 1 (11 / (S 3 + 1)) ≤ 1 := max_one_div_le le_rfl (by omega)
    have h4 : max 1 (11 / (S 4 + 1)) ≤ 1 := max_one_div_le le_rfl (by omega)
    rw [Fin.sum_univ_five]
    change max 1 (11 / (S 0 + 1)) + max 1 (11 / (S 1 + 1)) +
      max 1 (11 / (S 2 + 1)) + max 1 (11 / (S 3 + 1)) + max 1 (11 / (S 4 + 1)) < 11
    omega

/-- For `S ∈ InS1`, `(pathGraph 3).spackingChromaticNumber S = 2`. -/
theorem spackingChromaticNumber_pathGraph_three_of_inS1 {S : PackingSequence} (hS : InS1 S) :
    (pathGraph 3).spackingChromaticNumber S = 2 := by
  rw [inS1_iff] at hS
  refine le_antisymm ?_ ?_
  · change (pathGraph 3).spackingChromaticNumber S ≤ ((2 : ℕ) : ℕ∞)
    rw [spackingChromaticNumber_le_iff, isSPackingColorable_iff]
    refine ⟨fun i : Fin 3 ↦ ⟨i.val % 2, Nat.mod_lt _ (by decide)⟩, ?_⟩
    rw [isSPackingColoring_pathGraph_iff]
    intro u v huv heq
    have hmod : u.val % 2 = v.val % 2 := congrArg Fin.val heq
    have hlt : u.val < v.val := huv
    have hu0 : u.val = 0 ∧ v.val = 2 := by omega
    simp only [hu0.1, Nat.zero_mod, hS]
    omega
  · rw [← spackingChromaticNumber_pathGraph_two S]
    exact spackingChromaticNumber_pathGraph_le_of_le (by decide) S

private lemma no_four_01_nat (f : ℕ → ℕ)
    (h01 : ∀ t : ℕ, t ≤ 3 → f t = 0 ∨ f t = 1)
    (hadj : ∀ t : ℕ, t ≤ 2 → f t ≠ f (t + 1))
    (hd2 : ∀ t : ℕ, t ≤ 1 → ¬ (f t = 1 ∧ f (t + 2) = 1)) : False := by
  have a0 := h01 0 (by decide); have a1 := h01 1 (by decide)
  have a2 := h01 2 (by decide); have a3 := h01 3 (by decide)
  have d0 : f 0 ≠ f 1 := hadj 0 (by decide)
  have d1 : f 1 ≠ f 2 := hadj 1 (by decide)
  have d2 : f 2 ≠ f 3 := hadj 2 (by decide)
  have e0 : ¬ (f 0 = 1 ∧ f 2 = 1) := hd2 0 (by decide)
  have e1 : ¬ (f 1 = 1 ∧ f 3 = 1) := hd2 1 (by decide)
  omega

private lemma not_isSPackingColorable_pathGraph_four_two {S : PackingSequence} (hS1 : 2 ≤ S 1) :
    ¬ (pathGraph 4).IsSPackingColorable S 2 := by
  intro h
  obtain ⟨c, hc⟩ := isSPackingColorable_iff.mp h
  rw [isSPackingColoring_pathGraph_iff] at hc
  refine no_four_01_nat (fun t ↦ if ht : t < 4 then (c ⟨t, ht⟩).val else 0)
    (fun t ht ↦ by
      simp only [show t < 4 by omega, ↓reduceDIte]
      have := (c ⟨t, by omega⟩).isLt
      omega)
    (fun t ht heq ↦ by
      simp only [show t < 4 by omega, show t + 1 < 4 by omega, ↓reduceDIte] at heq
      have hne := hc ⟨t, by omega⟩ ⟨t + 1, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; omega)) (Fin.ext heq)
      have hs := S.pos_apply (c ⟨t, by omega⟩).val
      dsimp at hne
      omega)
    (fun t ht ⟨h1, h2⟩ ↦ by
      simp only [show t < 4 by omega, show t + 2 < 4 by omega, ↓reduceDIte] at h1 h2
      have hne := hc ⟨t, by omega⟩ ⟨t + 2, by omega⟩
        (Fin.lt_def.mpr (by dsimp only; omega)) (Fin.ext (h1.trans h2.symm))
      rw [h1] at hne
      dsimp at hne
      omega)

/-- Whenever `S 0 = 1` and `2 ≤ S 1`, `(pathGraph 4).spackingChromaticNumber S = 3`. -/
theorem spackingChromaticNumber_pathGraph_four_of_ge {S : PackingSequence}
    (hS0 : S 0 = 1) (hS1 : 2 ≤ S 1) :
    (pathGraph 4).spackingChromaticNumber S = 3 := by
  refine le_antisymm ?_ ?_
  · change (pathGraph 4).spackingChromaticNumber S ≤ ((3 : ℕ) : ℕ∞)
    rw [spackingChromaticNumber_le_iff, isSPackingColorable_iff]
    refine ⟨wordColor [0, 1, 0, 2], ?_⟩
    rw [isSPackingColoring_pathGraph_iff]
    intro u v huv heq
    fin_cases u <;> fin_cases v <;> simp_all
  · change ((3 : ℕ) : ℕ∞) ≤ (pathGraph 4).spackingChromaticNumber S
    rw [le_spackingChromaticNumber_iff]
    intro m hm
    by_contra! hm3
    exact not_isSPackingColorable_pathGraph_four_two hS1 (hm.mono (by omega))

/-- Whenever `S 0 = 1`, `2 ≤ S 1`, and `S 1 ≤ 3`, `(pathGraph n).spackingChromaticNumber S = 3`
for all `4 ≤ n ≤ 7`. -/
theorem spackingChromaticNumber_pathGraph_of_ge_four_le_seven {n : ℕ} (hn4 : 4 ≤ n) (hn7 : n ≤ 7)
    {S : PackingSequence} (hS0 : S 0 = 1) (hS1 : 2 ≤ S 1) (hS1' : S 1 ≤ 3) :
    (pathGraph n).spackingChromaticNumber S = 3 := by
  refine le_antisymm ?_ ?_
  · have h7 : (pathGraph 7).spackingChromaticNumber S ≤ 3 := by
      change (pathGraph 7).spackingChromaticNumber S ≤ ((3 : ℕ) : ℕ∞)
      rw [spackingChromaticNumber_le_iff, isSPackingColorable_iff]
      refine ⟨wordColor [0, 1, 0, 2, 0, 1, 0], ?_⟩
      rw [isSPackingColoring_pathGraph_iff]
      intro u v huv heq
      fin_cases u <;> fin_cases v <;> simp_all
      omega
    exact le_trans (spackingChromaticNumber_pathGraph_le_of_le hn7 S) h7
  · calc ((3 : ℕ) : ℕ∞) = (pathGraph 4).spackingChromaticNumber S :=
        (spackingChromaticNumber_pathGraph_four_of_ge hS0 hS1).symm
      _ ≤ (pathGraph n).spackingChromaticNumber S :=
        spackingChromaticNumber_pathGraph_le_of_le hn4 S

/-- Whenever `S 0 = 1` and `2 ≤ S 1`, `(pathGraph 5).spackingChromaticNumber S = 3`. -/
theorem spackingChromaticNumber_pathGraph_five_of_ge {S : PackingSequence}
    (hS0 : S 0 = 1) (hS1 : 2 ≤ S 1) :
    (pathGraph 5).spackingChromaticNumber S = 3 := by
  refine le_antisymm ?_ ?_
  · change (pathGraph 5).spackingChromaticNumber S ≤ ((3 : ℕ) : ℕ∞)
    rw [spackingChromaticNumber_le_iff, isSPackingColorable_iff]
    refine ⟨wordColor [0, 1, 0, 2, 0], ?_⟩
    rw [isSPackingColoring_pathGraph_iff]
    intro u v huv heq
    fin_cases u <;> fin_cases v <;> simp_all
  · calc ((3 : ℕ) : ℕ∞) = (pathGraph 4).spackingChromaticNumber S :=
        (spackingChromaticNumber_pathGraph_four_of_ge hS0 hS1).symm
      _ ≤ (pathGraph 5).spackingChromaticNumber S :=
        spackingChromaticNumber_pathGraph_le_of_le (by decide) S

/-- Whenever `S 0 = 1`, `2 ≤ S 1`, and `S 1 ≤ 3`, `(pathGraph 6).spackingChromaticNumber S = 3`. -/
theorem spackingChromaticNumber_pathGraph_six_of_ge {S : PackingSequence}
    (hS0 : S 0 = 1) (hS1 : 2 ≤ S 1) (hS1' : S 1 ≤ 3) :
    (pathGraph 6).spackingChromaticNumber S = 3 :=
  spackingChromaticNumber_pathGraph_of_ge_four_le_seven (by decide) (by decide) hS0 hS1 hS1'

/-- Whenever `S 0 = 1`, `2 ≤ S 1`, and `S 1 ≤ 3`, `(pathGraph 7).spackingChromaticNumber S = 3`. -/
theorem spackingChromaticNumber_pathGraph_seven_of_ge {S : PackingSequence}
    (hS0 : S 0 = 1) (hS1 : 2 ≤ S 1) (hS1' : S 1 ≤ 3) :
    (pathGraph 7).spackingChromaticNumber S = 3 :=
  spackingChromaticNumber_pathGraph_of_ge_four_le_seven (by decide) (by decide) hS0 hS1 hS1'

private lemma not_four_consecutive_01_pathGraph {n : ℕ} {S : PackingSequence}
    (hS1 : 2 ≤ S 1) {c : Fin n → Fin 3} (hc : (pathGraph n).IsSPackingColoring S c)
    {a : ℕ} (ha : a + 3 < n) (hno : ∀ t : ℕ, (ht : t ≤ 3) → c ⟨a + t, by omega⟩ ≠ 2) :
    False := by
  rw [isSPackingColoring_pathGraph_iff] at hc
  refine no_four_01_nat (fun t ↦ if ht : a + t < n then (c ⟨a + t, ht⟩).val else 0)
    (fun t ht ↦ by
      simp only [show a + t < n by omega, ↓reduceDIte]
      have := (c ⟨a + t, by omega⟩).isLt
      have h2 : (c ⟨a + t, by omega⟩).val ≠ 2 := fun h ↦ hno t ht (Fin.ext h)
      omega)
    (fun t ht heq ↦ by
      simp only [show a + t < n by omega, show a + (t + 1) < n by omega, ↓reduceDIte] at heq
      have hd := hc ⟨a + t, by omega⟩ ⟨a + (t + 1), by omega⟩
        (Fin.lt_def.mpr (by dsimp only; omega)) (Fin.ext heq)
      have hs := S.pos_apply (c ⟨a + t, by omega⟩).val
      dsimp at hd
      omega)
    (fun t ht ⟨h1, h2⟩ ↦ by
      simp only [show a + t < n by omega, show a + (t + 2) < n by omega, ↓reduceDIte] at h1 h2
      have hd := hc ⟨a + t, by omega⟩ ⟨a + (t + 2), by omega⟩
        (Fin.lt_def.mpr (by dsimp only; omega)) (Fin.ext (h1.trans h2.symm))
      rw [h1] at hd
      dsimp at hd
      omega)

/-- Whenever `S 0 = 1`, `2 ≤ S 1`, and `4 ≤ S 2`,
`4 ≤ (pathGraph 8).spackingChromaticNumber S`. -/
theorem four_le_spackingChromaticNumber_pathGraph_eight {S : PackingSequence}
    (_hS0 : S 0 = 1) (hS1 : 2 ≤ S 1) (hS2 : 4 ≤ S 2) :
    ((4 : ℕ) : ℕ∞) ≤ (pathGraph 8).spackingChromaticNumber S := by
  rw [le_spackingChromaticNumber_iff]
  intro m hm
  by_contra! hm4
  obtain ⟨c, hc⟩ := isSPackingColorable_iff.mp (hm.mono (by omega : m ≤ 3))
  have hc_lt := isSPackingColoring_pathGraph_iff.mp hc
  have ex1 : ∃ i : Fin 8, i.val ≤ 3 ∧ c i = 2 := by
    by_contra! hno
    exact not_four_consecutive_01_pathGraph hS1 hc (a := 0) (by decide)
      fun t ht ↦ hno ⟨0 + t, by omega⟩ (by dsimp; omega)
  have ex2 : ∃ j : Fin 8, 4 ≤ j.val ∧ c j = 2 := by
    by_contra! hno
    exact not_four_consecutive_01_pathGraph hS1 hc (a := 4) (by decide)
      fun t ht ↦ hno ⟨4 + t, by omega⟩ (by dsimp; omega)
  obtain ⟨i, hi_le, hci⟩ := ex1
  obtain ⟨j, hj_ge, hcj⟩ := ex2
  have hj_lt : j.val < 8 := j.isLt
  have hdist := hc_lt i j (Fin.lt_def.mpr (by omega)) (by rw [hci, hcj])
  rw [hci, Fin.val_two] at hdist
  refine not_four_consecutive_01_pathGraph hS1 hc (a := i.val + 1) (by omega) fun t ht heq2 ↦ ?_
  have hdk := hc_lt i ⟨i.val + 1 + t, by omega⟩ (Fin.lt_def.mpr (by dsimp; omega))
    (by rw [hci, heq2])
  rw [hci, Fin.val_two] at hdk
  dsimp at hdk
  omega

/-- For all `8 ≤ n` and `S` with `S 0 = 1`, `2 ≤ S 1 ≤ 3`, `4 ≤ S 2 ≤ 7`, `S 3 ≤ 7`,
`(pathGraph n).spackingChromaticNumber S = 4`. -/
theorem spackingChromaticNumber_pathGraph_of_eight_le {n : ℕ} (hn : 8 ≤ n)
    {S : PackingSequence} (hS0 : S 0 = 1) (hS1 : 2 ≤ S 1) (hS1' : S 1 ≤ 3)
    (hS2 : 4 ≤ S 2) (hS2' : S 2 ≤ 7) (hS3' : S 3 ≤ 7) :
    (pathGraph n).spackingChromaticNumber S = 4 := by
  refine le_antisymm ?_ ?_
  · change (pathGraph n).spackingChromaticNumber S ≤ ((4 : ℕ) : ℕ∞)
    rw [spackingChromaticNumber_le_iff, isSPackingColorable_iff]
    refine ⟨fun i : Fin n ↦ rulerColor 4 (by decide) i.val, ?_⟩
    refine isSPackingColoring_rulerColor (by decide) (fun j hj ↦ ?_) (by simpa using by omega)
    rcases (by omega : j = 0 ∨ j = 1 ∨ j = 2) with rfl | rfl | rfl <;> simp <;> omega
  · calc ((4 : ℕ) : ℕ∞) ≤ (pathGraph 8).spackingChromaticNumber S :=
        four_le_spackingChromaticNumber_pathGraph_eight hS0 hS1 hS2
      _ ≤ (pathGraph n).spackingChromaticNumber S :=
        spackingChromaticNumber_pathGraph_le_of_le hn S

end SmallCases

end Papers.arxiv_2604_02267
