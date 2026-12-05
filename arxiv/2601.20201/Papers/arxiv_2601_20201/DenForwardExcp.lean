module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kaimei Huang, Yongzhou Wen, Sherry H. F.
   Yan, "Further refinements of Euler-Mahonian statistics for multipermutations",
   arXiv:2601.20201 (v1), https://arxiv.org/abs/2601.20201. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_20201.DenForward

/-!
# Excedance-Set Transition and Shift Helpers under $\phi_{n, g, h}$

Auxiliary transition lemmas in Lean with standard axioms for `denPhi` ($\phi_{n, g, h}$) from
`Papers.arxiv_2601_20201.DenForward`: optimality of the Case 2 cutoff index, gap exclusion,
and the excedance-set transition `gExcpSet_denPhi`.

## Main declarations

- `Papers.arxiv_2601_20201.denPhiStopIdx_spec`: optimality specification of the cutoff index in
  Case 2 of `denPhi`.
- `Papers.arxiv_2601_20201.notMem_gExcpSet_of_gt_ik_lt_p`: no excedance lies strictly between
  the cutoff position and the split position.
- `Papers.arxiv_2601_20201.gExcpSet_denPhi`: evolution of $g\mathrm{Excp}_h$ under `denPhi`.

## Source correspondence

Source: `den1.31.tex` (`arXiv:2601.20201v1`), Subsection 2.1 (lines
1089–1237, Lemma 2.5).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2601_20201

private lemma getElem_congr_idx {α : Type*} (L : List α) {i j : ℕ} (hij : i = j)
    (hi : i < L.length) : L[i]'hi = L[j]'(hij ▸ hi) := by subst hij; rfl

private lemma pairwise_lt_map_range_succ (m : ℕ) :
    ((List.range m).map (· + 1)).Pairwise (· < ·) :=
  List.pairwise_map.mpr (List.pairwise_lt_range.imp fun h ↦ Nat.add_lt_add_right h 1)

/-! ### 1. Excedance-Set and `g\mathrm{den}_h` Transitions under `\phi_{n, g, h}` -/

section DenPhiStats

private lemma find?_finRange_spec {m : ℕ} {P : Fin m → Bool} {z₀ : Fin m}
    (hf : (List.finRange m).find? P = some z₀) :
    P z₀ = true ∧ ∀ z : Fin m, z < z₀ → P z = false := by
  obtain ⟨hz₀, k, hk, hget, hprev⟩ := List.find?_eq_some_iff_getElem.mp hf
  refine ⟨hz₀, fun z hz ↦ ?_⟩
  have hzk : k = z₀.1 := by simpa using congrArg Fin.val hget
  have hlt : z.1 < k := hzk ▸ hz
  simpa using hprev z.1 hlt

/-- Specification of the cutoff index `denPhiStopIdx n₀ g h w y` in Case 2 of `denPhi`. -/
theorem denPhiStopIdx_spec {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) {y : ℕ} (hy : y ∈ gExcpSet g h w) :
    let iList := denPhiExcpFrom g h w y
    let kIdx := denPhiStopIdx n₀ g h w y
    (kIdx + 1 < iList.length →
      w.getD (iList.getD kIdx y - 1) 0 <
        w.lexNormalForm.getD (iList.getD (kIdx + 1) 0 - 1) (n₀ + 1) + g) ∧
    (∀ z, z < kIdx →
      w.lexNormalForm.getD (iList.getD (z + 1) 0 - 1) (n₀ + 1) + g ≤
        w.getD (iList.getD z 0 - 1) 0) := by
  dsimp only
  set iList := denPhiExcpFrom g h w y
  have hi_pos : 0 < iList.length := (denPhi_case2_posList_props n₀ hy).1
  let P : Fin iList.length → Bool := fun z ↦
    let xNext :=
      if _ : z.1 + 1 < iList.length then w.lexNormalForm.getD (iList[z.1 + 1] - 1) (n₀ + 1)
      else n₀ + 1
    decide (w.getD (iList[z.1] - 1) 0 < xNext + g)
  let zLast : Fin iList.length := ⟨iList.length - 1, Nat.sub_lt hi_pos Nat.one_pos⟩
  have hlast_mem : iList[zLast.1] ∈ iList := List.getElem_mem zLast.2
  have hlast_S : iList[zLast.1] ∈ gExcpSet g h w := by
    simp only [iList, denPhiExcpFrom_def, List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq] at hlast_mem
    exact hlast_mem.2.2
  obtain ⟨hl1, hl2, _⟩ := mem_gExcpSet_iff.mp hlast_S
  have hw_last : w.getD (iList[zLast.1] - 1) 0 ≤ n₀ + 1 := by
    have hidx : iList[zLast.1] - 1 < w.length := by omega
    rw [List.getD_eq_getElem w 0 hidx]
    exact (mem_of_mem_multiPerms hw (List.getElem_mem hidx)).2
  have hex : ∃ z ∈ List.finRange iList.length, P z = true := by
    refine ⟨zLast, List.mem_finRange zLast, ?_⟩
    have hnlt : ¬ (zLast.1 + 1 < iList.length) := by dsimp [zLast]; omega
    simp only [P, hnlt, dite_false, decide_eq_true_eq]; omega
  obtain ⟨z₀, hf⟩ := Option.isSome_iff_exists.mp (List.find?_isSome.mpr hex)
  have hk_eq : denPhiStopIdx n₀ g h w y = z₀.1 := by
    rw [denPhiStopIdx_def]; dsimp only
    change (match (List.finRange iList.length).find? P with
      | some z => z.1 | none => iList.length - 1) = z₀.1
    rw [hf]
  obtain ⟨hz₀_true, hz₀_min⟩ := find?_finRange_spec hf
  rw [hk_eq]
  refine ⟨fun hnext ↦ ?_, fun z hz ↦ ?_⟩
  · simp only [P, hnext, dite_true, decide_eq_true_eq] at hz₀_true
    rwa [List.getD_eq_getElem iList y z₀.2, List.getD_eq_getElem iList 0 hnext]
  · have hz_lt : z < iList.length := hz.trans z₀.2
    have hz1_lt : z + 1 < iList.length := by have := z₀.2; omega
    have hfalse := hz₀_min ⟨z, hz_lt⟩ hz
    simp only [P, hz1_lt, dite_true, decide_eq_false_iff_not, not_lt] at hfalse
    rwa [List.getD_eq_getElem iList 0 hz1_lt, List.getD_eq_getElem iList 0 hz_lt]

/-- In Case 2 of `denPhi`, no position strictly between `ik` and `p` belongs to `gExcpSet g h w`. -/
theorem notMem_gExcpSet_of_gt_ik_lt_p {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) {y : ℕ} (hy : y ∈ gExcpSet g h w)
    {q : ℕ} :
    let iList := denPhiExcpFrom g h w y
    let kIdx := denPhiStopIdx n₀ g h w y
    let ik := iList.getD kIdx y
    let p := denPhiSplitPos g w (w.getD (ik - 1) 0)
    ik < q → q < p → q ∉ gExcpSet g h w := by
  dsimp only
  set iList := denPhiExcpFrom g h w y; set kIdx := denPhiStopIdx n₀ g h w y
  set ik := iList.getD kIdx y; set p := denPhiSplitPos g w (w.getD (ik - 1) 0)
  intro hik_lt hq_lt hqS
  have hprops := denPhi_case2_posList_props n₀ hy
  have hi_pos : 0 < iList.length := hprops.1
  have hk_lt : kIdx < iList.length := hprops.2.1
  have hik_excp : ik ∈ gExcpSet g h w := hprops.2.2.2.1
  have hi_pair : iList.Pairwise (· < ·) := (pairwise_lt_map_range_succ w.length).filter _
  have hik_eq : ik = iList[kIdx] := List.getD_eq_getElem iList y hk_lt
  have hi0_eq : iList[0] = y := (List.getD_eq_getElem iList 0 hi_pos).symm.trans hprops.2.2.1
  have hy_le_ik : y ≤ ik := by
    rw [← hi0_eq, hik_eq]
    rcases eq_or_lt_of_le (Nat.zero_le kIdx) with h0 | hpos
    · exact le_of_eq (getElem_congr_idx iList h0 hi_pos)
    · exact le_of_lt ((List.pairwise_iff_getElem.mp hi_pair) 0 kIdx hi_pos hk_lt hpos)
  obtain ⟨hq1, hq2, hq_gap, _⟩ := mem_gExcpSet_iff.mp hqS
  have hq_in : q ∈ iList := by
    simp only [iList, denPhiExcpFrom_def, List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq]
    exact ⟨⟨q - 1, by omega, by omega⟩, by omega, hqS⟩
  obtain ⟨r, hr, hget_r⟩ := List.getElem_of_mem hq_in
  have hk_lt_r : kIdx < r := by
    by_contra hnot
    have hr_le : iList[r] ≤ iList[kIdx] := by
      rcases eq_or_lt_of_le (Nat.le_of_not_lt hnot) with rfl | hlt
      · exact le_rfl
      · exact le_of_lt ((List.pairwise_iff_getElem.mp hi_pair) r kIdx hr hk_lt hlt)
    omega
  have hk1_lt : kIdx + 1 < iList.length := by omega
  have hik1_le_q : iList[kIdx + 1] ≤ q := by
    rw [← hget_r]
    rcases eq_or_lt_of_le (by omega : kIdx + 1 ≤ r) with heq | hlt
    · exact le_of_eq (getElem_congr_idx iList heq hk1_lt)
    · exact le_of_lt ((List.pairwise_iff_getElem.mp hi_pair) (kIdx + 1) r hk1_lt hr hlt)
  have hik1_S : iList[kIdx + 1] ∈ gExcpSet g h w := by
    have hik1_mem := List.getElem_mem hk1_lt
    simp only [iList, denPhiExcpFrom_def, List.mem_filter, List.mem_map, List.mem_range,
      decide_eq_true_eq] at hik1_mem
    exact hik1_mem.2.2
  obtain ⟨hik1_1, hik1_2, _⟩ := mem_gExcpSet_iff.mp hik1_S
  obtain ⟨hik1, hik2, hik_gap, _⟩ := mem_gExcpSet_iff.mp hik_excp
  have hlt_split := (lt_denPhiSplitPos_iff (g := g) (w := w) (val := w.getD (ik - 1) 0)
    hik1_1 hik1_2).mp (by omega : iList[kIdx + 1] < p)
  have hspec1 := (denPhiStopIdx_spec hg hw hy).1 hk1_lt
  rw [List.getD_eq_getElem iList y hk_lt, List.getD_eq_getElem iList 0 hk1_lt, ← hik_eq,
    List.getD_eq_getElem w 0 (by omega),
    List.getD_eq_getElem w.lexNormalForm (n₀ + 1) (by simp; omega)] at hspec1
  rw [List.getD_eq_getElem w 0 (by omega)] at hlt_split
  have hlt_q_split := (lt_denPhiSplitPos_iff (g := g) (w := w) (val := w.getD (ik - 1) 0)
    hq1 hq2).mp hq_lt
  rw [List.getD_eq_getElem w 0 (by omega)] at hlt_q_split
  have hle_lex : w.lexNormalForm[iList[kIdx + 1] - 1]'(by simp; omega) ≤
      w.lexNormalForm[q - 1]'(by simp; omega) := by
    rcases eq_or_lt_of_le hik1_le_q with heq_q | hlt_q
    · exact le_of_eq (getElem_congr_idx w.lexNormalForm (by omega) (by simp; omega))
    · exact (List.pairwise_iff_getElem.mp w.pairwise_le_lexNormalForm)
        (iList[kIdx + 1] - 1) (q - 1) (by simp; omega) (by simp; omega) (by omega)
  omega

private lemma getElem_lexNormalForm_denPhi {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h c : ℕ}
    (hg : 1 ≤ g) {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) (hc : c ≤ multSum k')
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ w.length) :
    (denPhi k' g h w c).lexNormalForm[q - 1]'(by simp; omega) =
      w.lexNormalForm[q - 1]'(by simp; omega) := by
  have hu := denPhi_mem_multiPerms (h := h) hg hw hc
  have hsw : sortedWord (Fin.snoc k' (b + 1)) = sortedWord (Fin.snoc k' b) ++ [n₀ + 1] := by
    simp [sortedWord_snoc, List.replicate_succ', List.append_assoc]
  have hlen : q - 1 < (sortedWord (Fin.snoc k' b)).length := by
    rw [length_sortedWord]; have := length_of_mem_multiPerms hw; omega
  rw [List.getElem_of_eq (lexNormalForm_of_mem_multiPerms hu) _,
    List.getElem_of_eq hsw _, List.getElem_append_left hlen,
    List.getElem_of_eq (lexNormalForm_of_mem_multiPerms hw) _]

private lemma mem_gExcpSet_denPhi_iff {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h c : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) (hc : c ≤ multSum k')
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ w.length) :
    q ∈ gExcpSet g h (denPhi k' g h w c) ↔
      w.lexNormalForm[q - 1]'(by simp; omega) + g ≤
        (denPhi k' g h w c)[q - 1]'(by simp; omega) ∧
      h ≤ (denPhi k' g h w c)[q - 1]'(by simp; omega) := by
  rw [mem_gExcpSet_iff]
  refine ⟨fun ⟨_, _, hgap, hl⟩ ↦ ?_, fun ⟨hgap, hl⟩ ↦ ⟨hq1, by simp; omega, ?_, hl⟩⟩
  · rw [getElem_lexNormalForm_denPhi hg hw hc hq1 hq2] at hgap; exact ⟨hgap, hl⟩
  · rwa [getElem_lexNormalForm_denPhi hg hw hc hq1 hq2]

private lemma mem_gExcpSet_denPhi_of_eq {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h c : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) (hc : c ≤ multSum k')
    {q : ℕ} (hq1 : 1 ≤ q) (hq2 : q ≤ w.length)
    (heq : (denPhi k' g h w c)[q - 1]'(by simp; omega) = w[q - 1]'(by omega)) :
    q ∈ gExcpSet g h (denPhi k' g h w c) ↔ q ∈ gExcpSet g h w := by
  rw [mem_gExcpSet_denPhi_iff hg hw hc hq1 hq2, heq, mem_gExcpSet_iff]
  exact ⟨fun h ↦ ⟨hq1, hq2, h⟩, fun ⟨_, _, h⟩ ↦ h⟩

private lemma notMem_gExcpSet_denPhi_of_le_prev {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h c : ℕ}
    (hg : 1 ≤ g) {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) (hc : c ≤ multSum k')
    {p q : ℕ} (hp1 : 1 ≤ p) (hpq : p ≤ q) (hq2 : q ≤ w.length) (hp_not : p ∉ gExcpSet g h w)
    (heq : (denPhi k' g h w c)[q - 1]'(by simp; omega) = w[p - 1]'(by omega)) :
    q ∉ gExcpSet g h (denPhi k' g h w c) := by
  rw [mem_gExcpSet_denPhi_iff hg hw hc (by omega) hq2, heq]
  rintro ⟨hgap, hl⟩
  have hmono : w.lexNormalForm[p - 1]'(by simp; omega) ≤
      w.lexNormalForm[q - 1]'(by simp; omega) := by
    rcases eq_or_lt_of_le hpq with rfl | hlt
    · exact le_rfl
    · exact (List.pairwise_iff_getElem.mp w.pairwise_le_lexNormalForm) (p - 1) (q - 1)
        (by simp; omega) (by simp; omega) (by omega)
  exact hp_not (mem_gExcpSet_iff.mpr ⟨hp1, by omega, by omega, hl⟩)

/-- Excedance-set transition under $\phi_{n, g, h}$: for $1 \le g$,
$\max(g + 1, h) \le n_0 + 1$, $w \in \mathfrak{S}_{M' \cup \{n^b\}}$, and $c \le m'$,
$g\mathrm{Excp}_h(\phi_{n, g, h}(w, c))$ equals $g\mathrm{Excp}_h(w)$ when $c \le s + \gamma_g$
and $g\mathrm{Excp}_h(w) \cup \{y\}$ otherwise. -/
theorem gExcpSet_denPhi {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h c : ℕ} (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n₀ + 1) {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b))
    (hc : c ≤ multSum k') :
    gExcpSet g h (denPhi k' g h w c) =
      if c ≤ (gExcpSet g h w).card + gammaSum (Fin.snoc k' 0) g then gExcpSet g h w
      else insert (gDenSpaceOfLabel k' g h w c) (gExcpSet g h w) := by
  have hg_le : g + 1 ≤ n₀ + 1 := (le_max_left _ _).trans hn
  have hh_le : h ≤ n₀ + 1 := (le_max_right _ _).trans hn
  set m' := multSum k'; set γ := gammaSum (Fin.snoc k' 0) g
  set S := gExcpSet g h w; set y := gDenSpaceOfLabel k' g h w c
  set u := denPhi k' g h w c
  have hu : u ∈ multiPerms (Fin.snoc k' (b + 1)) := denPhi_mem_multiPerms hg hw hc
  have hw_len : w.length = m' + b := by rw [length_of_mem_multiPerms hw, multSum_snoc]
  have hy_bnd := gDenSpaceOfLabel_bounds k' g h w c
  have hlbl_y : gDenLabel k' g h w y = c := gDenLabel_gDenSpaceOfLabel hg hw hc
  have hc_le_iff : c ≤ S.card + γ ↔ m' - γ < y ∨ y ∈ S := by
    rw [← hlbl_y]; exact gDenLabel_le_card_add_gamma_iff k' g h w hy_bnd.1 hy_bnd.2
  ext q
  have hq_out : ¬ (1 ≤ q ∧ q ≤ w.length) →
      (q ∈ gExcpSet g h u ↔ q ∈ (if c ≤ S.card + γ then S else insert y S)) := by
    intro hnot
    have hnu : q ∉ gExcpSet g h u := fun hm ↦ by
      have := mem_gExcpSet_le_sub_gamma hg hu hm; omega
    have hnw : q ∉ S := fun hm ↦ by have := mem_gExcpSet_le_sub_gamma hg hw hm; omega
    split_ifs with hle
    · simp [hnu, hnw]
    · have hy_le : y ≤ m' - γ := by rw [hc_le_iff] at hle; omega
      have hqy : q ≠ y := by omega
      simp [hnu, hnw, hqy]
  by_cases hq_in_range : 1 ≤ q ∧ q ≤ w.length
  swap
  · exact hq_out hq_in_range
  obtain ⟨hq1, hq2⟩ := hq_in_range
  by_cases hc0 : c = 0
  · subst hc0
    simp only [Nat.zero_le, ite_true]
    by_cases hqm : q ≤ m'
    · have heq : u[q - 1]'(by simp [u]; omega) = w[q - 1]'(by omega) := by
        rw [List.getElem_of_eq (denPhi_zero k' g h w) _]
        refine getElem_shiftInsertRight_of_notMem (n₀ + 1) w _ hq1 hq2 ?_
        simp only [List.mem_filter, decide_eq_true_eq]; omega
      exact mem_gExcpSet_denPhi_of_eq hg hw hc hq1 hq2 heq
    · exact ⟨fun hm ↦ absurd (mem_gExcpSet_le_sub_gamma hg hu hm).2 (by omega),
        fun hm ↦ absurd (mem_gExcpSet_le_sub_gamma hg hw hm).2 (by omega)⟩
  · by_cases hyS : y ∈ S
    · have hle_true : c ≤ S.card + γ := hc_le_iff.mpr (Or.inr hyS)
      simp only [hle_true, ite_true]
      set iList := denPhiExcpFrom g h w y; set kIdx := denPhiStopIdx n₀ g h w y
      set ik := iList.getD kIdx y; set p := denPhiSplitPos g w (w.getD (ik - 1) 0)
      set jList := denPhiNexcpFrom g h w p
      set posList := iList.take (kIdx + 1) ++ jList
      have hprops := denPhi_case2_posList_props n₀ hyS
      have hpair := hprops.2.2.2.2.2.2.2.1; have hbnd := hprops.2.2.2.2.2.2.2.2
      have hk_lt : kIdx < iList.length := hprops.2.1
      have hik_excp : ik ∈ S := hprops.2.2.2.1
      have hu_eq : u = shiftInsertRight (n₀ + 1) w posList :=
        denPhi_of_mem_gExcpSet k' g h w hc0 hyS
      by_cases hqp : q ∈ posList
      · obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hqp
        have hk1_le_i : kIdx + 1 ≤ iList.length := by omega
        have hlen_take : (iList.take (kIdx + 1)).length = kIdx + 1 :=
          List.length_take_of_le hk1_le_i
        by_cases hidx_i : idx < kIdx + 1
        · have hidx_len : idx < iList.length := by omega
          have hget_i : posList[idx] = iList[idx]'hidx_len := by
            rw [List.getElem_append_left (by simp [hlen_take, hidx_i]), List.getElem_take]
          have hqi_mem : q ∈ iList := hget ▸ hget_i ▸ List.getElem_mem hidx_len
          have hqS : q ∈ S := by
            simp only [iList, denPhiExcpFrom_def, List.mem_filter, decide_eq_true_eq] at hqi_mem
            exact hqi_mem.2.2
          simp only [hqS, iff_true]
          rcases idx with _ | z
          · have hq_eq_y : q = y := by
              have h0 := (List.getD_eq_getElem posList 0
                (List.length_pos_iff.mpr hprops.2.2.2.2.2.1)).symm.trans hprops.2.2.2.2.2.2.1
              omega
            subst hq_eq_y
            have huy : u[y - 1]'(by simp [u]; omega) = n₀ + 1 :=
              getElem_denPhi_space_of_pos hg hw (Nat.pos_of_ne_zero hc0) hc
            obtain ⟨_, _, hy_gap, _⟩ := mem_gExcpSet_iff.mp hyS
            have hwy_le := (mem_of_mem_multiPerms hw (List.getElem_mem
              (by omega : y - 1 < w.length))).2
            rw [mem_gExcpSet_denPhi_iff hg hw hc hq1 hq2, huy]; omega
          · have hz_lt : z < kIdx := by omega
            have hz_i : z < iList.length := by omega
            have hz1_i : z + 1 < iList.length := by omega
            have hspec2 := (denPhiStopIdx_spec hg hw hyS).2 z hz_lt
            rw [List.getD_eq_getElem iList 0 hz_i, List.getD_eq_getElem iList 0 hz1_i] at hspec2
            have hiz_mem : iList[z]'hz_i ∈ iList := List.getElem_mem hz_i
            simp only [iList, denPhiExcpFrom_def, List.mem_filter, decide_eq_true_eq] at hiz_mem
            obtain ⟨hiz1, hiz2, _, hiz_l⟩ := mem_gExcpSet_iff.mp hiz_mem.2.2
            have hiz1_mem : iList[z + 1]'hz1_i ∈ iList := List.getElem_mem hz1_i
            simp only [iList, denPhiExcpFrom_def, List.mem_filter, decide_eq_true_eq] at hiz1_mem
            obtain ⟨hiz1_1, hiz1_2, _⟩ := mem_gExcpSet_iff.mp hiz1_mem.2.2
            have hle_w : iList[z]'hz_i ≤ w.length := hiz2
            have hle_lex : iList[z + 1]'hz1_i ≤ w.length := hiz1_2
            rw [List.getD_eq_getElem w 0 (by omega),
              List.getD_eq_getElem w.lexNormalForm (n₀ + 1) (by simp; omega)] at hspec2
            have hu_get : u[q - 1]'(by simp [u]; omega) = w[iList[z]'hz_i - 1]'(by omega) := by
              rw [List.getElem_of_eq hu_eq _]
              have hlen_pos : posList.length = (kIdx + 1) + jList.length := by
                simp only [posList, List.length_append, hlen_take]
              have hz1_pos : z + 1 < posList.length := by omega
              have hsucc := getElem_shiftInsertRight_succ (n₀ + 1) w hpair hbnd (z := z) hz1_pos
              have hpz : posList[z]'(by omega) = iList[z]'hz_i := by
                rw [List.getElem_append_left (by omega), List.getElem_take]
              have hpz1 : posList[z + 1]'hz1_pos = iList[z + 1]'hz1_i := by
                rw [List.getElem_append_left (by omega), List.getElem_take]
              have hq_pos : posList[z + 1]'hz1_pos = q := hpz1.trans (hget_i.symm.trans hget)
              have hq1_eq : q - 1 = posList[z + 1]'hz1_pos - 1 := congrArg (· - 1) hq_pos.symm
              have hz1_eq : posList[z]'(by omega) - 1 = iList[z]'hz_i - 1 := congrArg (· - 1) hpz
              exact ((getElem_congr_idx _ hq1_eq _).trans hsucc).trans
                (getElem_congr_idx w hz1_eq _)
            have hq_eq_z1 : q = iList[z + 1]'hz1_i := hget.symm.trans hget_i
            rw [mem_gExcpSet_denPhi_iff hg hw hc hq1 hq2, hu_get]
            have hlex_eq := getElem_congr_idx w.lexNormalForm
              (by omega : q - 1 = iList[z + 1]'hz1_i - 1) (by simp; omega)
            exact ⟨by omega, hiz_l⟩
        · set r := idx - (kIdx + 1)
          have hlen_pos : posList.length = (kIdx + 1) + jList.length := by
            simp only [posList, List.length_append, hlen_take]
          have hr_lt : r < jList.length := by omega
          have hget_j : posList[idx] = jList[r] := by
            have hge : (iList.take (kIdx + 1)).length ≤ idx := by omega
            simpa [hlen_take, r] using List.getElem_append_right hge
          have hqj_mem : q ∈ jList := hget ▸ hget_j ▸ List.getElem_mem hr_lt
          simp only [jList, denPhiNexcpFrom_def, List.mem_filter, decide_eq_true_eq] at hqj_mem
          have hq_notS : q ∉ S := hqj_mem.2.2
          have hp_le_q : p ≤ q := hqj_mem.2.1
          simp only [hq_notS, iff_false]
          rcases eq_or_lt_of_le (by omega : kIdx + 1 ≤ idx) with hidx_eq | hidx_gt
          · have hidx_pred : idx = kIdx + 1 := hidx_eq.symm
            obtain ⟨hik1, hik2, _⟩ := mem_gExcpSet_iff.mp hik_excp
            have hik_le_w : ik ≤ w.length := hik2
            have hu_get : u[q - 1]'(by simp [u]; omega) = w[ik - 1]'(by omega) := by
              rw [List.getElem_of_eq hu_eq _]
              have hk1_pos : kIdx + 1 < posList.length := by omega
              have hsucc := getElem_shiftInsertRight_succ (n₀ + 1) w hpair hbnd (z := kIdx) hk1_pos
              have hp_k : posList[kIdx]'(by omega) = ik := by
                rw [List.getElem_append_left (by omega), List.getElem_take]
                exact (List.getD_eq_getElem iList y hk_lt).symm
              have hp_k1 : posList[kIdx + 1]'hk1_pos = q := by
                have : kIdx + 1 = idx := hidx_pred.symm
                exact (getElem_congr_idx posList this _).trans hget
              have hq1_eq : q - 1 = posList[kIdx + 1]'hk1_pos - 1 := congrArg (· - 1) hp_k1.symm
              have hik1_eq : posList[kIdx]'(by omega) - 1 = ik - 1 := congrArg (· - 1) hp_k
              exact ((getElem_congr_idx _ hq1_eq _).trans hsucc).trans
                (getElem_congr_idx w hik1_eq _)
            have hsplit_le := (denPhiSplitPos_le_iff (g := g) (w := w)
              (val := w.getD (ik - 1) 0) hq1 hq2).mp hp_le_q
            rw [List.getD_eq_getElem w 0 (by omega)] at hsplit_le
            rw [mem_gExcpSet_denPhi_iff hg hw hc hq1 hq2, hu_get]; omega
          · set r₀ := r - 1
            have hr₀_lt : r₀ < jList.length := by omega
            have hprev_mem : jList[r₀] ∈ jList := List.getElem_mem hr₀_lt
            have hprev_12 : 1 ≤ jList[r₀] ∧ jList[r₀] ≤ w.length := by
              have hmem := hprev_mem
              simp only [jList, denPhiNexcpFrom_def, List.mem_filter, List.mem_map, List.mem_range,
                decide_eq_true_eq] at hmem
              obtain ⟨⟨a0, ha0, hget_a0⟩, _, _⟩ := hmem
              change a0 + 1 = jList[r₀] at hget_a0
              omega
            have hprev_1 := hprev_12.1
            have hprev_2 := hprev_12.2
            have hprev_notS : jList[r₀] ∉ S := by
              have hmem := hprev_mem
              simp only [jList, denPhiNexcpFrom_def, List.mem_filter, decide_eq_true_eq] at hmem
              exact hmem.2.2
            have hj_pair : jList.Pairwise (· < ·) := (pairwise_lt_map_range_succ w.length).filter _
            have hprev_lt : jList[r₀] < q := by
              rw [← hget, hget_j]
              exact (List.pairwise_iff_getElem.mp hj_pair) r₀ r hr₀_lt hr_lt (by omega)
            have hu_get : u[q - 1]'(by simp [u]; omega) = w[jList[r₀] - 1]'(by omega) := by
              rw [List.getElem_of_eq hu_eq _]
              have hcur_lt : kIdx + 1 + r₀ + 1 < posList.length := by omega
              have hsucc := getElem_shiftInsertRight_succ (n₀ + 1) w hpair hbnd
                (z := kIdx + 1 + r₀) hcur_lt
              have hprev_pos : posList[kIdx + 1 + r₀]'(by omega) = jList[r₀] := by
                have hge : (iList.take (kIdx + 1)).length ≤ kIdx + 1 + r₀ := by omega
                simpa [hlen_take] using List.getElem_append_right hge
              have hcur_pos : posList[kIdx + 1 + r₀ + 1]'hcur_lt = q := by
                have : kIdx + 1 + r₀ + 1 = idx := by omega
                exact (getElem_congr_idx posList this _).trans hget
              have hq1_eq : q - 1 = posList[kIdx + 1 + r₀ + 1]'hcur_lt - 1 :=
                congrArg (· - 1) hcur_pos.symm
              have hp1_eq : posList[kIdx + 1 + r₀]'(by omega) - 1 = jList[r₀] - 1 :=
                congrArg (· - 1) hprev_pos
              exact ((getElem_congr_idx _ hq1_eq _).trans hsucc).trans
                (getElem_congr_idx w hp1_eq _)
            exact notMem_gExcpSet_denPhi_of_le_prev hg hw hc hprev_1 hprev_lt.le hq2
              hprev_notS hu_get
      · have heq : u[q - 1]'(by simp [u]; omega) = w[q - 1]'(by omega) := by
          rw [List.getElem_of_eq hu_eq _]
          exact getElem_shiftInsertRight_of_notMem (n₀ + 1) w posList hq1 hq2 hqp
        exact mem_gExcpSet_denPhi_of_eq hg hw hc hq1 hq2 heq
    · have hy_ne_last : y ≠ m' + 1 := fun heq ↦ by
        rw [heq, gDenLabel_last] at hlbl_y; exact hc0 hlbl_y.symm
      have hy_le_m' : y ≤ m' := by omega
      have hy_le_w : y ≤ w.length := by omega
      set jList := denPhiNexcpFrom g h w (y + 1)
      set posList := y :: jList
      have hprops := denPhi_case3_posList_props g h w hy_bnd.1 hy_le_w
      have hu_eq : u = shiftInsertRight (n₀ + 1) w posList :=
        denPhi_of_notMem_gExcpSet k' g h w hc0 hyS
      by_cases hqp : q ∈ posList
      · rcases List.mem_cons.mp hqp with rfl | hqj
        · have huy : u[y - 1]'(by simp [u]; omega) = n₀ + 1 :=
            getElem_denPhi_space_of_pos hg hw (Nat.pos_of_ne_zero hc0) hc
          have hlex_w := lexNormalForm_of_mem_multiPerms hw
          have hsw_eq : w.lexNormalForm[y - 1]'(by simp; omega) =
              (sortedWord (Fin.snoc k' b))[y - 1]'(by
                rw [length_sortedWord, multSum_snoc]; omega) := by simp [hlex_w]
          have hgt_iff := getElem_sortedWord_snoc_gt_sub_iff k' 0 b (g := g)
            (j := y - 1) (by omega)
          rw [mem_gExcpSet_denPhi_iff hg hw hc hq1 hq2, huy, hsw_eq]
          simp only [hh_le, and_true, hc_le_iff, hyS, or_false]
          by_cases hgt : m' - γ < y
          · simp only [hgt, ite_true, hyS, iff_false]
            have := hgt_iff.mpr (by omega); omega
          · simp only [hgt, ite_false, Finset.mem_insert_self, iff_true]
            have := mt hgt_iff.mp (by omega); omega
        · obtain ⟨r, hr, hget⟩ := List.getElem_of_mem hqj
          have hqj_mem : q ∈ jList := hqj
          simp only [jList, denPhiNexcpFrom_def, List.mem_filter, List.mem_map, List.mem_range,
            decide_eq_true_eq] at hqj_mem
          have hq_notS : q ∉ S := hqj_mem.2.2
          have hqy : q ≠ y := by omega
          have hy_lt_q : y < q := by omega
          have hq_not_rhs : q ∉ (if c ≤ S.card + γ then S else insert y S) := by
            split_ifs <;> simp [hq_notS, hqy]
          simp only [hq_not_rhs, iff_false]
          have hlen_pos : posList.length = jList.length + 1 := rfl
          rcases r with _ | r'
          · have hu_get : u[q - 1]'(by simp [u]; omega) = w[y - 1]'(by omega) := by
              rw [List.getElem_of_eq hu_eq _]
              have h1_lt : 1 < posList.length := by rw [hlen_pos]; exact Nat.succ_lt_succ hr
              have hsucc := getElem_shiftInsertRight_succ (n₀ + 1) w hprops.1 hprops.2
                (z := 0) h1_lt
              have hq_j0 : posList[1]'h1_lt = q := hget
              have hq1_eq : q - 1 = posList[1]'h1_lt - 1 := congrArg (· - 1) hq_j0.symm
              exact ((getElem_congr_idx _ hq1_eq _).trans hsucc).trans rfl
            exact notMem_gExcpSet_denPhi_of_le_prev hg hw hc hy_bnd.1 hy_lt_q.le hq2 hyS hu_get
          · have hr'_lt : r' < jList.length := by omega
            have hprev_mem : jList[r'] ∈ jList := List.getElem_mem hr'_lt
            have hprev_12 : 1 ≤ jList[r'] ∧ jList[r'] ≤ w.length := by
              have hmem := hprev_mem
              simp only [jList, denPhiNexcpFrom_def, List.mem_filter, List.mem_map, List.mem_range,
                decide_eq_true_eq] at hmem
              obtain ⟨⟨a0, ha0, hget_a0⟩, _, _⟩ := hmem
              change a0 + 1 = jList[r'] at hget_a0
              omega
            have hprev_1 := hprev_12.1
            have hprev_2 := hprev_12.2
            have hprev_notS : jList[r'] ∉ S := by
              have hmem := hprev_mem
              simp only [jList, denPhiNexcpFrom_def, List.mem_filter, decide_eq_true_eq] at hmem
              exact hmem.2.2
            have hj_pair : jList.Pairwise (· < ·) := (pairwise_lt_map_range_succ w.length).filter _
            have hprev_lt : jList[r'] < q := by
              rw [← hget]; exact (List.pairwise_iff_getElem.mp hj_pair) r' (r' + 1) hr'_lt hr
                (Nat.lt_succ_self _)
            have hu_get : u[q - 1]'(by simp [u]; omega) = w[jList[r'] - 1]'(by omega) := by
              rw [List.getElem_of_eq hu_eq _]
              have hcur_lt : r' + 2 < posList.length := by rw [hlen_pos]; exact Nat.succ_lt_succ hr
              have hsucc := getElem_shiftInsertRight_succ (n₀ + 1) w hprops.1 hprops.2
                (z := r' + 1) hcur_lt
              have hq_p : posList[r' + 2]'hcur_lt = q := hget
              have hr_p : posList[r' + 1]'(by omega) = jList[r'] := rfl
              have hq1_eq : q - 1 = posList[r' + 2]'hcur_lt - 1 := congrArg (· - 1) hq_p.symm
              have hp1_eq : posList[r' + 1]'(by omega) - 1 = jList[r'] - 1 :=
                congrArg (· - 1) hr_p
              exact ((getElem_congr_idx _ hq1_eq _).trans hsucc).trans
                (getElem_congr_idx w hp1_eq _)
            exact notMem_gExcpSet_denPhi_of_le_prev hg hw hc hprev_1 hprev_lt.le hq2
              hprev_notS hu_get
      · have hqy : q ≠ y := fun h ↦ hqp (h ▸ List.mem_cons_self)
        have heq : u[q - 1]'(by simp [u]; omega) = w[q - 1]'(by omega) := by
          rw [List.getElem_of_eq hu_eq _]
          exact getElem_shiftInsertRight_of_notMem (n₀ + 1) w posList hq1 hq2 hqp
        have hmem_eq : q ∈ gExcpSet g h u ↔ q ∈ S := by
          simpa [u, S] using mem_gExcpSet_denPhi_of_eq hg hw hc hq1 hq2 heq
        rw [hmem_eq]; split_ifs <;> simp [hqy]

end DenPhiStats

end Papers.arxiv_2601_20201
