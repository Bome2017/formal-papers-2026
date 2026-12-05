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


public import Papers.arxiv_2601_20201.DenForwardExcp

/-!
# Excedance, Denert, and Refined Excedance Transitions under $\phi_{n, g, h}$

Transition identities in Lean with standard axioms for the forward insertion map
`denPhi` ($\phi_{n, g, h}$) from `Papers.arxiv_2601_20201.DenForward`:

1. **Excedance-set and Denert-statistic transitions**: `denPhiStopIdx_spec`,
   `notMem_gExcpSet_of_gt_ik_lt_p`, `gExcpSet_denPhi`, and `gDen_denPhi`.
2. **Refined excedance-number transition**: `gExc_eq_card_filter_gExcpSet`,
   `card_gExcpSet_le_gExc_add_deltaSum`, and `gExc_denPhi`.

## Main declarations

- `Papers.arxiv_2601_20201.denPhiStopIdx_spec`: optimality specification of the cutoff index in
  Case 2 of `denPhi`.
- `Papers.arxiv_2601_20201.gExcpSet_denPhi`, `Papers.arxiv_2601_20201.gDen_denPhi`: evolution
  of $g\mathrm{Excp}_h$ and $g\mathrm{den}_h$ under `denPhi`.
- `Papers.arxiv_2601_20201.gExc_eq_card_filter_gExcpSet`,
  `Papers.arxiv_2601_20201.gExc_denPhi`: filter characterization and transition of
  $g\mathrm{exc}_\ell$ under `denPhi`.

## Source correspondence

Source: `den1.31.tex` (`arXiv:2601.20201v1`), Subsection 2.1 (lines
1089–1280):
- Lines 1089–1237 (Lemma 2.5): `denPhiStopIdx_spec`,
  `notMem_gExcpSet_of_gt_ik_lt_p`, `gExcpSet_denPhi`, `gDen_denPhi`.
- Lines 1240–1280 (Lemma 2.6): `gExc_eq_card_filter_gExcpSet`,
  `card_gExcpSet_le_gExc_add_deltaSum`, `gExc_denPhi`.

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


/-! ### 1. Denert-Statistic Transition under `\phi_{n, g, h}` -/

section DenPhiStats

private def posRange (m : ℕ) : List ℕ := (List.range m).map (· + 1)

private lemma posRange_succ (m : ℕ) : posRange (m + 1) = posRange m ++ [m + 1] := by
  simp [posRange, List.range_succ]

private lemma pairwise_lt_posRange (m : ℕ) : (posRange m).Pairwise (· < ·) :=
  pairwise_lt_map_range_succ m

private lemma filter_beq_posRange {m y : ℕ} (hy1 : 1 ≤ y) (hy2 : y ≤ m) :
    (posRange m).filter (· == y) = [y] := by
  have hdecomp : m = (y - 1) + 1 + (m - y) := by omega
  simp only [posRange]
  conv_lhs => rw [hdecomp, List.range_add, List.range_add, List.map_append,
    List.map_append, List.filter_append, List.filter_append]
  have hl : ((List.range (y - 1)).map (· + 1)).filter (· == y) = [] :=
    List.filter_eq_nil_iff.mpr fun _ hx ↦ by
      simp only [List.mem_map, List.mem_range] at hx; obtain ⟨a, ha, rfl⟩ := hx; simp; omega
  have hm : ((List.map (y - 1 + ·) (List.range 1)).map (· + 1)).filter (· == y) = [y] := by
    simp [show y - 1 + 1 = y by omega]
  have hr : ((List.map ((y - 1) + 1 + ·) (List.range (m - y))).map (· + 1)).filter (· == y) = [] :=
    List.filter_eq_nil_iff.mpr fun _ hx ↦ by
      simp only [List.mem_map, List.mem_range] at hx; obtain ⟨_, ⟨a, _, rfl⟩, rfl⟩ := hx
      simp; omega
  rw [hl, hm, hr]; simp

private lemma map_posRange_getD (v : List ℕ) :
    (posRange v.length).map (fun q ↦ v.getD (q - 1) 0) = v := by
  refine List.ext_getElem (by simp [posRange]) fun i hi1 hi2 ↦ ?_
  simp only [posRange, List.getElem_map, List.getElem_range, Nat.add_sub_cancel]
  exact List.getD_eq_getElem v 0 hi2

private def subwordAt (v : List ℕ) (P : ℕ → Bool) : List ℕ :=
  ((posRange v.length).filter P).map fun q ↦ v.getD (q - 1) 0

private lemma map_finRange_succ_eq_posRange (m : ℕ) :
    (List.finRange m).map (fun idx : Fin m ↦ idx.1 + 1) = posRange m :=
  List.ext_getElem (by simp [posRange]) fun i _ _ ↦ by simp [posRange]

private lemma gExcWord_eq_subwordAt (g h : ℕ) (v : List ℕ) :
    gExcWord g h v = subwordAt v (fun q ↦ decide (q ∈ gExcpSet g h v)) := by
  rw [gExcWord_def, extractSubword_eq_map_filter_finRange]
  unfold subwordAt
  rw [← map_finRange_succ_eq_posRange v.length, List.filter_map, List.map_map]
  have hflt : (List.finRange v.length).filter (fun idx ↦ decide (idx ∈ gExcpFinSet g h v)) =
      (List.finRange v.length).filter
        ((fun q ↦ decide (q ∈ gExcpSet g h v)) ∘ fun idx : Fin v.length ↦ idx.1 + 1) := by
    refine List.filter_congr fun idx _ ↦ ?_
    simp [mem_gExcpFinSet_iff, mem_gExcpSet_iff, idx.2]
  rw [hflt]
  refine List.map_congr_left fun idx _ ↦ ?_
  simp

private lemma gNexcWord_eq_subwordAt (g h : ℕ) (v : List ℕ) :
    gNexcWord g h v = subwordAt v (fun q ↦ decide (q ∉ gExcpSet g h v)) := by
  rw [gNexcWord_def, extractSubword_eq_map_filter_finRange]
  unfold subwordAt
  rw [← map_finRange_succ_eq_posRange v.length, List.filter_map, List.map_map]
  have hflt : (List.finRange v.length).filter (fun idx ↦ decide (idx ∈ (gExcpFinSet g h v)ᶜ)) =
      (List.finRange v.length).filter
        ((fun q ↦ decide (q ∉ gExcpSet g h v)) ∘ fun idx : Fin v.length ↦ idx.1 + 1) := by
    refine List.filter_congr fun idx _ ↦ ?_
    simp [mem_gExcpFinSet_iff, mem_gExcpSet_iff, idx.2]
  rw [hflt]
  refine List.map_congr_left fun idx _ ↦ ?_
  simp

private lemma filter_split_lt :
    ∀ {L : List ℕ}, L.Pairwise (· < ·) → ∀ (P : ℕ → Bool) (K : ℕ),
      L.filter P = L.filter (fun q ↦ P q && decide (q < K)) ++
        L.filter (fun q ↦ P q && decide (K ≤ q))
  | [], _, _, _ => rfl
  | a :: as, hpair, P, K => by
      obtain ⟨ha_lt, has_pair⟩ := List.pairwise_cons.mp hpair
      by_cases hak : a < K
      · have hnk : ¬ (K ≤ a) := by omega
        simp only [List.filter_cons, hak, decide_true, Bool.and_true, hnk, decide_false,
          Bool.and_false]
        rw [filter_split_lt has_pair P K]
        by_cases hpa : P a <;> simp [hpa]
      · have hk_le : K ≤ a := by omega
        have hfirst : (a :: as).filter (fun q ↦ P q && decide (q < K)) = [] :=
          List.filter_eq_nil_iff.mpr fun q hq ↦ by
            rcases List.mem_cons.mp hq with rfl | hq_as
            · simp [hak]
            · have := ha_lt q hq_as; simp [show ¬ (q < K) by omega]
        have hsec : (a :: as).filter (fun q ↦ P q && decide (K ≤ q)) = (a :: as).filter P :=
          List.filter_congr fun q hq ↦ by
            rcases List.mem_cons.mp hq with rfl | hq_as
            · simp [hk_le]
            · have := ha_lt q hq_as; simp [show K ≤ q by omega]
        rw [hfirst, hsec, List.nil_append]

private lemma imv_insert_middle (A B : List ℕ) (x : ℕ) :
    imv (A ++ [x] ++ B) = imv (A ++ B) + A.countP (x ≤ ·) + B.countP (· ≤ x) := by
  have hsum : ∀ L : List ℕ,
      (L.map fun a ↦ (x :: B).countP (· ≤ a)).sum =
        L.countP (x ≤ ·) + (L.map fun a ↦ B.countP (· ≤ a)).sum := by
    intro L; induction L with
    | nil => simp
    | cons a as ih =>
        rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
          List.countP_cons, List.countP_cons]
        by_cases hxa : x ≤ a <;>
          simp only [decide_eq_true_eq, hxa, ite_true, ite_false] <;> omega
  rw [List.append_assoc, imv_append, List.singleton_append, imv_cons, hsum A, imv_append]
  omega

private lemma inv_insert_middle (A B : List ℕ) (x : ℕ) :
    inv (A ++ [x] ++ B) = inv (A ++ B) + A.countP (x < ·) + B.countP (· < x) := by
  have hsum : ∀ L : List ℕ,
      (L.map fun a ↦ (x :: B).countP (· < a)).sum =
        L.countP (x < ·) + (L.map fun a ↦ B.countP (· < a)).sum := by
    intro L; induction L with
    | nil => simp
    | cons a as ih =>
        rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons,
          List.countP_cons, List.countP_cons]
        by_cases hxa : x < a <;>
          simp only [decide_eq_true_eq, hxa, ite_true, ite_false] <;> omega
  rw [List.append_assoc, inv_append, List.singleton_append, inv_cons, hsum A, inv_append]
  omega

private lemma map_shiftInsertRight_suffix_append_last (val : ℕ) (w pref suff : List ℕ)
    (hpair : (pref ++ suff).Pairwise (· < ·))
    (hbnd : ∀ q ∈ pref ++ suff, 1 ≤ q ∧ q ≤ w.length) :
    let u := shiftInsertRight val w (pref ++ suff)
    let headVal := if h : pref = [] then val
      else w.getD (pref[pref.length - 1]'(Nat.sub_lt (List.length_pos_iff.mpr h) Nat.one_pos) - 1) 0
    (suff.map fun q ↦ u.getD (q - 1) 0) ++ [u.getD w.length 0] =
      headVal :: suff.map fun q ↦ w.getD (q - 1) 0 := by
  dsimp only
  set posList := pref ++ suff
  set u := shiftInsertRight val w posList
  have hu_len : u.length = w.length + 1 := length_shiftInsertRight val w posList
  refine List.ext_getElem (by simp) fun t ht1 ht2 ↦ ?_
  have ht_le : t ≤ suff.length := by simp at ht2; omega
  have hext_idx : (posList ++ [w.length + 1])[pref.length + t]'(by simp [posList]; omega) =
      if ht_lt : t < suff.length then suff[t] else w.length + 1 := by
    split_ifs with ht_lt
    · rw [List.getElem_append_left (by simp [posList]; omega)]
      simp [posList]
    · have heq : pref.length + t = posList.length := by simp [posList]; omega
      simp [heq]
  have hlhs : ((suff.map fun q ↦ u.getD (q - 1) 0) ++ [u.getD w.length 0])[t] =
      u[(posList ++ [w.length + 1])[pref.length + t]'(by simp [posList]; omega) - 1]'(by
        by_cases ht_lt : t < suff.length
        · have hmem : suff[t] ∈ posList := List.mem_append_right _ (List.getElem_mem ht_lt)
          have := hbnd suff[t] hmem; simp [u, hext_idx, ht_lt]; omega
        · simp [u, hext_idx, ht_lt]) := by
    by_cases ht_lt : t < suff.length
    · have hmem : suff[t] ∈ posList := List.mem_append_right _ (List.getElem_mem ht_lt)
      have hb := hbnd suff[t] hmem
      rw [List.getElem_append_left (by simp [ht_lt]), List.getElem_map,
        List.getD_eq_getElem u 0 (by omega)]
      exact getElem_congr_idx u (by simp [hext_idx, ht_lt]) _
    · have ht_eq : t = suff.length := by omega
      subst ht_eq
      have hlen_map : (suff.map fun q ↦ u.getD (q - 1) 0).length = suff.length := by simp
      have hget_rhs : ((suff.map fun q ↦ u.getD (q - 1) 0) ++ [u.getD w.length 0])[suff.length] =
          u.getD w.length 0 := by
        rw [List.getElem_append_right (by omega)]
        simp
      rw [hget_rhs, List.getD_eq_getElem u 0 (by omega)]
      exact getElem_congr_idx u (by simp [hext_idx]) _
  rw [hlhs]
  rcases t with _ | t'
  · simp only [Nat.add_zero, List.getElem_cons_zero]
    by_cases hp_nil : pref = []
    · subst hp_nil
      simpa using getElem_shiftInsertRight_extPos_zero val w hpair hbnd
    · simp only [hp_nil, dite_false]
      have hp_pos : 0 < pref.length := List.length_pos_iff.mpr hp_nil
      have hz_lt : pref.length - 1 < posList.length := by simp [posList]; omega
      have hsucc := getElem_shiftInsertRight_extPos_succ val w hpair hbnd hz_lt
      have hp_last : posList[pref.length - 1]'hz_lt = pref[pref.length - 1]'(by omega) :=
        List.getElem_append_left (by omega)
      have hb_last := hbnd (pref[pref.length - 1]'(by omega))
        (List.mem_append_left _ (List.getElem_mem (by omega)))
      have hidx_eq :
          (posList ++ [w.length + 1])[pref.length + 0]'(by simp [posList]) - 1 =
            (posList ++ [w.length + 1])[(pref.length - 1) + 1]'(by simp [posList]; omega) - 1 := by
        have h1 : pref.length + 0 = (pref.length - 1) + 1 := by omega
        exact congrArg (· - 1) (getElem_congr_idx (posList ++ [w.length + 1]) h1 _)
      have hw_idx_eq : posList[pref.length - 1]'hz_lt - 1 =
          pref[pref.length - 1]'(Nat.sub_lt hp_pos Nat.one_pos) - 1 := congrArg (· - 1) hp_last
      rw [List.getD_eq_getElem w 0 (by omega)]
      exact ((getElem_congr_idx u hidx_eq _).trans hsucc).trans
        (getElem_congr_idx w hw_idx_eq _)
  · have ht'_lt : t' < suff.length := by omega
    simp only [List.getElem_cons_succ, List.getElem_map]
    have hz_lt : pref.length + t' < posList.length := by simp [posList]; omega
    have hsucc := getElem_shiftInsertRight_extPos_succ val w hpair hbnd hz_lt
    have hp_get : posList[pref.length + t']'hz_lt = suff[t'] := by
      simp [posList]
    have hb_t := hbnd suff[t'] (List.mem_append_right _ (List.getElem_mem ht'_lt))
    have hidx_eq :
        (posList ++ [w.length + 1])[pref.length + (t' + 1)]'(by simp [posList]; omega) - 1 =
          (posList ++ [w.length + 1])[(pref.length + t') + 1]'(by simp [posList]; omega) - 1 := by
      have h1 : pref.length + (t' + 1) = (pref.length + t') + 1 := by omega
      exact congrArg (· - 1) (getElem_congr_idx (posList ++ [w.length + 1]) h1 _)
    have hw_idx_eq : posList[pref.length + t']'hz_lt - 1 = suff[t'] - 1 :=
      congrArg (· - 1) hp_get
    rw [List.getD_eq_getElem w 0 (by omega)]
    exact ((getElem_congr_idx u hidx_eq _).trans hsucc).trans
      (getElem_congr_idx w hw_idx_eq _)

private def gapOfVal (g : ℕ) (v : List ℕ) (x : ℕ) : ℕ :=
  v.countP fun z ↦ decide (x < z + g ∧ z < x)

private lemma sum_gExcpSet_denGapCount (g h : ℕ) (v : List ℕ) :
    (∑ i ∈ gExcpSet g h v, denGapCount g v i) =
      ((gExcWord g h v).map (gapOfVal g v)).sum := by
  rw [gExcWord_eq_subwordAt, subwordAt, List.map_map]
  set L := (posRange v.length).filter (fun q ↦ decide (q ∈ gExcpSet g h v))
  have hnod : L.Nodup := ((pairwise_lt_posRange v.length).filter _).imp ne_of_lt
  have hto : L.toFinset = gExcpSet g h v := by
    ext q; simp only [L, List.mem_toFinset, List.mem_filter, posRange, List.mem_map, List.mem_range,
      decide_eq_true_eq]
    refine ⟨fun ⟨_, hqS⟩ ↦ hqS, fun hqS ↦ ?_⟩
    obtain ⟨hq1, hq2, _⟩ := mem_gExcpSet_iff.mp hqS
    exact ⟨⟨q - 1, by omega, by omega⟩, hqS⟩
  rw [← hto, List.sum_toFinset _ hnod]
  refine congrArg List.sum (List.map_congr_left fun q hq ↦ ?_)
  simp only [L, List.mem_filter, decide_eq_true_eq] at hq
  obtain ⟨hq1, hq2, _⟩ := mem_gExcpSet_iff.mp hq.2
  simp only [Function.comp_apply, List.getD_eq_getElem v 0 (by omega : q - 1 < v.length), gapOfVal]
  exact denGapCount_eq_countP g v hq1 hq2

private lemma gapOfVal_denPhi_eq {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h c x : ℕ} (hg : 1 ≤ g)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) (hc : c ≤ multSum k')
    (hx : x ≤ n₀ + 1) :
    gapOfVal g (denPhi k' g h w c) x = gapOfVal g w x := by
  unfold gapOfVal
  rw [(perm_denPhi h hg hw hc).countP_eq, List.countP_cons_of_neg (by simp; omega)]

private lemma gapOfVal_top_eq_gammaSum {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g : ℕ}
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) :
    gapOfVal g w (n₀ + 1) = gammaSum (Fin.snoc k' 0) g := by
  have hγ : gammaSum (Fin.snoc k' 0) g ≤ multSum k' := gammaSum_snoc_le_multSum k' 0 g
  unfold gapOfVal
  have hcnt_lex : w.countP (fun z ↦ decide (n₀ + 1 < z + g ∧ z < n₀ + 1)) =
      w.lexNormalForm.countP (fun z ↦ decide (n₀ + 1 < z + g ∧ z < n₀ + 1)) :=
    (w.perm_lexNormalForm.symm).countP_eq _
  rw [hcnt_lex, lexNormalForm_of_mem_multiPerms hw]
  set s := sortedWord (Fin.snoc k' b)
  have hcard : s.countP (fun z ↦ decide (n₀ + 1 < z + g ∧ z < n₀ + 1)) =
      (Finset.univ.filter fun j : Fin s.length ↦
        n₀ + 1 < s[j.1]'j.2 + g ∧ s[j.1]'j.2 < n₀ + 1).card := by
    have h1 : ∀ u : List ℕ, ∀ p : ℕ → Bool,
        (Finset.univ.filter fun j : Fin u.length ↦ p u[j.1] = true).card = u.countP p := by
      intro u p; induction u with
      | nil => simp
      | cons a as ih =>
          change (Finset.univ.filter fun j : Fin (as.length + 1) ↦ p (a :: as)[j.1] = true).card = _
          rw [Finset.card_filter, Fin.sum_univ_succ]
          simp only [Fin.val_zero, List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ,
            ← Finset.card_filter, ih, List.countP_cons]
          by_cases hpa : p a = true <;> simp [hpa, Nat.add_comm]
    have h1s := (h1 s (fun z ↦ decide (n₀ + 1 < z + g ∧ z < n₀ + 1))).symm
    convert h1s using 2
    ext j; simp
  rw [hcard]
  have himg : (Finset.univ.filter fun j : Fin s.length ↦
      n₀ + 1 < s[j.1]'j.2 + g ∧ s[j.1]'j.2 < n₀ + 1).image Fin.val =
      Finset.Ico (multSum k' - gammaSum (Fin.snoc k' 0) g) (multSum k') := by
    ext idx
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    refine ⟨fun ⟨j, ⟨hgt, hlt⟩, hj_eq⟩ ↦ ?_, fun ⟨hlo, hhi⟩ ↦ ?_⟩
    · subst hj_eq
      have hle_j : s[j.1]'j.2 ≤ n₀ := by omega
      have hj_m : j.1 < multSum k' :=
        (getElem_sortedWord_snoc_le_init_iff k' b j.1 j.2).mp hle_j
      exact ⟨(getElem_sortedWord_snoc_gt_sub_iff k' 0 b hj_m).mp hgt, hj_m⟩
    · have hj_len : idx < s.length := by rw [length_sortedWord, multSum_snoc]; omega
      have hle_idx := (getElem_sortedWord_snoc_le_init_iff k' b idx hj_len).mpr hhi
      have hgt_idx := (getElem_sortedWord_snoc_gt_sub_iff k' 0 b hhi).mpr hlo
      refine ⟨⟨idx, hj_len⟩, ⟨hgt_idx, ?_⟩, rfl⟩
      change (sortedWord (Fin.snoc k' b))[idx]'hj_len < n₀ + 1; omega
  rw [← Finset.card_image_of_injective _ Fin.val_injective, himg, Nat.card_Ico]; omega

private lemma countP_map_filter_split {L : List ℕ} (f : ℕ → ℕ) (b Q : ℕ → Bool) :
    (L.map f).countP Q = ((L.filter b).map f).countP Q +
      ((L.filter fun x ↦ !b x).map f).countP Q := by
  simp only [List.countP_map]
  induction L with
  | nil => simp
  | cons a as ih =>
      rcases hba : b a <;> simp [hba, List.countP_cons, ih] <;> omega

/-- Denert-statistic transition under $\phi_{n, g, h}$: when no $n$ precedes the space labeled by
$c$ in $w$, $g\mathrm{den}_h(\phi_{n, g, h}(w, c)) = g\mathrm{den}_h(w) + c$. -/
theorem gDen_denPhi {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h c : ℕ} (hg : 1 ≤ g)
    (hn : max (g + 1) h ≤ n₀ + 1) {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b))
    (hc : c ≤ multSum k')
    (hno_n : ∀ j : ℕ, (hj : j + 1 < gDenSpaceOfLabel k' g h w c) →
      w[j]'(by
        have := gDenSpaceOfLabel_bounds k' g h w c; have := length_of_mem_multiPerms hw
        simp [multSum_snoc] at *; omega) ≠ n₀ + 1) :
    gDen g h (denPhi k' g h w c) = gDen g h w + c := by
  set m' := multSum k'; set γ := gammaSum (Fin.snoc k' 0) g
  set S := gExcpSet g h w; set y := gDenSpaceOfLabel k' g h w c
  set u := denPhi k' g h w c
  have hu : u ∈ multiPerms (Fin.snoc k' (b + 1)) := denPhi_mem_multiPerms hg hw hc
  have hw_len : w.length = m' + b := by rw [length_of_mem_multiPerms hw, multSum_snoc]
  have hu_len : u.length = w.length + 1 := length_denPhi k' g h w c
  have hy_bnd : 1 ≤ y ∧ y ≤ m' + 1 := gDenSpaceOfLabel_bounds k' g h w c
  have hlbl_y : gDenLabel k' g h w y = c := gDenLabel_gDenSpaceOfLabel hg hw hc
  have hsub_S : S ⊆ Finset.Icc 1 (m' - γ) := gExcpSet_subset_Icc_sub_gamma h hg hw
  have hexcp_u := gExcpSet_denPhi (c := c) hg hn hw hc
  have htop_not_u : w.length + 1 ∉ gExcpSet g h u := fun hm ↦ by
    have := mem_gExcpSet_le_sub_gamma hg hu hm; omega
  have hlt_top_of_lt_y : ∀ q, 1 ≤ q → q < y → w.getD (q - 1) 0 < n₀ + 1 := fun q hq1 hqy ↦ by
    rw [List.getD_eq_getElem w 0 (by omega)]
    have hbnd_q := (mem_of_mem_multiPerms hw (List.getElem_mem (by omega : q - 1 < w.length))).2
    have hne_q := hno_n (q - 1) (by omega)
    omega
  by_cases hc0 : c = 0
  · subst hc0
    have hy0 : y = m' + 1 := gDenSpaceOfLabel_zero hg hw
    have hexcp_eq : gExcpSet g h u = S := by simpa [u, S, γ] using hexcp_u
    have hexc_word : gExcWord g h u = gExcWord g h w := by
      rw [gExcWord_eq_subwordAt, gExcWord_eq_subwordAt]
      unfold subwordAt
      rw [hu_len, posRange_succ, List.filter_append, hexcp_eq]
      have hnot_top : ¬ (w.length + 1 ∈ S) := fun hm ↦ by
        have := mem_gExcpSet_le_sub_gamma hg hw hm; omega
      simp only [List.filter_singleton, hnot_top, decide_false, Bool.cond_false, List.append_nil]
      refine List.map_congr_left fun q hq ↦ ?_
      simp only [List.mem_filter, decide_eq_true_eq] at hq
      have hqm := mem_gExcpSet_le_sub_gamma hg hw hq.2
      rw [List.getD_eq_getElem u 0 (by omega), List.getD_eq_getElem w 0 (by omega)]
      exact getElem_denPhi_of_lt_space hg hw (by omega)
    have hsum_eq : (∑ i ∈ gExcpSet g h u, (i + denGapCount g u i)) =
        ∑ i ∈ S, (i + denGapCount g w i) := by
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_gExcpSet_denGapCount,
        sum_gExcpSet_denGapCount, hexcp_eq, hexc_word]
      refine congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun x hx ↦ ?_))
      rw [gExcWord_eq_subwordAt, subwordAt, List.mem_map] at hx
      obtain ⟨q, hq, rfl⟩ := hx
      simp only [List.mem_filter, decide_eq_true_eq] at hq
      obtain ⟨hq1, hq2, _⟩ := mem_gExcpSet_iff.mp hq.2
      rw [List.getD_eq_getElem w 0 (by omega)]
      exact gapOfVal_denPhi_eq hg hw (Nat.zero_le _)
        (mem_of_mem_multiPerms hw (List.getElem_mem (by omega))).2
    have hnexc_eq : inv (gNexcWord g h u) = inv (gNexcWord g h w) := by
      rw [gNexcWord_eq_subwordAt, gNexcWord_eq_subwordAt]
      unfold subwordAt
      rw [hu_len, posRange_succ, List.filter_append, List.map_append, hexcp_eq]
      have hnot_top : w.length + 1 ∉ S := fun hm ↦ by
        have := mem_gExcpSet_le_sub_gamma hg hw hm; omega
      simp only [List.filter_singleton, hnot_top, not_false_eq_true, decide_true, Bool.cond_true,
        List.map_singleton]
      rw [filter_split_lt (pairwise_lt_posRange w.length) _ (m' + 1), List.map_append,
        List.map_append, List.append_assoc]
      set L_lt := (posRange w.length).filter
        (fun q ↦ decide (q ∉ S) && decide (q < m' + 1))
      set L_ge := (posRange w.length).filter
        (fun q ↦ decide (q ∉ S) && decide (m' + 1 ≤ q))
      have hL_lt_eq : L_lt.map (fun q ↦ u.getD (q - 1) 0) = L_lt.map (fun q ↦ w.getD (q - 1) 0) :=
        List.map_congr_left fun q hq ↦ by
          simp only [L_lt, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, posRange,
            List.mem_map, List.mem_range] at hq
          obtain ⟨⟨a, ha, rfl⟩, _, hlt⟩ := hq
          rw [List.getD_eq_getElem u 0 (by omega), List.getD_eq_getElem w 0 (by omega)]
          exact getElem_denPhi_of_lt_space hg hw (by omega)
      have hL_ge_pos : L_ge = ((List.range w.length).map (· + 1)).filter (m' + 1 ≤ ·) := by
        refine List.filter_congr fun q _ ↦ ?_
        by_cases hge : m' + 1 ≤ q
        · have hnotS : q ∉ S := fun hm ↦ by have := mem_gExcpSet_le_sub_gamma hg hw hm; omega
          simp [hge, hnotS]
        · simp [hge]
      have hpair_ge : L_ge.Pairwise (· < ·) := (pairwise_lt_posRange w.length).filter _
      have hbnd_ge : ∀ q ∈ L_ge, 1 ≤ q ∧ q ≤ w.length := fun q hq ↦ by
        simp only [L_ge, List.mem_filter, posRange, List.mem_map, List.mem_range] at hq
        obtain ⟨⟨a, ha, rfl⟩, _⟩ := hq; omega
      have hu_zero : u = shiftInsertRight (n₀ + 1) w ([] ++ L_ge) := by
        rw [List.nil_append, hL_ge_pos]
        exact denPhi_zero k' g h w
      have hsuff := map_shiftInsertRight_suffix_append_last (n₀ + 1) w [] L_ge
        (by simpa using hpair_ge) (by simpa using hbnd_ge)
      simp only [← hu_zero, dite_true] at hsuff
      have hlast_u : u.getD (w.length + 1 - 1) 0 = u.getD w.length 0 := rfl
      rw [hL_lt_eq, hlast_u, hsuff]
      set A := L_lt.map (fun q ↦ w.getD (q - 1) 0)
      set B := L_ge.map (fun q ↦ w.getD (q - 1) 0)
      change inv (A ++ ((n₀ + 1) :: B)) = inv (A ++ B)
      rw [← List.singleton_append, ← List.append_assoc, inv_insert_middle]
      have hA_zero : A.countP (n₀ + 1 < ·) = 0 := List.countP_eq_zero.mpr fun x hx ↦ by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        simp only [L_lt, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, posRange,
          List.mem_map, List.mem_range] at hq
        obtain ⟨⟨a, ha, rfl⟩, _, hlt⟩ := hq
        have := hlt_top_of_lt_y (a + 1) (Nat.succ_pos a) (by omega)
        simp at this ⊢; omega
      have hw_drop_top : ∀ j, m' ≤ j → (hj : j < w.length) → w[j] = n₀ + 1 := by
        have hcnt : w.count (n₀ + 1) = b := by
          have := count_of_mem_multiPerms hw (n₀ + 1); simp at this
          exact this.trans (Fin.snoc_last (α := fun _ ↦ ℕ) b k')
        have hsplit : w = w.take m' ++ w.drop m' := (List.take_append_drop m' w).symm
        have htake_cnt : (w.take m').count (n₀ + 1) = 0 := List.count_eq_zero.mpr fun hmem ↦ by
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hmem
          rw [List.getElem_take] at hget
          have hj_m : j < m' := by rw [List.length_take] at hj; omega
          exact hno_n j (by omega) hget
        have hdrop_cnt : (w.drop m').count (n₀ + 1) = (w.drop m').length := by
          conv_lhs at hcnt => rw [hsplit]
          rw [List.count_append, htake_cnt, zero_add] at hcnt
          simp [hw_len, hcnt]
        intro j hmj hj
        have hmem_drop : w[j] ∈ w.drop m' := by
          have : w[j] = (w.drop m')[j - m']'(by simp; omega) := by simp [Nat.add_sub_of_le hmj]
          rw [this]; exact List.getElem_mem _
        exact (List.count_eq_length.mp hdrop_cnt _ hmem_drop).symm
      have hB_zero : B.countP (· < n₀ + 1) = 0 := List.countP_eq_zero.mpr fun x hx ↦ by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        simp only [L_ge, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, posRange,
          List.mem_map, List.mem_range] at hq
        obtain ⟨⟨a, ha, rfl⟩, _, hge⟩ := hq
        rw [Nat.add_sub_cancel, List.getD_eq_getElem w 0 ha, hw_drop_top a (by omega) ha]
        simp
      rw [hA_zero, hB_zero]; omega
    rw [gDen_def, gDen_def, hsum_eq, hexc_word, hnexc_eq, add_zero]
  · by_cases hyS : y ∈ S
    · obtain ⟨hy1, hy2_m'⟩ := mem_gExcpSet_le_sub_gamma hg hw hyS
      have hc_eq : c = γ + 1 + (S.filter (y < ·)).card :=
        hlbl_y.symm.trans (gDenLabel_of_mem_gExcpSet k' g h w hy2_m' hyS)
      have hle_true : c ≤ S.card + γ := by
        rw [← hlbl_y]; exact (gDenLabel_le_card_add_gamma_iff k' g h w hy_bnd.1 hy_bnd.2).mpr
          (Or.inr hyS)
      have hexcp_eq : gExcpSet g h u = S := by simp [u, S, γ, hexcp_u, hle_true]
      set iList := denPhiExcpFrom g h w y; set kIdx := denPhiStopIdx n₀ g h w y
      set ik := iList.getD kIdx y; set α := w.getD (ik - 1) 0
      set p := denPhiSplitPos g w α; set jList := denPhiNexcpFrom g h w p
      set posList := iList.take (kIdx + 1) ++ jList
      have hprops := denPhi_case2_posList_props n₀ hyS
      have hi_pos : 0 < iList.length := hprops.1
      have hk_lt : kIdx < iList.length := hprops.2.1
      have hik_excp : ik ∈ S := hprops.2.2.2.1
      have hik_lt_p : ik < p := hprops.2.2.2.2.1
      have hpair : posList.Pairwise (· < ·) := hprops.2.2.2.2.2.2.2.1
      have hbnd : ∀ q ∈ posList, 1 ≤ q ∧ q ≤ w.length := hprops.2.2.2.2.2.2.2.2
      have hik_eq : ik = iList[kIdx] := List.getD_eq_getElem iList y hk_lt
      obtain ⟨hik1, hik2, hik_gap, hik_l⟩ := mem_gExcpSet_iff.mp hik_excp
      have hik_le_w : ik ≤ w.length := hik2
      have hα_eq : α = w[ik - 1]'(by omega) := List.getD_eq_getElem w 0 (by omega)
      have hα_hi : α ≤ n₀ + 1 := hα_eq ▸ (mem_of_mem_multiPerms hw (List.getElem_mem (by omega))).2
      have hu_eq : u = shiftInsertRight (n₀ + 1) w posList :=
        denPhi_of_mem_gExcpSet k' g h w hc0 hyS
      set L_exc1 := (posRange w.length).filter (fun q ↦ decide (q ∈ S) && decide (q < y))
      set L_exc3 := iList.drop (kIdx + 1)
      have hiList_eq : (posRange w.length).filter (fun q ↦ decide (q ∈ S) && decide (y ≤ q)) =
          iList := by
        simp only [iList, denPhiExcpFrom_def, posRange]
        refine List.filter_congr fun q _ ↦ ?_
        dsimp only [S]
        rw [Bool.decide_and, Bool.and_comm]
      have hS_list : (posRange w.length).filter (fun q ↦ decide (q ∈ S)) =
          L_exc1 ++ iList.take (kIdx + 1) ++ L_exc3 := by
        rw [filter_split_lt (pairwise_lt_posRange w.length) _ y, hiList_eq]
        conv_lhs => rw [← List.take_append_drop (kIdx + 1) iList]
        rw [List.append_assoc]
      set E_1 := L_exc1.map (fun q ↦ w.getD (q - 1) 0)
      set E_mid := (iList.take kIdx).map (fun q ↦ w.getD (q - 1) 0)
      set E_3 := L_exc3.map (fun q ↦ w.getD (q - 1) 0)
      have hexc_w : gExcWord g h w = E_1 ++ E_mid ++ [α] ++ E_3 := by
        rw [gExcWord_eq_subwordAt, subwordAt, hS_list]
        simp only [List.map_append]
        rw [List.take_succ_eq_append_getElem hk_lt]
        dsimp only [E_1, E_mid, E_3, α]
        rw [hik_eq]
        simp only [List.map_append, List.map_singleton, List.append_assoc]
      have hexc_u : gExcWord g h u = E_1 ++ [n₀ + 1] ++ E_mid ++ E_3 := by
        rw [gExcWord_eq_subwordAt, subwordAt, hu_len, posRange_succ, List.filter_append, hexcp_eq]
        have hnot_top : ¬ (w.length + 1 ∈ S) := fun hm ↦ by
          have := mem_gExcpSet_le_sub_gamma hg hw hm; omega
        simp only [List.filter_singleton, hnot_top, decide_false, Bool.cond_false, List.append_nil]
        rw [hS_list, List.map_append, List.map_append]
        have h1_eq : L_exc1.map (fun q ↦ u.getD (q - 1) 0) = E_1 :=
          List.map_congr_left fun q hq ↦ by
            simp only [L_exc1, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, posRange,
              List.mem_map, List.mem_range] at hq
            obtain ⟨⟨a, ha, rfl⟩, _, hlt⟩ := hq
            rw [Nat.add_sub_cancel, List.getD_eq_getElem u 0 (by omega),
              List.getD_eq_getElem w 0 ha]
            exact getElem_denPhi_of_lt_space hg hw (by omega)
        have h3_eq : L_exc3.map (fun q ↦ u.getD (q - 1) 0) = E_3 :=
          List.map_congr_left fun q hq ↦ by
            have hq_iList : q ∈ iList := List.mem_of_mem_drop hq
            have hi_pair : iList.Pairwise (· < ·) := (pairwise_lt_map_range_succ w.length).filter _
            obtain ⟨idx, hidx_drop, rfl⟩ := List.getElem_of_mem hq
            rw [List.getElem_drop] at hq_iList ⊢
            have hidx_len : kIdx + 1 + idx < iList.length := by
              rw [List.length_drop] at hidx_drop; omega
            have hik_lt_q : ik < iList[kIdx + 1 + idx] := by
              rw [hik_eq]; exact (List.pairwise_iff_getElem.mp hi_pair) kIdx (kIdx + 1 + idx)
                hk_lt hidx_len (by omega)
            have hq_12 : 1 ≤ iList[kIdx + 1 + idx] ∧ iList[kIdx + 1 + idx] ≤ w.length := by
              have hmem := hq_iList
              simp only [iList, denPhiExcpFrom_def, List.mem_filter, List.mem_map, List.mem_range,
                decide_eq_true_eq] at hmem
              obtain ⟨⟨a, ha, hga⟩, _, _⟩ := hmem
              change a + 1 = iList[kIdx + 1 + idx] at hga
              omega
            have hq_1 := hq_12.1
            have hq_2 := hq_12.2
            have hqS : iList[kIdx + 1 + idx] ∈ S := by
              have hmem := hq_iList
              simp only [iList, denPhiExcpFrom_def, List.mem_filter, decide_eq_true_eq] at hmem
              exact hmem.2.2
            have hnot_pos : iList[kIdx + 1 + idx] ∉ posList := fun hmem ↦ by
              rcases List.mem_append.mp hmem with htake | hj
              · obtain ⟨r, hr, hget_r⟩ := List.getElem_of_mem htake
                rw [List.getElem_take] at hget_r
                have hr_le : r ≤ kIdx := by rw [List.length_take] at hr; omega
                have : iList[r]'(by omega) ≤ ik := by
                  rw [hik_eq]; rcases eq_or_lt_of_le hr_le with rfl | hlt
                  · exact le_rfl
                  · exact le_of_lt ((List.pairwise_iff_getElem.mp hi_pair) r kIdx
                      (by omega) hk_lt hlt)
                omega
              · simp only [jList, denPhiNexcpFrom_def, List.mem_filter, decide_eq_true_eq] at hj
                exact hj.2.2 hqS
            rw [List.getD_eq_getElem u 0 (by omega), List.getD_eq_getElem w 0 (by omega),
              List.getElem_of_eq hu_eq _]
            exact getElem_shiftInsertRight_of_notMem (n₀ + 1) w posList hq_1 hq_2 hnot_pos
        have hmid_eq : (iList.take (kIdx + 1)).map (fun q ↦ u.getD (q - 1) 0) =
            (n₀ + 1) :: E_mid := by
          have hk1_le_i : kIdx + 1 ≤ iList.length := by omega
          have hlen_take : (iList.take (kIdx + 1)).length = kIdx + 1 :=
            List.length_take_of_le hk1_le_i
          have hk_le_i : kIdx ≤ iList.length := by omega
          have hlen_mid : E_mid.length = kIdx := by
            simp [E_mid]; omega
          refine List.ext_getElem (by simp [hlen_mid]; omega) fun z hz1 _ ↦ ?_
          rcases z with _ | z'
          · simp only [List.getElem_map, List.getElem_take, List.getElem_cons_zero]
            have hi0 : iList[0] = y := (List.getD_eq_getElem iList 0 hi_pos).symm.trans hprops.2.2.1
            rw [hi0, List.getD_eq_getElem u 0 (by omega)]
            exact getElem_denPhi_space_of_pos hg hw (Nat.pos_of_ne_zero hc0) hc
          · have hz'_lt : z' < kIdx := by simp at hz1; omega
            simp only [List.getElem_map, List.getElem_take, List.getElem_cons_succ, E_mid]
            have hiz1_mem : iList[z' + 1]'(by omega) ∈ posList := by
              refine List.mem_append_left _ ?_
              have : iList[z' + 1]'(by omega) = (iList.take (kIdx + 1))[z' + 1]'(by omega) :=
                (List.getElem_take).symm
              rw [this]; exact List.getElem_mem _
            have hb1 := hbnd _ hiz1_mem
            have hiz_mem : iList[z']'(by omega) ∈ posList := by
              refine List.mem_append_left _ ?_
              have : iList[z']'(by omega) = (iList.take (kIdx + 1))[z']'(by omega) :=
                (List.getElem_take).symm
              rw [this]; exact List.getElem_mem _
            have hb0 := hbnd _ hiz_mem
            rw [List.getD_eq_getElem u 0 (by omega), List.getD_eq_getElem w 0 (by omega),
              List.getElem_of_eq hu_eq _]
            have hlen_pos : posList.length = (kIdx + 1) + jList.length := by
              simp only [posList, List.length_append, hlen_take]
            have hz1_pos : z' + 1 < posList.length := by omega
            have hsucc := getElem_shiftInsertRight_succ (n₀ + 1) w hpair hbnd (z := z') hz1_pos
            have hp0 : posList[z']'(by omega) = iList[z']'(by omega) := by
              rw [List.getElem_append_left (by omega), List.getElem_take]
            have hp1 : posList[z' + 1]'hz1_pos = iList[z' + 1]'(by omega) := by
              rw [List.getElem_append_left (by omega), List.getElem_take]
            have h1_eq : iList[z' + 1]'(by omega) - 1 = posList[z' + 1]'hz1_pos - 1 :=
              congrArg (· - 1) hp1.symm
            have h0_eq : posList[z']'(by omega) - 1 = iList[z']'(by omega) - 1 :=
              congrArg (· - 1) hp0
            exact ((getElem_congr_idx _ h1_eq _).trans hsucc).trans
              (getElem_congr_idx w h0_eq _)
        rw [h1_eq, hmid_eq, h3_eq]; simp [List.append_assoc]
      set t := (E_1 ++ E_mid).countP (α ≤ ·)
      have hE1_cnt : E_1.countP (n₀ + 1 ≤ ·) = 0 := List.countP_eq_zero.mpr fun x hx ↦ by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        simp only [L_exc1, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, posRange,
          List.mem_map, List.mem_range] at hq
        obtain ⟨⟨a, ha, rfl⟩, _, hlt⟩ := hq
        have := hlt_top_of_lt_y (a + 1) (Nat.succ_pos a) (by omega); simp at this ⊢; omega
      have hE3_cnt : E_3.countP (· ≤ α) = 0 := List.countP_eq_zero.mpr fun x hx ↦ by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        have hq_i : q ∈ iList := List.mem_of_mem_drop hq
        obtain ⟨idx, hidx_drop, rfl⟩ := List.getElem_of_mem hq
        rw [List.getElem_drop] at hq_i ⊢
        have hi_pair : iList.Pairwise (· < ·) := (pairwise_lt_map_range_succ w.length).filter _
        have hidx_len : kIdx + 1 + idx < iList.length := by
          rw [List.length_drop] at hidx_drop; omega
        have hik_lt_q : ik < iList[kIdx + 1 + idx] := by
          rw [hik_eq]; exact (List.pairwise_iff_getElem.mp hi_pair) kIdx (kIdx + 1 + idx)
            hk_lt hidx_len (by omega)
        simp only [iList, denPhiExcpFrom_def, List.mem_filter, decide_eq_true_eq] at hq_i
        have hqS : iList[kIdx + 1 + idx] ∈ S := hq_i.2.2
        have hp_le_q : p ≤ iList[kIdx + 1 + idx] := by
          by_contra hlt_p
          exact notMem_gExcpSet_of_gt_ik_lt_p hg hw hyS hik_lt_q (Nat.lt_of_not_ge hlt_p) hqS
        obtain ⟨hq1, hq2, hq_gap, _⟩ := mem_gExcpSet_iff.mp hqS
        have hge_split := (denPhiSplitPos_le_iff hq1 hq2).mp hp_le_q
        rw [List.getD_eq_getElem w 0 (by omega)]
        simp; omega
      have hiList_len : iList.length = 1 + (S.filter (y < ·)).card := by
        have hnod : iList.Nodup := ((pairwise_lt_map_range_succ w.length).filter _).imp ne_of_lt
        have hto : iList.toFinset = insert y (S.filter (y < ·)) := by
          ext r; simp only [iList, denPhiExcpFrom_def, List.mem_toFinset, List.mem_filter,
            List.mem_map, List.mem_range, decide_eq_true_eq, Finset.mem_insert, Finset.mem_filter]
          refine ⟨fun ⟨_, hyr, hrS⟩ ↦ ?_, fun h ↦ ?_⟩
          · rcases eq_or_lt_of_le hyr with rfl | hlt
            · exact Or.inl rfl
            · exact Or.inr ⟨hrS, hlt⟩
          · rcases h with rfl | ⟨hrS, hlt⟩
            · obtain ⟨h1, h2, _⟩ := mem_gExcpSet_iff.mp hyS
              exact ⟨⟨y - 1, by omega, by omega⟩, le_rfl, hyS⟩
            · obtain ⟨h1, h2, _⟩ := mem_gExcpSet_iff.mp hrS
              exact ⟨⟨r - 1, by omega, by omega⟩, hlt.le, hrS⟩
        have hcard := List.toFinset_card_of_nodup hnod
        rw [hto, Finset.card_insert_of_notMem (by simp)] at hcard; omega
      have hmid3_cnt : (E_mid ++ E_3).countP (· ≤ n₀ + 1) = (S.filter (y < ·)).card := by
        have hall : (E_mid ++ E_3).countP (· ≤ n₀ + 1) = (E_mid ++ E_3).length :=
          List.countP_eq_length.mpr fun x hx ↦ by
            have hmem_w : x ∈ w := by
              rcases List.mem_append.mp hx with hm | h3
              · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hm
                have hqi := List.mem_of_mem_take hq
                simp only [iList, denPhiExcpFrom_def, List.mem_filter] at hqi
                obtain ⟨hq1, hq2, _⟩ := mem_gExcpSet_iff.mp (of_decide_eq_true hqi.2).2
                have hq2' : q ≤ w.length := hq2
                rw [List.getD_eq_getElem w 0 (by omega)]; exact List.getElem_mem _
              · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h3
                have hqi := List.mem_of_mem_drop hq
                simp only [iList, denPhiExcpFrom_def, List.mem_filter] at hqi
                obtain ⟨hq1, hq2, _⟩ := mem_gExcpSet_iff.mp (of_decide_eq_true hqi.2).2
                have hq2' : q ≤ w.length := hq2
                rw [List.getD_eq_getElem w 0 (by omega)]; exact List.getElem_mem _
            simp [(mem_of_mem_multiPerms hw hmem_w).2]
        rw [hall]
        have hk_le_i : kIdx ≤ iList.length := by omega
        have hlen_mid : E_mid.length = kIdx := by
          simp [E_mid]; omega
        have hlen_3 : E_3.length = iList.length - (kIdx + 1) := by
          simp [E_3, L_exc3]
        simp only [List.length_append, hlen_mid, hlen_3]; omega
      have himv_rel : imv (gExcWord g h u) + t =
          imv (gExcWord g h w) + (S.filter (y < ·)).card := by
        have hu_imv : imv (gExcWord g h u) =
            imv (E_1 ++ (E_mid ++ E_3)) + E_1.countP (n₀ + 1 ≤ ·) +
              (E_mid ++ E_3).countP (· ≤ n₀ + 1) := by
          rw [hexc_u, List.append_assoc (E_1 ++ [n₀ + 1]) E_mid E_3]
          exact imv_insert_middle E_1 (E_mid ++ E_3) (n₀ + 1)
        have hw_imv : imv (gExcWord g h w) =
            imv ((E_1 ++ E_mid) ++ E_3) + t + E_3.countP (· ≤ α) := by
          rw [hexc_w]; exact imv_insert_middle (E_1 ++ E_mid) E_3 α
        rw [hu_imv, hw_imv, hE1_cnt, hmid3_cnt, hE3_cnt, List.append_assoc]; omega
      have hsum_rel : (∑ i ∈ gExcpSet g h u, (i + denGapCount g u i)) + gapOfVal g w α =
          (∑ i ∈ S, (i + denGapCount g w i)) + γ := by
        rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_gExcpSet_denGapCount,
          sum_gExcpSet_denGapCount, hexcp_eq]
        have hmap_eq : ∀ L : List ℕ, (∀ x ∈ L, x ≤ n₀ + 1) →
            L.map (gapOfVal g u) = L.map (gapOfVal g w) := fun L hL ↦
          List.map_congr_left fun x hx ↦ gapOfVal_denPhi_eq hg hw hc (hL x hx)
        have hbnd_sub : ∀ x ∈ E_1 ++ E_mid ++ E_3, x ≤ n₀ + 1 := fun x hx ↦ by
          have : x ∈ gExcWord g h w := by
            rw [hexc_w]; rcases List.mem_append.mp hx with h12 | h3
            · exact List.mem_append_left _ (List.mem_append_left _ h12)
            · exact List.mem_append_right _ h3
          rw [gExcWord_eq_subwordAt, subwordAt, List.mem_map] at this
          obtain ⟨q, hq, rfl⟩ := this
          simp only [List.mem_filter, decide_eq_true_eq] at hq
          obtain ⟨hq1, hq2, _⟩ := mem_gExcpSet_iff.mp hq.2
          rw [List.getD_eq_getElem w 0 (by omega)]
          exact (mem_of_mem_multiPerms hw (List.getElem_mem (by omega))).2
        rw [hexc_u, hexc_w]
        simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
        rw [gapOfVal_denPhi_eq hg hw hc (le_refl (n₀ + 1)), gapOfVal_top_eq_gammaSum hw]
        rw [hmap_eq E_1 (fun x hx ↦
              hbnd_sub x (List.mem_append_left _ (List.mem_append_left _ hx))),
          hmap_eq E_mid (fun x hx ↦
            hbnd_sub x (List.mem_append_left _ (List.mem_append_right _ hx))),
          hmap_eq E_3 (fun x hx ↦ hbnd_sub x (List.mem_append_right _ hx))]
        omega
      set L_nexc1 := (posRange w.length).filter (fun q ↦ decide (q ∉ S) && decide (q < p))
      set N_left := L_nexc1.map (fun q ↦ w.getD (q - 1) 0)
      set N_right := jList.map (fun q ↦ w.getD (q - 1) 0)
      have hjList_eq : (posRange w.length).filter (fun q ↦ decide (q ∉ S) && decide (p ≤ q)) =
          jList := by
        simp only [jList, denPhiNexcpFrom_def, posRange]
        refine List.filter_congr fun q _ ↦ ?_
        dsimp only [S]
        rw [Bool.decide_and, Bool.and_comm]
      have hnexc_w : gNexcWord g h w = N_left ++ N_right := by
        rw [gNexcWord_eq_subwordAt, subwordAt,
          filter_split_lt (pairwise_lt_posRange w.length) _ p, hjList_eq, List.map_append]
      have hnexc_u : gNexcWord g h u = N_left ++ [α] ++ N_right := by
        rw [gNexcWord_eq_subwordAt, subwordAt, hu_len, posRange_succ, List.filter_append,
          List.map_append, hexcp_eq]
        have hnot_top : w.length + 1 ∉ S := fun hm ↦ by
          have := mem_gExcpSet_le_sub_gamma hg hw hm; omega
        simp only [List.filter_singleton, hnot_top, not_false_eq_true, decide_true, Bool.cond_true,
          List.map_singleton]
        rw [filter_split_lt (pairwise_lt_posRange w.length) _ p, hjList_eq, List.map_append,
          List.append_assoc]
        have hN1_eq : L_nexc1.map (fun q ↦ u.getD (q - 1) 0) = N_left :=
          List.map_congr_left fun q hq ↦ by
            simp only [L_nexc1, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, posRange,
              List.mem_map, List.mem_range] at hq
            obtain ⟨⟨a, ha, rfl⟩, hnotS, hlt_p⟩ := hq
            have hnot_pos : a + 1 ∉ posList := fun hm ↦ by
              rcases List.mem_append.mp hm with htake | hj
              · have hqi := List.mem_of_mem_take htake
                simp only [iList, denPhiExcpFrom_def, List.mem_filter, decide_eq_true_eq] at hqi
                exact hnotS hqi.2.2
              · simp only [jList, denPhiNexcpFrom_def, List.mem_filter, decide_eq_true_eq] at hj
                omega
            rw [Nat.add_sub_cancel, List.getD_eq_getElem u 0 (by omega),
              List.getD_eq_getElem w 0 ha, List.getElem_of_eq hu_eq _]
            exact getElem_shiftInsertRight_of_notMem (n₀ + 1) w posList (Nat.succ_pos a)
              (by omega) hnot_pos
        have hsuff := map_shiftInsertRight_suffix_append_last (n₀ + 1) w
          (iList.take (kIdx + 1)) jList hpair hbnd
        have htake_ne : iList.take (kIdx + 1) ≠ [] :=
          List.ne_nil_of_length_pos (by simp; omega)
        have hlast_take : (iList.take (kIdx + 1))[(iList.take (kIdx + 1)).length - 1]'(by
            have : 0 < (iList.take (kIdx + 1)).length := by simp; omega
            omega) = ik := by
          have hk1_le : kIdx + 1 ≤ iList.length := by omega
          have hlen_t : (iList.take (kIdx + 1)).length = kIdx + 1 := List.length_take_of_le hk1_le
          have h1 : (iList.take (kIdx + 1))[(iList.take (kIdx + 1)).length - 1]'(by
              simp [hlen_t]) = (iList.take (kIdx + 1))[kIdx]'(by simp [hlen_t]) :=
            getElem_congr_idx _ (by omega) _
          rw [h1, List.getElem_take]; exact hik_eq.symm
        rw [show iList.take (kIdx + 1) ++ jList = posList from rfl, ← hu_eq] at hsuff
        simp only [htake_ne, dite_false, hlast_take] at hsuff
        have hlast_u : u.getD (w.length + 1 - 1) 0 = u.getD w.length 0 := rfl
        rw [hN1_eq, hlast_u, hsuff]
        simp only [α, N_right, List.singleton_append, List.append_assoc]
      have hN_left_lt : ∀ x ∈ N_left, x < α := fun x hx ↦ by
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
        simp only [L_nexc1, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, posRange,
          List.mem_map, List.mem_range] at hq
        obtain ⟨⟨a, ha, rfl⟩, hnotS, hlt_p⟩ := hq
        have hlt_s := (lt_denPhiSplitPos_iff (Nat.succ_pos a) (by omega)).mp hlt_p
        change w.lexNormalForm[a]'(by simp [ha]) < α - g + 1 at hlt_s
        rw [Nat.add_sub_cancel, List.getD_eq_getElem w 0 ha, hα_eq]
        rw [hα_eq] at hlt_s
        by_contra hge_α
        refine hnotS (mem_gExcpSet_iff.mpr ⟨Nat.succ_pos a, by omega, ?_, ?_⟩)
        · change w.lexNormalForm[a]'(by simp [ha]) + g ≤ w[a]; omega
        · change h ≤ w[a]; omega
      have hN1_cnt : N_left.countP (α < ·) = 0 :=
        List.countP_eq_zero.mpr fun x hx ↦ by have := hN_left_lt x hx; simp; omega
      have hp_le_w1 : p ≤ w.length + 1 := by
        rw [show p = denPhiSplitPos g w α from rfl, denPhiSplitPos_def]
        have h1 := w.lexNormalForm.countP_le_length (p := (· < α - g + 1))
        have h2 : w.lexNormalForm.length = w.length := by simp
        omega
      have htot_lt_α : w.countP (· < α) = (p - 1) + gapOfVal g w α := by
        have h1 : w.countP (· < α - g + 1) = p - 1 := by
          rw [(w.perm_lexNormalForm.symm).countP_eq, show p = denPhiSplitPos g w α from rfl,
            denPhiSplitPos_def]; omega
        rw [← h1]; unfold gapOfVal
        have hg_le_α : g ≤ α := by omega
        set α₀ := α
        clear_value α₀
        generalize w = L
        induction L with
        | nil => simp
        | cons z zs ih =>
            rw [List.countP_cons, List.countP_cons, List.countP_cons, ih]
            simp only [decide_eq_true_eq]
            split_ifs <;> omega
      have hN2_cnt : N_right.countP (· < α) = t + 1 + gapOfVal g w α := by
        have hw_split : w.countP (· < α) =
            (((posRange w.length).filter (· < p)).map (fun q ↦ w.getD (q - 1) 0)).countP (· < α) +
            (((posRange w.length).filter (p ≤ ·)).map (fun q ↦ w.getD (q - 1) 0)).countP
              (· < α) := by
          have htr : posRange w.length = (posRange w.length).filter (fun _ ↦ true) := by simp
          conv_lhs => rw [← map_posRange_getD w, htr,
            filter_split_lt (pairwise_lt_posRange w.length) (fun _ ↦ true) p]
          simp [List.map_append, List.countP_append]
        set R_lt := (posRange w.length).filter (· < p)
        set R_ge := (posRange w.length).filter (p ≤ ·)
        have hR_lt_len : R_lt.length = p - 1 := by
          have hp_pos : 1 ≤ p := by
            rw [show p = denPhiSplitPos g w α from rfl, denPhiSplitPos_def]; omega
          have : R_lt = (List.range (p - 1)).map (· + 1) := by
            have hdecomp : w.length = (p - 1) + (w.length - (p - 1)) := by omega
            simp only [R_lt, posRange]
            conv_lhs => rw [hdecomp, List.range_add, List.map_append, List.filter_append]
            have hleft : ((List.range (p - 1)).map (· + 1)).filter (· < p) =
                (List.range (p - 1)).map (· + 1) :=
              List.filter_eq_self.mpr fun x hx ↦ by
                simp only [List.mem_map, List.mem_range] at hx
                obtain ⟨a, ha, rfl⟩ := hx; simp; omega
            have hright : ((List.range (w.length - (p - 1))).map (p - 1 + · + 1)).filter (· < p) =
                [] :=
              List.filter_eq_nil_iff.mpr fun x hx ↦ by
                simp only [List.mem_map, List.mem_range] at hx
                obtain ⟨a, _, rfl⟩ := hx; simp; omega
            have hmap_shift : (List.map (p - 1 + ·) (List.range (w.length - (p - 1)))).map (· + 1) =
                (List.range (w.length - (p - 1))).map (p - 1 + · + 1) := by simp [List.map_map]
            rw [hmap_shift, hleft, hright, List.append_nil]
          rw [this, List.length_map, List.length_range]
        have hR_ge_split := countP_map_filter_split (L := R_ge) (fun q ↦ w.getD (q - 1) 0)
          (fun q ↦ decide (q ∈ S)) (· < α)
        have hR_ge_S_zero : (((R_ge.filter fun q ↦ decide (q ∈ S)).map
            fun q ↦ w.getD (q - 1) 0)).countP (· < α) = 0 :=
          List.countP_eq_zero.mpr fun x hx ↦ by
            obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
            simp only [R_ge, List.mem_filter, decide_eq_true_eq] at hq
            obtain ⟨hq1, hq2, hq_gap, _⟩ := mem_gExcpSet_iff.mp hq.2
            have hge_s := (denPhiSplitPos_le_iff hq1 hq2).mp hq.1.2
            rw [List.getD_eq_getElem w 0 (by omega)]; simp; omega
        have hR_ge_notS : R_ge.filter (fun q ↦ !decide (q ∈ S)) = jList := by
          simp only [R_ge, List.filter_filter, jList, denPhiNexcpFrom_def, posRange]
          refine List.filter_congr fun q _ ↦ ?_
          by_cases h1 : p ≤ q <;> by_cases h2 : q ∈ S <;> simp [-mem_gExcpSet_iff, S, h1, h2]
        have hR_ge_val : (R_ge.map (fun q ↦ w.getD (q - 1) 0)).countP (· < α) =
            N_right.countP (· < α) := by
          rw [hR_ge_split, hR_ge_S_zero, zero_add, hR_ge_notS]
        have hcompl : ∀ M : List ℕ, M.countP (· < α) + M.countP (α ≤ ·) = M.length := fun M ↦ by
          induction M with
          | nil => simp
          | cons a as ih =>
              simp only [List.countP_cons, List.length_cons, ← ih]
              by_cases ha : a < α
              · simp [ha, show ¬ (α ≤ a) by omega]; omega
              · simp [ha, show α ≤ a by omega]; omega
        have hR_lt_ge_split := countP_map_filter_split (L := R_lt) (fun q ↦ w.getD (q - 1) 0)
          (fun q ↦ decide (q ∈ S)) (α ≤ ·)
        have hR_lt_notS_zero : (((R_lt.filter fun q ↦ !decide (q ∈ S)).map
            fun q ↦ w.getD (q - 1) 0)).countP (α ≤ ·) = 0 := by
          have : R_lt.filter (fun q ↦ !decide (q ∈ S)) = L_nexc1 := by
            simp only [R_lt, L_nexc1, List.filter_filter]
            exact List.filter_congr fun q _ ↦ by
              by_cases h1 : q < p <;> by_cases h2 : q ∈ S <;> simp [h1, h2]
          rw [this]; exact List.countP_eq_zero.mpr fun x hx ↦ by
            have := hN_left_lt x hx; simp; omega
        have hi_pair : iList.Pairwise (· < ·) := (pairwise_lt_map_range_succ w.length).filter _
        have hR_lt_S_eq : R_lt.filter (fun q ↦ decide (q ∈ S)) =
            L_exc1 ++ iList.take (kIdx + 1) := by
          rw [filter_split_lt ((pairwise_lt_posRange w.length).filter _) _ y]
          have h1 : R_lt.filter (fun q ↦ decide (q ∈ S) && decide (q < y)) = L_exc1 := by
            simp only [R_lt, L_exc1, List.filter_filter]
            refine List.filter_congr fun q _ ↦ ?_
            by_cases hqy : q < y
            · have hqp : q < p := by
                have hy_le_ik : y ≤ ik := by
                  have hi0 : iList[0] = y :=
                    (List.getD_eq_getElem iList 0 hi_pos).symm.trans hprops.2.2.1
                  rw [← hi0, hik_eq]
                  rcases eq_or_lt_of_le (Nat.zero_le kIdx) with h0 | hpos
                  · exact le_of_eq (getElem_congr_idx iList h0 hi_pos)
                  · exact le_of_lt ((List.pairwise_iff_getElem.mp hi_pair) 0 kIdx hi_pos hk_lt hpos)
                omega
              simp [hqy, hqp]
            · simp [hqy]
          have h2 : R_lt.filter (fun q ↦ decide (q ∈ S) && decide (y ≤ q)) =
              iList.take (kIdx + 1) := by
            have hsub_i : R_lt.filter (fun q ↦ decide (q ∈ S) && decide (y ≤ q)) =
                iList.filter (· < p) := by
              simp only [R_lt, iList, denPhiExcpFrom_def, posRange, List.filter_filter]
              refine List.filter_congr fun q _ ↦ ?_
              by_cases h1 : q < p <;> by_cases h2 : q ∈ S <;> by_cases h3 : y ≤ q <;>
                simp [-mem_gExcpSet_iff, S, h1, h2, h3]
            rw [hsub_i]
            conv_lhs => rw [← List.take_append_drop (kIdx + 1) iList, List.filter_append]
            have htake_all : (iList.take (kIdx + 1)).filter (· < p) = iList.take (kIdx + 1) :=
              List.filter_eq_self.mpr fun q hq ↦ by
                obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hq
                rw [List.getElem_take]
                have hr_le : r ≤ kIdx := by rw [List.length_take] at hr; omega
                have hle_ik : iList[r]'(by omega) ≤ ik := by
                  rw [hik_eq]; rcases eq_or_lt_of_le hr_le with rfl | hlt
                  · exact le_rfl
                  · exact le_of_lt ((List.pairwise_iff_getElem.mp hi_pair) r kIdx
                      (by omega) hk_lt hlt)
                simp; omega
            have hdrop_nil : (iList.drop (kIdx + 1)).filter (· < p) = [] :=
              List.filter_eq_nil_iff.mpr fun q hq ↦ by
                obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hq
                rw [List.getElem_drop]
                have hlen_r : kIdx + 1 + r < iList.length := by rw [List.length_drop] at hr; omega
                have hik_lt_q : ik < iList[kIdx + 1 + r] := by
                  rw [hik_eq]; exact (List.pairwise_iff_getElem.mp hi_pair) kIdx (kIdx + 1 + r)
                    hk_lt hlen_r (by omega)
                have hqi := List.getElem_mem hlen_r
                simp only [iList, denPhiExcpFrom_def, List.mem_filter, decide_eq_true_eq] at hqi
                simp only [decide_eq_true_eq]; intro hlt_p
                exact notMem_gExcpSet_of_gt_ik_lt_p hg hw hyS hik_lt_q hlt_p hqi.2.2
            rw [htake_all, hdrop_nil, List.append_nil]
          rw [h1, h2]
        have hR_lt_ge_val : (R_lt.map (fun q ↦ w.getD (q - 1) 0)).countP (α ≤ ·) = t + 1 := by
          rw [hR_lt_ge_split, hR_lt_notS_zero, add_zero, hR_lt_S_eq,
            List.take_succ_eq_append_getElem hk_lt, ← hik_eq]
          dsimp only [E_1, E_mid, t, α]
          simp only [List.map_append, List.map_singleton, List.countP_append,
            List.countP_singleton, le_refl, decide_true, ite_true]
          omega
        have hR_lt_sum := hcompl (R_lt.map fun q ↦ w.getD (q - 1) 0)
        rw [List.length_map, hR_lt_len, hR_lt_ge_val] at hR_lt_sum
        rw [hR_ge_val, htot_lt_α] at hw_split
        omega
      have hinv_rel : inv (gNexcWord g h u) =
          inv (gNexcWord g h w) + t + 1 + gapOfVal g w α := by
        rw [hnexc_u, inv_insert_middle, ← hnexc_w, hN1_cnt, hN2_cnt]; omega
      dsimp only [S] at hsum_rel
      rw [gDen_def, gDen_def, hc_eq]; omega
    · have hy_ne_last : y ≠ m' + 1 := fun heq ↦ by
        rw [heq, gDenLabel_last] at hlbl_y; exact hc0 hlbl_y.symm
      have hy_le_m' : y ≤ m' := by omega
      have hy_le_w : y ≤ w.length := by omega
      set jList := denPhiNexcpFrom g h w (y + 1)
      set posList := y :: jList
      have hprops : posList.Pairwise (· < ·) ∧ ∀ q ∈ posList, 1 ≤ q ∧ q ≤ w.length :=
        denPhi_case3_posList_props g h w hy_bnd.1 hy_le_w
      have hu_eq : u = shiftInsertRight (n₀ + 1) w posList :=
        denPhi_of_notMem_gExcpSet k' g h w hc0 hyS
      set L_nexc_lt := (posRange w.length).filter (fun q ↦ decide (q ∉ S) && decide (q < y))
      set A_nexc := L_nexc_lt.map (fun q ↦ w.getD (q - 1) 0)
      set B_nexc := posList.map (fun q ↦ w.getD (q - 1) 0)
      have hposList_eq : (posRange w.length).filter (fun q ↦ decide (q ∉ S) && decide (y ≤ q)) =
          posList := by
        rw [filter_split_lt (pairwise_lt_posRange w.length) _ (y + 1)]
        have h1 : (posRange w.length).filter
            (fun q ↦ (decide (q ∉ S) && decide (y ≤ q)) && decide (q < y + 1)) = [y] := by
          have : (posRange w.length).filter
              (fun q ↦ (decide (q ∉ S) && decide (y ≤ q)) && decide (q < y + 1)) =
              (posRange w.length).filter (· == y) := by
            refine List.filter_congr fun q _ ↦ ?_
            by_cases hqy : q = y
            · subst hqy; simp only [hyS, not_false_eq_true, decide_true, le_refl,
                Nat.lt_succ_self, Bool.and_self, beq_self_eq_true]
            · by_cases hle : y ≤ q
              · have hlt : ¬ (q < y + 1) := by omega
                simp [hqy, hle, hlt]
              · simp [hqy, hle]
          rw [this]; exact filter_beq_posRange hy_bnd.1 hy_le_w
        have h2 : (posRange w.length).filter
            (fun q ↦ (decide (q ∉ S) && decide (y ≤ q)) && decide (y + 1 ≤ q)) = jList := by
          simp only [jList, denPhiNexcpFrom_def, posRange]
          refine List.filter_congr fun q _ ↦ ?_
          by_cases hge : y + 1 ≤ q <;> by_cases hqs : q ∈ S
          · simp [-mem_gExcpSet_iff, S, hge, hqs]
          · simp [-mem_gExcpSet_iff, S, hge, hqs, show y ≤ q by omega]
          · simp [hge]
          · simp [hge]
        rw [h1, h2]; rfl
      have hnexc_w : gNexcWord g h w = A_nexc ++ B_nexc := by
        rw [gNexcWord_eq_subwordAt, subwordAt,
          filter_split_lt (pairwise_lt_posRange w.length) _ y, hposList_eq, List.map_append]
      have hA_nexc_eq : L_nexc_lt.map (fun q ↦ u.getD (q - 1) 0) = A_nexc :=
        List.map_congr_left fun q hq ↦ by
          simp only [L_nexc_lt, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, posRange,
            List.mem_map, List.mem_range] at hq
          obtain ⟨⟨a, ha, rfl⟩, _, hlt⟩ := hq
          rw [Nat.add_sub_cancel, List.getD_eq_getElem u 0 (by omega), List.getD_eq_getElem w 0 ha]
          exact getElem_denPhi_of_lt_space hg hw hlt
      by_cases hgt_y : m' - γ < y
      · have hc_eq : c = m' + 1 - y :=
          hlbl_y.symm.trans (gDenLabel_of_gt_sub_gamma k' g h w hgt_y)
        have hle_true : c ≤ S.card + γ := by
          rw [← hlbl_y]; exact (gDenLabel_le_card_add_gamma_iff k' g h w hy_bnd.1 hy_bnd.2).mpr
            (Or.inl hgt_y)
        have hexcp_eq : gExcpSet g h u = S := by simp [u, S, γ, hexcp_u, hle_true]
        have hexc_word : gExcWord g h u = gExcWord g h w := by
          rw [gExcWord_eq_subwordAt, gExcWord_eq_subwordAt]
          unfold subwordAt
          rw [hu_len, posRange_succ, List.filter_append, hexcp_eq]
          have hnot_top : ¬ (w.length + 1 ∈ S) := fun hm ↦ by
            have := mem_gExcpSet_le_sub_gamma hg hw hm; omega
          simp only [List.filter_singleton, hnot_top, decide_false, Bool.cond_false,
            List.append_nil]
          refine List.map_congr_left fun q hq ↦ ?_
          simp only [List.mem_filter, decide_eq_true_eq] at hq
          have hqm := mem_gExcpSet_le_sub_gamma hg hw hq.2
          rw [List.getD_eq_getElem u 0 (by omega), List.getD_eq_getElem w 0 (by omega)]
          exact getElem_denPhi_of_lt_space hg hw (by omega)
        have hsum_eq : (∑ i ∈ gExcpSet g h u, (i + denGapCount g u i)) =
            ∑ i ∈ S, (i + denGapCount g w i) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_gExcpSet_denGapCount,
            sum_gExcpSet_denGapCount, hexcp_eq, hexc_word]
          refine congrArg (_ + ·) (congrArg List.sum (List.map_congr_left fun x hx ↦ ?_))
          rw [gExcWord_eq_subwordAt, subwordAt, List.mem_map] at hx
          obtain ⟨q, hq, rfl⟩ := hx
          simp only [List.mem_filter, decide_eq_true_eq] at hq
          obtain ⟨hq1, hq2, _⟩ := mem_gExcpSet_iff.mp hq.2
          rw [List.getD_eq_getElem w 0 (by omega)]
          exact gapOfVal_denPhi_eq hg hw hc
            (mem_of_mem_multiPerms hw (List.getElem_mem (by omega))).2
        have hnexc_u : gNexcWord g h u = A_nexc ++ [n₀ + 1] ++ B_nexc := by
          rw [gNexcWord_eq_subwordAt, subwordAt, hu_len, posRange_succ, List.filter_append,
            List.map_append, hexcp_eq]
          have hnot_top : w.length + 1 ∉ S := fun hm ↦ by
            have := mem_gExcpSet_le_sub_gamma hg hw hm; omega
          simp only [List.filter_singleton, hnot_top, not_false_eq_true, decide_true,
            Bool.cond_true, List.map_singleton]
          rw [filter_split_lt (pairwise_lt_posRange w.length) _ y, hposList_eq, List.map_append,
            List.append_assoc, hA_nexc_eq]
          have hsuff := map_shiftInsertRight_suffix_append_last (n₀ + 1) w [] posList
            hprops.1 hprops.2
          rw [List.nil_append, ← hu_eq] at hsuff
          simp only [dite_true] at hsuff
          have hlast_u : u.getD (w.length + 1 - 1) 0 = u.getD w.length 0 := rfl
          rw [hlast_u, hsuff]; simp [B_nexc, List.append_assoc]
        have hA_cnt : A_nexc.countP (n₀ + 1 < ·) = 0 := List.countP_eq_zero.mpr fun x hx ↦ by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          simp only [L_nexc_lt, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, posRange,
            List.mem_map, List.mem_range] at hq
          obtain ⟨⟨a, ha, rfl⟩, _, hlt⟩ := hq
          have := hlt_top_of_lt_y (a + 1) (Nat.succ_pos a) hlt; simp at this ⊢; omega
        have hposList_all_ge : posList = (posRange w.length).filter (y ≤ ·) := by
          rw [← hposList_eq]; refine List.filter_congr fun q _ ↦ ?_
          by_cases hge : y ≤ q
          · have hnotS : q ∉ S := fun hm ↦ by
              have := mem_gExcpSet_le_sub_gamma hg hw hm; omega
            simp [hge, hnotS]
          · simp [hge]
        have hB_len : B_nexc.length = w.length + 1 - y := by
          simp only [B_nexc, List.length_map, hposList_all_ge]
          have hdecomp : w.length = (y - 1) + (w.length + 1 - y) := by omega
          simp only [posRange]
          conv_lhs => rw [hdecomp, List.range_add, List.map_append, List.filter_append]
          have hl : ((List.range (y - 1)).map (· + 1)).filter (y ≤ ·) = [] :=
            List.filter_eq_nil_iff.mpr fun x hx ↦ by
              simp only [List.mem_map, List.mem_range] at hx
              obtain ⟨a, ha, rfl⟩ := hx; simp; omega
          have hr : (((List.map (y - 1 + ·) (List.range (w.length + 1 - y))).map (· + 1))).filter
              (y ≤ ·) = ((List.map (y - 1 + ·) (List.range (w.length + 1 - y))).map (· + 1)) :=
            List.filter_eq_self.mpr fun x hx ↦ by
              simp only [List.mem_map, List.mem_range] at hx
              obtain ⟨_, ⟨a, _, rfl⟩, rfl⟩ := hx; simp; omega
          rw [hl, hr]; simp
        have hB_cnt : B_nexc.countP (· < n₀ + 1) = m' + 1 - y := by
          have hw_cnt_top : w.count (n₀ + 1) = b := by
            have := count_of_mem_multiPerms hw (n₀ + 1); simp at this
            exact this.trans (Fin.snoc_last (α := fun _ ↦ ℕ) b k')
          have hsplit_w : w.Perm (gExcWord g h w ++ (A_nexc ++ B_nexc)) := by
            rw [← hnexc_w, gExcWord_def, gNexcWord_def]
            have hperm_sub : ∀ (v : List ℕ) (I : Finset (Fin v.length)),
                v.Perm (v.extractSubword I ++ v.extractSubword Iᶜ) := by
              intro v I
              rw [extractSubword_eq_map_filter_finRange, extractSubword_eq_map_filter_finRange,
                ← List.map_append]
              have hperm_idx : (List.finRange v.length).Perm
                  ((List.finRange v.length).filter (· ∈ I) ++
                    (List.finRange v.length).filter (· ∈ Iᶜ)) := by
                rw [List.perm_iff_count]; intro a
                induction (List.finRange v.length) with
                | nil => simp
                | cons x xs ih =>
                    rw [List.count_append] at ih ⊢
                    by_cases hx : x ∈ I
                    · have hxc : x ∉ Iᶜ := by simp [hx]
                      simp only [List.filter_cons, hx, hxc, decide_true, decide_false,
                        Bool.false_eq_true, ite_true, ite_false, List.count_cons]; omega
                    · have hxc : x ∈ Iᶜ := by simp [hx]
                      simp only [List.filter_cons, hx, hxc, decide_true, decide_false,
                        Bool.false_eq_true, ite_true, ite_false, List.count_cons]; omega
              have hmap_self : (List.finRange v.length).map (fun i ↦ v[i.1]) = v :=
                List.ext_getElem (by simp) fun i _ _ ↦ by simp
              conv_lhs => rw [← hmap_self]
              exact hperm_idx.map _
            exact hperm_sub w (gExcpFinSet g h w)
          have hexc_cnt_top : (gExcWord g h w).count (n₀ + 1) = 0 :=
            List.count_eq_zero.mpr fun hm ↦ by
              rw [gExcWord_eq_subwordAt, subwordAt, List.mem_map] at hm
              obtain ⟨q, hq, hget⟩ := hm
              simp only [List.mem_filter, decide_eq_true_eq] at hq
              have hqm := mem_gExcpSet_le_sub_gamma hg hw hq.2
              have := hlt_top_of_lt_y q hqm.1 (by omega); omega
          have hA_cnt_top : A_nexc.count (n₀ + 1) = 0 :=
            List.count_eq_zero.mpr fun hm ↦ by
              obtain ⟨q, hq, hget⟩ := List.mem_map.mp hm
              simp only [L_nexc_lt, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, posRange,
                List.mem_map, List.mem_range] at hq
              obtain ⟨⟨a, ha, rfl⟩, _, hlt⟩ := hq
              have := hlt_top_of_lt_y (a + 1) (Nat.succ_pos a) hlt; omega
          have hB_cnt_top : B_nexc.count (n₀ + 1) = b := by
            have := hsplit_w.count_eq (n₀ + 1)
            rw [hw_cnt_top, List.count_append, List.count_append, hexc_cnt_top, hA_cnt_top] at this
            omega
          have hB_part : B_nexc.countP (· < n₀ + 1) + B_nexc.count (n₀ + 1) = B_nexc.length := by
            have hle_all : ∀ x ∈ B_nexc, x ≤ n₀ + 1 := fun x hx ↦ by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
              have hb_q := hprops.2 q hq
              rw [List.getD_eq_getElem w 0 (by omega)]
              exact (mem_of_mem_multiPerms hw (List.getElem_mem (by omega))).2
            revert hle_all; generalize B_nexc = L; intro hle_all
            induction L with
            | nil => simp
            | cons x xs ih =>
                have hx_le := hle_all x List.mem_cons_self
                have ih' := ih fun z hz ↦ hle_all z (List.mem_cons_of_mem x hz)
                rw [List.countP_cons, List.count_cons, List.length_cons, ← ih']
                simp only [decide_eq_true_eq, beq_iff_eq]
                split_ifs <;> omega
          rw [hB_len, hB_cnt_top] at hB_part; omega
        have hinv_u : inv (gNexcWord g h u) = inv (gNexcWord g h w) + (m' + 1 - y) := by
          rw [hnexc_u, inv_insert_middle, ← hnexc_w, hA_cnt, hB_cnt]; omega
        dsimp only [S] at hsum_eq
        rw [gDen_def, gDen_def, hsum_eq, hexc_word, hinv_u, hc_eq]; omega
      · push Not at hgt_y
        have hc_eq : c = y + (S.filter (y < ·)).card + γ :=
          hlbl_y.symm.trans (gDenLabel_nonExcp_eq k' g h w hsub_S hy_bnd.1 hgt_y hyS)
        have hnle : ¬ (c ≤ S.card + γ) := by
          rw [← hlbl_y, gDenLabel_le_card_add_gamma_iff k' g h w hy_bnd.1 hy_bnd.2]
          dsimp only [S] at hyS; push Not; exact ⟨hgt_y, hyS⟩
        have hexcp_eq : gExcpSet g h u = insert y S := by simp [u, S, y, γ, hexcp_u, hnle]
        have hnexc_u : gNexcWord g h u = gNexcWord g h w := by
          rw [gNexcWord_eq_subwordAt, subwordAt, hu_len, posRange_succ, List.filter_append,
            List.map_append, hexcp_eq]
          have hnot_top : w.length + 1 ∉ insert y S := by
            simp only [Finset.mem_insert, not_or]
            exact ⟨by omega, fun hm ↦ by have := mem_gExcpSet_le_sub_gamma hg hw hm; omega⟩
          simp only [List.filter_singleton, hnot_top, not_false_eq_true, decide_true,
            Bool.cond_true, List.map_singleton]
          rw [filter_split_lt (pairwise_lt_posRange w.length) _ y, List.map_append,
            List.append_assoc]
          have h1 : (posRange w.length).filter
              (fun q ↦ decide (q ∉ insert y S) && decide (q < y)) = L_nexc_lt :=
            List.filter_congr fun q _ ↦ by
              by_cases hlt : q < y
              · simp [hlt, show q ≠ y by omega]
              · simp [hlt]
          have h2 : (posRange w.length).filter
              (fun q ↦ decide (q ∉ insert y S) && decide (y ≤ q)) = jList := by
            simp only [jList, denPhiNexcpFrom_def, posRange]
            refine List.filter_congr fun q _ ↦ ?_
            by_cases hqy : q = y
            · subst hqy; simp [-mem_gExcpSet_iff]
            · by_cases hge : y ≤ q <;> by_cases hqs : q ∈ S
              · simp [-mem_gExcpSet_iff, S, hqy, hge, hqs]
              · simp [-mem_gExcpSet_iff, S, hqy, hge, hqs, show y + 1 ≤ q by omega]
              · simp [hge, show ¬ (y + 1 ≤ q) by omega]
              · simp [hge, show ¬ (y + 1 ≤ q) by omega]
          rw [h1, h2, hA_nexc_eq]
          have hsuff := map_shiftInsertRight_suffix_append_last (n₀ + 1) w [y] jList
            hprops.1 hprops.2
          rw [show [y] ++ jList = posList from rfl, ← hu_eq] at hsuff
          simp only [List.cons_ne_nil, dite_false, List.length_singleton, Nat.sub_self,
            List.getElem_singleton] at hsuff
          have hlast_u : u.getD (w.length + 1 - 1) 0 = u.getD w.length 0 := rfl
          rw [hlast_u, hsuff, hnexc_w]; rfl
        set L_exc_lt := (posRange w.length).filter (fun q ↦ decide (q ∈ S) && decide (q < y))
        set L_exc_gt := (posRange w.length).filter (fun q ↦ decide (q ∈ S) && decide (y ≤ q))
        set E_lt := L_exc_lt.map (fun q ↦ w.getD (q - 1) 0)
        set E_gt := L_exc_gt.map (fun q ↦ w.getD (q - 1) 0)
        have hexc_w : gExcWord g h w = E_lt ++ E_gt := by
          rw [gExcWord_eq_subwordAt, subwordAt,
            filter_split_lt (pairwise_lt_posRange w.length) _ y, List.map_append]
        have hexc_u : gExcWord g h u = E_lt ++ [n₀ + 1] ++ E_gt := by
          rw [gExcWord_eq_subwordAt, subwordAt, hu_len, posRange_succ, List.filter_append,
            hexcp_eq]
          have hnot_top : ¬ (w.length + 1 ∈ insert y S) := by
            simp only [Finset.mem_insert, not_or]
            exact ⟨by omega, fun hm ↦ by have := mem_gExcpSet_le_sub_gamma hg hw hm; omega⟩
          simp only [List.filter_singleton, hnot_top, decide_false, Bool.cond_false,
            List.append_nil]
          rw [filter_split_lt (pairwise_lt_posRange w.length) _ y, List.map_append]
          have h1 : (posRange w.length).filter
              (fun q ↦ decide (q ∈ insert y S) && decide (q < y)) = L_exc_lt :=
            List.filter_congr fun q _ ↦ by
              by_cases hlt : q < y
              · simp [hlt, show q ≠ y by omega]
              · simp [hlt]
          have h2_split : (posRange w.length).filter
              (fun q ↦ decide (q ∈ insert y S) && decide (y ≤ q)) = [y] ++ L_exc_gt := by
            rw [filter_split_lt (pairwise_lt_posRange w.length) _ (y + 1)]
            have hmid_y : (posRange w.length).filter
                (fun q ↦ (decide (q ∈ insert y S) && decide (y ≤ q)) && decide (q < y + 1)) =
                [y] := by
              have : (posRange w.length).filter (fun q ↦ (decide (q ∈ insert y S) &&
                  decide (y ≤ q)) && decide (q < y + 1)) =
                  (posRange w.length).filter (· == y) :=
                List.filter_congr fun q _ ↦ by
                  by_cases hqy : q = y
                  · subst hqy; simp
                  · by_cases hle : y ≤ q
                    · have hlt : ¬ (q < y + 1) := by omega
                      simp [hqy, hle, hlt]
                    · simp [hqy, hle]
              rw [this]; exact filter_beq_posRange hy_bnd.1 hy_le_w
            have h3 : (posRange w.length).filter
                (fun q ↦ (decide (q ∈ insert y S) && decide (y ≤ q)) && decide (y + 1 ≤ q)) =
                L_exc_gt := by
              simp only [L_exc_gt]
              refine List.filter_congr fun q _ ↦ ?_
              by_cases hqy : q = y
              · subst hqy; simp [hyS]
              · by_cases hge : y ≤ q <;> by_cases hqs : q ∈ S
                · simp [hqy, hge, hqs, show y + 1 ≤ q by omega]
                · simp [hqy, hge, hqs, show y + 1 ≤ q by omega]
                · simp [hqy, hge, hqs, show ¬ (y + 1 ≤ q) by omega]
                · simp [hqy, hge, hqs, show ¬ (y + 1 ≤ q) by omega]
            rw [hmid_y, h3]
          rw [h1, h2_split]
          simp only [List.map_append, List.map_cons, List.map_nil]
          have huy_get : u.getD (y - 1) 0 = n₀ + 1 := by
            rw [List.getD_eq_getElem u 0 (by omega)]
            exact getElem_denPhi_space_of_pos hg hw (Nat.pos_of_ne_zero hc0) hc
          have hElt_eq : L_exc_lt.map (fun q ↦ u.getD (q - 1) 0) = E_lt :=
            List.map_congr_left fun q hq ↦ by
              simp only [L_exc_lt, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, posRange,
                List.mem_map, List.mem_range] at hq
              obtain ⟨⟨a, ha, rfl⟩, _, hlt⟩ := hq
              rw [Nat.add_sub_cancel, List.getD_eq_getElem u 0 (by omega),
                List.getD_eq_getElem w 0 ha]
              exact getElem_denPhi_of_lt_space hg hw hlt
          have hEgt_eq : L_exc_gt.map (fun q ↦ u.getD (q - 1) 0) = E_gt :=
            List.map_congr_left fun q hq ↦ by
              simp only [L_exc_gt, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, posRange,
                List.mem_map, List.mem_range] at hq
              obtain ⟨⟨a, ha, rfl⟩, hqS, _⟩ := hq
              have hnot_pos : a + 1 ∉ posList := fun hm ↦ by
                rcases List.mem_cons.mp hm with heq_y | hj
                · exact hyS (heq_y ▸ hqS)
                · simp only [jList, denPhiNexcpFrom_def, List.mem_filter, decide_eq_true_eq] at hj
                  exact hj.2.2 hqS
              rw [Nat.add_sub_cancel, List.getD_eq_getElem u 0 (by omega),
                List.getD_eq_getElem w 0 ha, List.getElem_of_eq hu_eq _]
              exact getElem_shiftInsertRight_of_notMem (n₀ + 1) w posList (Nat.succ_pos a)
                (by omega) hnot_pos
          rw [hElt_eq, huy_get, hEgt_eq]; simp [List.append_assoc]
        have hElt_cnt : E_lt.countP (n₀ + 1 ≤ ·) = 0 := List.countP_eq_zero.mpr fun x hx ↦ by
          obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
          simp only [L_exc_lt, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq, posRange,
            List.mem_map, List.mem_range] at hq
          obtain ⟨⟨a, ha, rfl⟩, _, hlt⟩ := hq
          have := hlt_top_of_lt_y (a + 1) (Nat.succ_pos a) hlt; simp at this ⊢; omega
        have hEgt_cnt : E_gt.countP (· ≤ n₀ + 1) = (S.filter (y < ·)).card := by
          have hall : E_gt.countP (· ≤ n₀ + 1) = L_exc_gt.length := by
            rw [List.countP_eq_length.mpr fun x hx ↦ by
              obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hx
              simp only [L_exc_gt, List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] at hq
              obtain ⟨hq1, hq2, _⟩ := mem_gExcpSet_iff.mp hq.2.1
              have hq2' : q ≤ w.length := hq2
              rw [List.getD_eq_getElem w 0 (by omega)]
              have hle :=
                (mem_of_mem_multiPerms hw (List.getElem_mem (by omega : q - 1 < w.length))).2
              simp [hle]]
            simp [E_gt]
          rw [hall]
          have hnod : L_exc_gt.Nodup := ((pairwise_lt_posRange w.length).filter _).imp ne_of_lt
          have hto : L_exc_gt.toFinset = S.filter (y < ·) := by
            ext q; simp only [L_exc_gt, List.mem_toFinset, List.mem_filter, Bool.and_eq_true,
              decide_eq_true_eq, posRange, List.mem_map, List.mem_range, Finset.mem_filter]
            refine ⟨fun ⟨_, hqS, hyq⟩ ↦ ⟨hqS, ?_⟩, fun ⟨hqS, hlt⟩ ↦ ?_⟩
            · have : q ≠ y := fun h ↦ hyS (h ▸ hqS); omega
            · obtain ⟨hq1, hq2, _⟩ := mem_gExcpSet_iff.mp hqS
              exact ⟨⟨q - 1, by omega, by omega⟩, hqS, hlt.le⟩
          rw [← List.toFinset_card_of_nodup hnod, hto]
        have himv_u : imv (gExcWord g h u) = imv (gExcWord g h w) + (S.filter (y < ·)).card := by
          rw [hexc_u, imv_insert_middle, ← hexc_w, hElt_cnt, hEgt_cnt]; omega
        have hsum_u : (∑ i ∈ gExcpSet g h u, (i + denGapCount g u i)) =
            y + γ + ∑ i ∈ S, (i + denGapCount g w i) := by
          rw [Finset.sum_add_distrib, Finset.sum_add_distrib, sum_gExcpSet_denGapCount,
            sum_gExcpSet_denGapCount, hexcp_eq, Finset.sum_insert hyS, hexc_u, hexc_w]
          have hmap_eq : ∀ L : List ℕ, (∀ x ∈ L, x ≤ n₀ + 1) →
              L.map (gapOfVal g u) = L.map (gapOfVal g w) := fun L hL ↦
            List.map_congr_left fun x hx ↦ gapOfVal_denPhi_eq hg hw hc (hL x hx)
          have hbnd_all : ∀ x ∈ E_lt ++ E_gt, x ≤ n₀ + 1 := fun x hx ↦ by
            rw [← hexc_w, gExcWord_eq_subwordAt, subwordAt, List.mem_map] at hx
            obtain ⟨q, hq, rfl⟩ := hx
            simp only [List.mem_filter, decide_eq_true_eq] at hq
            obtain ⟨hq1, hq2, _⟩ := mem_gExcpSet_iff.mp hq.2
            rw [List.getD_eq_getElem w 0 (by omega)]
            exact (mem_of_mem_multiPerms hw (List.getElem_mem (by omega))).2
          simp only [List.map_append, List.map_singleton, List.sum_append, List.sum_singleton]
          rw [gapOfVal_denPhi_eq hg hw hc (le_refl (n₀ + 1)), gapOfVal_top_eq_gammaSum hw]
          rw [hmap_eq E_lt (fun x hx ↦ hbnd_all x (List.mem_append_left _ hx)),
            hmap_eq E_gt (fun x hx ↦ hbnd_all x (List.mem_append_right _ hx))]
          omega
        dsimp only [S] at hsum_u
        rw [gDen_def, gDen_def, hsum_u, himv_u, hnexc_u, hc_eq]; omega

end DenPhiStats

/-! ### 2. Refined Excedance Number Transition under `\phi_{n, g, h}` -/

section DenPhiExc

/-- Filter characterization
$g\mathrm{exc}_\ell(w) = |\{i \in g\mathrm{Excp}_h(w) \mid \delta_\ell < i\}|$
whenever $h \le g + \ell$ and $\ell \le n_0 + 1$. -/
theorem gExc_eq_card_filter_gExcpSet {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h l : ℕ}
    (hgl_ge : h ≤ g + l) (hl_le : l ≤ n₀ + 1)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) :
    gExc g l w = ((gExcpSet g h w).filter (deltaSum (Fin.snoc k' 0) l < ·)).card := by
  have hlex := lexNormalForm_of_mem_multiPerms hw
  rw [gExc_def]
  set A := Finset.univ.filter fun idx : Fin w.length ↦
    (w.mergeSort (· ≤ ·))[idx.1]'(by simp) + g ≤ w[idx.1] ∧
      l ≤ (w.mergeSort (· ≤ ·))[idx.1]'(by simp)
  have himg : A.image (fun idx : Fin w.length ↦ idx.1 + 1) =
      (gExcpSet g h w).filter (deltaSum (Fin.snoc k' 0) l < ·) := by
    ext i
    simp only [A, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      ← List.lexNormalForm_eq_mergeSort, mem_gExcpSet_iff]
    refine ⟨fun ⟨idx, ⟨hgap, hlx⟩, hi_eq⟩ ↦ ?_, fun ⟨⟨hi1, hi2, hgap, _⟩, hδ⟩ ↦ ?_⟩
    · subst hi_eq
      have hj_len : idx.1 < (sortedWord (Fin.snoc k' b)).length := by
        rw [length_sortedWord]; have := length_of_mem_multiPerms hw; exact this ▸ idx.2
      have hx_eq : w.lexNormalForm[idx.1]'(by simp) = (sortedWord (Fin.snoc k' b))[idx.1]'hj_len :=
        by simp [hlex]
      have hnot_lt : ¬ (sortedWord (Fin.snoc k' b))[idx.1]'hj_len < l := by
        have : w.lexNormalForm[idx.1]'(by simp) < l ↔ False := by
          simp only [iff_false, not_lt]; exact hlx
        rw [hx_eq] at this; exact this.mp
      have hge_δ := mt (getElem_sortedWord_snoc_lt_iff_lt_deltaSum k' 0 b hl_le hj_len).mpr hnot_lt
      have hδ_le : deltaSum (Fin.snoc k' 0) l ≤ idx.1 := by omega
      have hlo : l ≤ w.lexNormalForm[idx.1]'(by simp) := hlx
      exact ⟨⟨Nat.succ_pos _, idx.2, hgap, by simp only [Nat.add_sub_cancel]; omega⟩, by omega⟩
    · have hj_len : i - 1 < (sortedWord (Fin.snoc k' b)).length := by
        rw [length_sortedWord]; have := length_of_mem_multiPerms hw; omega
      have hx_eq : w.lexNormalForm[i - 1]'(by simp; omega) =
          (sortedWord (Fin.snoc k' b))[i - 1]'hj_len := by simp [hlex]
      have hnot_δ : ¬ (i - 1 < deltaSum (Fin.snoc k' 0) l) := by omega
      have hge_l := mt (getElem_sortedWord_snoc_lt_iff_lt_deltaSum k' 0 b hl_le hj_len).mp hnot_δ
      have hge_lx : l ≤ w.lexNormalForm[i - 1]'(by simp; omega) := by
        rw [hx_eq]; omega
      exact ⟨⟨i - 1, by omega⟩, ⟨by simpa using hgap, hge_lx⟩, by simp; omega⟩
  rw [← himg, Finset.card_image_of_injective _ (fun a b hab ↦ Fin.ext (Nat.succ.inj hab))]
  congr 1; ext idx; simp [A, ← List.lexNormalForm_eq_mergeSort]

/-- Cardinality bound $|g\mathrm{Excp}_h(w)| \le g\mathrm{exc}_\ell(w) + \delta_\ell$. -/
theorem card_gExcpSet_le_gExc_add_deltaSum {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h l : ℕ}
    (hgl_ge : h ≤ g + l) (hl_le : l ≤ n₀ + 1)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) :
    (gExcpSet g h w).card ≤ gExc g l w + deltaSum (Fin.snoc k' 0) l := by
  rw [gExc_eq_card_filter_gExcpSet hgl_ge hl_le hw]
  set S := gExcpSet g h w; set δ := deltaSum (Fin.snoc k' 0) l
  have hpart : S.card = (S.filter (δ < ·)).card + (S.filter (¬ δ < ·)).card := by
    conv_lhs => rw [← Finset.filter_union_filter_not_eq (δ < ·) S]
    exact Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_not S S (δ < ·))
  have hle_δ : (S.filter (¬ δ < ·)).card ≤ δ := by
    have hsub : S.filter (¬ δ < ·) ⊆ Finset.Icc 1 δ := fun i hi ↦ by
      obtain ⟨hiS, hnot⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_Icc.mpr ⟨(mem_gExcpSet_iff.mp hiS).1, by omega⟩
    simpa using Finset.card_le_card hsub
  omega

/-- Refined excedance-number transition under $\phi_{n, g, h}$: for $1 \le g$, $1 \le \ell$, and
$h \le g + \ell \le n_0 + 1$, $g\mathrm{exc}_\ell(\phi_{n, g, h}(w, c))$ equals
$g\mathrm{exc}_\ell(w)$ if $c \le g\mathrm{exc}_\ell(w) + \delta_\ell + \gamma_g$ and
$g\mathrm{exc}_\ell(w) + 1$ otherwise. -/
theorem gExc_denPhi {n₀ : ℕ} {k' : Fin n₀ → ℕ} {b g h l c : ℕ} (hg : 1 ≤ g) (hl : 1 ≤ l)
    (hgl_ge : h ≤ g + l) (hgl_le : g + l ≤ n₀ + 1)
    {w : List ℕ} (hw : w ∈ multiPerms (Fin.snoc k' b)) (hc : c ≤ multSum k') :
    gExc g l (denPhi k' g h w c) =
      if c ≤ gExc g l w + deltaSum (Fin.snoc k' 0) l + gammaSum (Fin.snoc k' 0) g then
        gExc g l w
      else gExc g l w + 1 := by
  have hn : max (g + 1) h ≤ n₀ + 1 := max_le (by omega) (by omega)
  have hl_le : l ≤ n₀ + 1 := by omega
  have hu := denPhi_mem_multiPerms (h := h) hg hw hc
  rw [gExc_eq_card_filter_gExcpSet (h := h) hgl_ge hl_le hu,
    gExc_eq_card_filter_gExcpSet (h := h) hgl_ge hl_le hw,
    gExcpSet_denPhi hg hn hw hc]
  set S := gExcpSet g h w
  set δ := deltaSum (Fin.snoc k' 0) l
  set γ := gammaSum (Fin.snoc k' 0) g
  set y := gDenSpaceOfLabel k' g h w c
  by_cases hle_S : c ≤ S.card + γ
  · have hbnd_S := card_gExcpSet_le_gExc_add_deltaSum (h := h) hgl_ge hl_le hw
    rw [gExc_eq_card_filter_gExcpSet (h := h) hgl_ge hl_le hw] at hbnd_S
    change S.card ≤ (S.filter (δ < ·)).card + δ at hbnd_S
    have hle_rhs : c ≤ (S.filter (δ < ·)).card + δ + γ := by omega
    simp [hle_S, hle_rhs]
  · have hy_bnd := gDenSpaceOfLabel_bounds k' g h w c
    have hlbl_y := gDenLabel_gDenSpaceOfLabel (h := h) hg hw hc
    have hnot_or := mt (gDenLabel_le_card_add_gamma_iff k' g h w hy_bnd.1 hy_bnd.2).mpr
      (by simpa [S, γ, y, hlbl_y] using hle_S)
    have hy_le : y ≤ multSum k' - γ := by simp only [not_or, not_lt] at hnot_or; exact hnot_or.1
    have hy_notS : y ∉ S := (not_or.mp hnot_or).2
    have hc_eq : c = y + (S.filter (y < ·)).card + γ :=
      hlbl_y.symm.trans (gDenLabel_nonExcp_eq k' g h w
        (gExcpSet_subset_Icc_sub_gamma h hg hw) hy_bnd.1 hy_le hy_notS)
    simp only [hle_S, ite_false]
    by_cases hδy : δ < y
    · have hflt_ins : (insert y S).filter (δ < ·) = insert y (S.filter (δ < ·)) := by
        rw [Finset.filter_insert, ite_eq_left hδy]
      have hy_not_flt : y ∉ S.filter (δ < ·) := fun hm ↦ hy_notS (Finset.mem_filter.mp hm).1
      have hsub_u : S.filter (δ < ·) ⊆ S.filter (y < ·) ∪ Finset.Ioo δ y := fun i hi ↦ by
        obtain ⟨hiS, hδi⟩ := Finset.mem_filter.mp hi
        have hne : i ≠ y := fun h ↦ hy_notS (h ▸ hiS)
        by_cases hyi : y < i
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiS, hyi⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Ioo.mpr ⟨hδi, by omega⟩)
      have hcard_u := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
      rw [Nat.card_Ioo] at hcard_u
      have hnle_rhs : ¬ (c ≤ (S.filter (δ < ·)).card + δ + γ) := by omega
      rw [hflt_ins, Finset.card_insert_of_notMem hy_not_flt, ite_eq_right hnle_rhs]
    · have hflt_ins : (insert y S).filter (δ < ·) = S.filter (δ < ·) := by
        rw [Finset.filter_insert, ite_eq_right hδy]
      have hsub_u : S.filter (y < ·) ⊆ S.filter (δ < ·) ∪ Finset.Ioc y δ := fun i hi ↦ by
        obtain ⟨hiS, hyi⟩ := Finset.mem_filter.mp hi
        by_cases hδi : δ < i
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiS, hδi⟩)
        · exact Finset.mem_union_right _ (Finset.mem_Ioc.mpr ⟨hyi, by omega⟩)
      have hcard_u := (Finset.card_le_card hsub_u).trans (Finset.card_union_le _ _)
      rw [Nat.card_Ioc] at hcard_u
      have hle_rhs : c ≤ (S.filter (δ < ·)).card + δ + γ := by have := hy_bnd.1; omega
      rw [hflt_ins, ite_eq_left hle_rhs]

end DenPhiExc

end Papers.arxiv_2601_20201
