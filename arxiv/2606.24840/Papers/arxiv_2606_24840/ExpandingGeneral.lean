module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Olga Azenhas, "The inverse reduction map in
   the quantum Littlewood-Richardson bijection", arXiv:2606.24840,
   https://arxiv.org/abs/2606.24840v2. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24840.ExpandingLength

/-!
# General Inverse Reduction Map and Bijectivity

This module establishes the core inverse-reduction theorem for arbitrary symplectic columns:
`remCol (expCol n l a) = expPool n l a` (`remCol_expCol`) and `redCol (expCol n l a) = a`
(`redCol_expCol`), yielding the explicit inverse reduction map `exp` (`\eqref{exp}`) inverse to
Watanabe's `TauCeti.BoundedSSYT.redSigma` (`redSigma_exp`, `exp_redSigma`), surjectivity and
bijectivity (`redSigma_surjective`, `redSigma_bijective`, `redSigmaEquiv`, `red_t_surjective`),
and uniqueness (`eq_expCol_of_redCol_eq`) under standard Lean axioms.
-/

@[expose] public section

namespace Papers.arxiv_2606_24840

open TauCeti Young

/-! ### 1. Generic strictly-increasing list and prefix utilities -/

private theorem eq_of_pairwise_lt_of_mem_iff {a b : List ℕ} (ha : a.Pairwise (· < ·))
    (hb : b.Pairwise (· < ·)) (hmem : ∀ x : ℕ, x ∈ a ↔ x ∈ b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons y ys => exact absurd ((hmem y).mpr (by simp)) (by simp)
  | cons x xs ih =>
    cases b with
    | nil => exact absurd ((hmem x).mp (by simp)) (by simp)
    | cons y ys =>
      rcases List.pairwise_cons.mp ha with ⟨hx_lt, hxs⟩
      rcases List.pairwise_cons.mp hb with ⟨hy_lt, hys⟩
      have hx_in : x ∈ y :: ys := (hmem x).mp (by simp)
      have hy_in : y ∈ x :: xs := (hmem y).mpr (by simp)
      have hxy : x = y := by
        simp only [List.mem_cons] at hx_in hy_in
        rcases hx_in with rfl | hx_ys
        · rfl
        · rcases hy_in with rfl | hy_xs
          · rfl
          · have h1 := hx_lt y hy_xs; have h2 := hy_lt x hx_ys; omega
      subst hxy
      congr 1
      refine ih hxs hys fun z ↦ ?_
      have hz := hmem z
      simp only [List.mem_cons] at hz
      constructor
      · intro hzx
        have hne : z ≠ x := fun h ↦ (lt_irrefl x) (h ▸ hx_lt z hzx)
        rcases hz.mp (Or.inr hzx) with rfl | hzs
        · exact absurd rfl hne
        · exact hzs
      · intro hzs
        have hne : z ≠ x := fun h ↦ (lt_irrefl x) (h ▸ hy_lt z hzs)
        rcases hz.mpr (Or.inr hzs) with rfl | hzx
        · exact absurd rfl hne
        · exact hzx

private theorem length_filter_add_length_filter_not (p : ℕ → Bool) (l : List ℕ) :
    (l.filter p).length + (l.filter (fun x ↦ !p x)).length = l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => cases hp : p x <;> (simp [hp]; omega)

private theorem take_succ_eq_append {l : List ℕ} {i : ℕ} (hi : i < l.length) :
    l.take (i + 1) = l.take i ++ [l[i]] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some]

private theorem filter_take_eq_filter_lt_of_pairwise {T ys : List ℕ}
    (hT : T.Pairwise (· < ·)) (hys : ys.Pairwise (· < ·)) (hsub : ∀ y ∈ ys, y ∈ T)
    {m : ℕ} (hm : m < T.length) :
    (T.take m).filter (fun z ↦ decide (z ∈ ys)) = ys.filter (fun z ↦ decide (z < T[m])) := by
  refine eq_of_pairwise_lt_of_mem_iff ((hT.take).filter _) (hys.filter _) fun z ↦ ?_
  simp only [List.mem_filter, decide_eq_true_eq]
  constructor
  · rintro ⟨hz_take, hz_ys⟩
    refine ⟨hz_ys, ?_⟩
    rw [List.mem_take_iff_getElem] at hz_take
    rcases hz_take with ⟨i, hi, rfl⟩
    have him : i < m := lt_of_lt_of_le hi (Nat.min_le_left _ _)
    exact (List.pairwise_iff_getElem.mp hT) i m (lt_trans him hm) hm him
  · rintro ⟨hz_ys, hz_lt⟩
    refine ⟨?_, hz_ys⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hsub z hz_ys)
    have him : i < m := by
      by_contra hge
      rcases eq_or_lt_of_le (show m ≤ i by omega) with rfl | hlt
      · exact (lt_irrefl _) hz_lt
      · have := (List.pairwise_iff_getElem.mp hT) m i hm hi hlt; omega
    exact List.mem_take_iff_getElem.mpr ⟨i, by omega, rfl⟩

private theorem length_take_expCol {n l t : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n t a)
    {m : ℕ} (hm : m < (expCol n l a).length) :
    ((expCol n l a).take m).length =
      (a.filter (fun z ↦ decide (z < (expCol n l a)[m]))).length +
      ((expPool n l a).filter (fun z ↦ decide (z < (expCol n l a)[m]))).length := by
  have hT_pair : (expCol n l a).Pairwise (· < ·) := pairwise_lt_expCol n l a
  have hsum := length_filter_add_length_filter_not (fun z ↦ decide (z ∈ expPool n l a))
    ((expCol n l a).take m)
  have hfilt_a : ((expCol n l a).take m).filter (fun z ↦ !decide (z ∈ expPool n l a)) =
      ((expCol n l a).take m).filter (fun z ↦ decide (z ∈ a)) := by
    refine List.filter_congr fun z hz ↦ ?_
    have hzT : z ∈ expCol n l a := List.mem_of_mem_take hz
    rcases (mem_expCol_iff ha).mp hzT with hza | hzp
    · have hnzp : z ∉ expPool n l a := fun hm' ↦ disjoint_expPool n l a z ⟨hza, hm'⟩
      simp [hza, hnzp]
    · have hnza : z ∉ a := fun hm' ↦ disjoint_expPool n l a z ⟨hm', hzp⟩
      simp [hzp, hnza]
  have h1 := filter_take_eq_filter_lt_of_pairwise hT_pair (pairwise_lt_expPool n l a)
    (fun z hz ↦ (mem_expCol_iff ha).mpr (Or.inr hz)) hm
  have h2 := filter_take_eq_filter_lt_of_pairwise hT_pair ha.2.1
    (fun z hz ↦ (mem_expCol_iff ha).mpr (Or.inl hz)) hm
  rw [hfilt_a, h1, h2] at hsum
  omega

/-! ### 2. Capacity-saturation bound for selected `expPoolPairs` -/

private theorem exists_pair_mem_freePoolPairs_of_mem {n : ℕ} {a : List ℕ} {z : ℕ}
    (hz : z ∈ freePool n a) :
    (¬ Even z → (z, z + 1) ∈ freePoolPairs n a) ∧
      (Even z → (z - 1, z) ∈ freePoolPairs n a) := by
  rw [freePool_eq_flatMap_pairs, List.mem_flatMap] at hz
  rcases hz with ⟨p, hp, hzp⟩
  have hspec := mem_freePoolPairs_spec hp
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hzp
  refine ⟨fun hodd ↦ ?_, fun heven ↦ ?_⟩
  · rcases hzp with rfl | rfl
    · have heq : (p.1, p.1 + 1) = p := Prod.ext rfl hspec.1.symm
      rwa [heq]
    · exact absurd hspec.2.2.1 hodd
  · rcases hzp with rfl | rfl
    · exact absurd heven hspec.2.1
    · have heq : (p.2 - 1, p.2) = p := Prod.ext (by omega) rfl
      rwa [heq]

private theorem exists_satBlock_of_rejected_below {n l t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) (hsym : IsSymplecticCol a) (heven : Even (l - t))
    {p q : ℕ × ℕ} (hp : p ∈ freePoolPairs n a) (hq : q ∈ expPoolPairs n l a)
    (hpq : p.1 < q.1) (hp_not : p ∉ expPoolPairs n l a) :
    ∃ j : Fin (decomposeCol a).blocks.length,
      p.1 < (decomposeCol a).blocks[j.1].start ∧
      (decomposeCol a).blocks[j.1].start < q.1 ∧
      IsSatBlock n l a j := by
  have heven_lt : Even (l - a.length) := by rwa [ha.1]
  have heven_caps : ∀ j : Fin (decomposeCol a).blocks.length, Even ((decomposeCol a).blockCap j) :=
    fun j ↦ ((decomposeCol a).blockCap_spec (isCanonical_decomposeCol ha.2.1
      fun x hx ↦ (ha.2.2 x hx).1) (by simpa [toList_decomposeCol] using hsym) j).2
  have hq_free : q ∈ freePoolPairs n a := (expPoolPairs_sublist n l a).subset hq
  have hq_bnd := ((greedyPickPairs_mem_iff_lt_cap (capAt a l) (freePoolPairs n a) 0
    (pairwise_fst_lt_freePoolPairs n a) Even.zero (even_capAt heven_lt heven_caps) hq_free).1
    (by simpa [expPoolPairs_def] using hq))
  have hp_bnd := ((greedyPickPairs_mem_iff_lt_cap (capAt a l) (freePoolPairs n a) 0
    (pairwise_fst_lt_freePoolPairs n a) Even.zero (even_capAt heven_lt heven_caps) hp).2
    (by simpa [expPoolPairs_def] using hp_not))
  rw [← expPoolPairs_def] at hq_bnd hp_bnd
  have hmono_pq := length_filter_lt_mono Prod.fst (expPoolPairs n l a) hpq.le
  have hcap_lt : capAt a l p.1 < capAt a l q.1 := by omega
  rcases capAt_eq_sub_or_exists_blockCap a l p.1 with hsub | ⟨j, hpB, hcap_eq⟩
  · have hq_le := capAt_le_sub a l q.1
    omega
  · have hBq_le : (decomposeCol a).blocks[j.1].start ≤ q.1 := by
      by_contra! hqB
      have hq_le := capAt_le_blockCap a l q.1 j hqB
      omega
    have hB_mem : (decomposeCol a).blocks[j.1].start ∈ a := by
      have hc := isCanonical_decomposeCol ha.2.1 fun x hx ↦ (ha.2.2 x hx).1
      have hlen2 : 2 ≤ (decomposeCol a).blocks[j.1].len :=
        (hc.2.2.2.1 _ (List.getElem_mem j.isLt)).2.2.1
      obtain ⟨hlt, hget⟩ := (decomposeCol a).getElem_toList_prefixLen j.isLt (by omega : 0 < _)
      have hmem_d : (decomposeCol a).blocks[j.1].start ∈ (decomposeCol a).toList := by
        rw [← Nat.add_zero ((decomposeCol a).blocks[j.1].start), ← hget]
        exact List.getElem_mem hlt
      simpa [toList_decomposeCol] using hmem_d
    have hq_free_x : q.1 ∈ freePool n a := (mem_freePoolPairs_spec hq_free).2.2.2.2.2.1
    have hq_ne_B : (decomposeCol a).blocks[j.1].start ≠ q.1 := fun heq ↦
      (mem_freePool_iff.mp hq_free_x).2.2.1 (heq ▸ hB_mem)
    have hBq : (decomposeCol a).blocks[j.1].start < q.1 := lt_of_le_of_ne hBq_le hq_ne_B
    have hmono_pB := length_filter_lt_mono Prod.fst (expPoolPairs n l a) hpB.le
    have hupp := two_mul_count_lt_block_le_blockCap n l a j
    refine ⟨j, hpB, hBq, ?_⟩
    rw [isSatBlock_def]
    omega

private theorem exp_pair_removal_bound {n l t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) (hsym : IsSymplecticCol a) (heven : Even (l - t))
    {x y : ℕ} (hq : (x, y) ∈ expPoolPairs n l a) :
    x ≤ 2 * (a.filter (fun z ↦ decide (z < x))).length +
      ((expPool n l a).filter (fun z ↦ decide (z < x))).length + 1 := by
  classical
  have hq_free : (x, y) ∈ freePoolPairs n a := (expPoolPairs_sublist n l a).subset hq
  have hq_spec := mem_freePoolPairs_spec hq_free
  have hx_odd : ¬ Even x := hq_spec.2.1
  have hx_free : x ∈ freePool n a := hq_spec.2.2.2.2.2.1
  have hx_bounds := mem_freePool_bounds hx_free
  have hx_not_a : x ∉ a := (mem_freePool_iff.mp hx_free).2.2.1
  let d := decomposeCol a
  let S : Finset (Fin d.blocks.length) :=
    Finset.univ.filter fun j ↦ IsSatBlock n l a j ∧ d.blocks[j.1].start < x
  by_cases hS : S.Nonempty
  · let jstar := S.max' hS
    have hjstar_mem : jstar ∈ S := S.max'_mem hS
    have hjstar_sat : IsSatBlock n l a jstar := (Finset.mem_filter.mp hjstar_mem).2.1
    have hjstar_lt : d.blocks[jstar.1].start < x := (Finset.mem_filter.mp hjstar_mem).2.2
    have hjstar_max : ∀ j ∈ S, j ≤ jstar := fun j hj ↦ S.le_max' j hj
    let B := d.blocks[jstar.1].start
    let L := d.blocks[jstar.1].len
    let P := d.prefixLen jstar.1
    have hc := isCanonical_decomposeCol ha.2.1 fun z hz ↦ (ha.2.2 z hz).1
    have hblk := hc.2.2.2.1 d.blocks[jstar.1] (List.getElem_mem jstar.isLt)
    have hB_odd : ¬ Even B := hblk.1
    have hL2 : 2 ≤ L := hblk.2.2.1
    have hsym_d : IsSymplecticCol d.toList := by
      dsimp only [d]; rw [toList_decomposeCol]; exact hsym
    have hspec := d.blockCap_spec hc hsym_d jstar
    have hrange_sub_a : ∀ z ∈ List.range' B L, z ∈ a := by
      intro z hz
      rcases List.mem_range'.mp hz with ⟨c, hc_lt, hzc⟩
      simp only [Nat.one_mul] at hzc
      subst hzc
      obtain ⟨hlt, hget⟩ := d.getElem_toList_prefixLen jstar.isLt hc_lt
      have hmem_d : B + c ∈ d.toList := hget ▸ List.getElem_mem hlt
      simpa [d, toList_decomposeCol] using hmem_d
    have hBL_le_x : B + L ≤ x := by
      by_contra! hxBL
      have hx_in_range : x ∈ List.range' B L :=
        List.mem_range'.mpr ⟨x - B, by omega, by omega⟩
      exact hx_not_a (hrange_sub_a x hx_in_range)
    have h_all_Ico : ∀ p ∈ freePoolPairs n a, B ≤ p.1 → p.1 < x → p ∈ expPoolPairs n l a := by
      intro p hp hBp hpx
      by_contra hp_not
      obtain ⟨j', hpB', hj'x, hj'_sat⟩ :=
        exists_satBlock_of_rejected_below ha hsym heven hp hq hpx hp_not
      have hj'_in_S : j' ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ j', hj'_sat, hj'x⟩
      have hj'_gt : jstar < j' := by
        refine Fin.lt_def.mpr ?_
        by_contra hle'
        rcases eq_or_lt_of_le (show j'.1 ≤ jstar.1 by omega) with heq | hlt'
        · have hB_eq : d.blocks[j'.1].start = B :=
            congrArg (fun idx : Fin d.blocks.length ↦ d.blocks[idx.1].start) (Fin.ext heq)
          dsimp only [B, d] at hBp hB_eq
          omega
        · have hlt_B := block_start_strictMono hc hlt' jstar.isLt
          dsimp only [B, d] at hBp
          omega
      exact (not_le_of_gt hj'_gt) (hjstar_max j' hj'_in_S)
    have heq_Ico : (freePool n a).filter (fun z ↦ decide (B ≤ z ∧ z < x)) =
        (expPool n l a).filter (fun z ↦ decide (B ≤ z ∧ z < x)) := by
      refine eq_of_pairwise_lt_of_mem_iff ((pairwise_lt_freePool n a).filter _)
        ((pairwise_lt_expPool n l a).filter _) fun z ↦ ?_
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨hz_free, hBz, hzx⟩
        refine ⟨?_, hBz, hzx⟩
        by_cases hze : Even z
        · have hne_zB : z ≠ B := fun heq ↦ hB_odd (heq ▸ hze)
          have hzm1_pair := (exists_pair_mem_freePoolPairs_of_mem hz_free).2 hze
          have hzm1_exp := h_all_Ico (z - 1, z) hzm1_pair (by omega) (by omega)
          rw [expPool_def, List.mem_flatMap]
          exact ⟨(z - 1, z), hzm1_exp, by simp⟩
        · have hz_pair := (exists_pair_mem_freePoolPairs_of_mem hz_free).1 hze
          have hz_exp := h_all_Ico (z, z + 1) hz_pair hBz hzx
          rw [expPool_def, List.mem_flatMap]
          exact ⟨(z, z + 1), hz_exp, by simp⟩
      · rintro ⟨hz_exp, hBz, hzx⟩
        exact ⟨mem_freePool_of_mem_expPool hz_exp, hBz, hzx⟩
    have hcard_free := card_freePool_Ico_block_ge ha.2.1 (fun z hz ↦ (ha.2.2 z hz).1)
      (j := jstar) hx_odd (by omega : x ≤ 2 * n + 1) hBL_le_x
    dsimp only at hcard_free
    have ha_split := length_filter_lt_add_Ico a hjstar_lt.le
    have hexp_split := length_filter_lt_add_Ico (expPool n l a) hjstar_lt.le
    have ha_pref := (length_a_filter_ge_of_prefixLen ha.2.1 (fun z hz ↦ (ha.2.2 z hz).1)
      (j := jstar)).2
    have hexp_pref : ((expPool n l a).filter (fun z ↦ decide (z < B))).length =
        d.blockCap jstar := by
      dsimp only [B, d] at *
      rw [length_expPool_filter_lt_of_odd n l a hB_odd]
      rw [isSatBlock_def] at hjstar_sat
      exact hjstar_sat
    have hL_le : L ≤ (a.filter (fun z ↦ decide (B ≤ z ∧ z < x))).length := by
      have hr_pair : (List.range' B L).Pairwise (· < ·) :=
        List.pairwise_iff_getElem.mpr fun i₁ i₂ _ _ hij ↦ by
          rw [List.getElem_range', List.getElem_range']
          omega
      have hn_r : (List.range' B L).Nodup := hr_pair.nodup
      have hn_f : (a.filter (fun z ↦ decide (B ≤ z ∧ z < x))).Nodup :=
        (ha.2.1.sublist List.filter_sublist).nodup
      have hlen_r : (List.range' B L).length = L := List.length_range'
      rw [← hlen_r, ← List.toFinset_card_of_nodup hn_r, ← List.toFinset_card_of_nodup hn_f]
      refine Finset.card_le_card fun z hz ↦ ?_
      rw [List.mem_toFinset, List.mem_range'] at hz
      rcases hz with ⟨c, hc_lt, rfl⟩
      rw [List.mem_toFinset, List.mem_filter, decide_eq_true_eq]
      refine ⟨hrange_sub_a _ (List.mem_range'.mpr ⟨c, hc_lt, rfl⟩), ?_, ?_⟩
      · omega
      · dsimp only [B, L] at hBL_le_x ⊢; omega
    dsimp only [B, L, P, d] at *
    rw [heq_Ico] at hcard_free
    omega
  · have h_all_lt : ∀ p ∈ freePoolPairs n a, p.1 < x → p ∈ expPoolPairs n l a := by
      intro p hp hpx
      by_contra hp_not
      obtain ⟨j, _, hjx, hj_sat⟩ :=
        exists_satBlock_of_rejected_below ha hsym heven hp hq hpx hp_not
      exact hS ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj_sat, hjx⟩⟩
    have heq_lt : (freePool n a).filter (fun z ↦ decide (z < x)) =
        (expPool n l a).filter (fun z ↦ decide (z < x)) := by
      refine eq_of_pairwise_lt_of_mem_iff ((pairwise_lt_freePool n a).filter _)
        ((pairwise_lt_expPool n l a).filter _) fun z ↦ ?_
      simp only [List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨hz_free, hzx⟩
        refine ⟨?_, hzx⟩
        by_cases hze : Even z
        · have hzm1_pair := (exists_pair_mem_freePoolPairs_of_mem hz_free).2 hze
          have hzm1_exp := h_all_lt (z - 1, z) hzm1_pair (by omega)
          rw [expPool_def, List.mem_flatMap]
          exact ⟨(z - 1, z), hzm1_exp, by simp⟩
        · have hz_pair := (exists_pair_mem_freePoolPairs_of_mem hz_free).1 hze
          have hz_exp := h_all_lt (z, z + 1) hz_pair hzx
          rw [expPool_def, List.mem_flatMap]
          exact ⟨(z, z + 1), hz_exp, by simp⟩
      · rintro ⟨hz_exp, hzx⟩
        exact ⟨mem_freePool_of_mem_expPool hz_exp, hzx⟩
    have h1_odd : ¬ Even 1 := by decide
    have hcard_free := card_freePool_Ico_ge ha.2.1 (u := 1) (v := x) le_rfl h1_odd hx_odd
      hx_bounds.1 (by omega : x ≤ 2 * n + 1)
    have hIco_free : (freePool n a).filter (fun z ↦ decide (1 ≤ z ∧ z < x)) =
        (freePool n a).filter (fun z ↦ decide (z < x)) :=
      List.filter_congr fun z hz ↦ by simp [(mem_freePool_bounds hz).1]
    have hIco_a : a.filter (fun z ↦ decide (1 ≤ z ∧ z < x)) =
        a.filter (fun z ↦ decide (z < x)) :=
      List.filter_congr fun z hz ↦ by simp [(ha.2.2 z hz).1]
    rw [hIco_free, hIco_a, heq_lt] at hcard_free
    omega

/-! ### 3. Non-removal of `a`-pairs and `remCol (expCol n l a) = expPool n l a` -/

private theorem non_expPool_pair_not_removed {n l t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) (hsym : IsSymplecticCol a)
    {x y : ℕ} (hx : x ∈ a) (hy : y ∈ a) (hxy : x + 1 = y) (hy_even : Even y) :
    2 * (a.filter (fun z ↦ decide (z < x))).length +
      ((expPool n l a).filter (fun z ↦ decide (z < x))).length + 2 ≤ x := by
  have hx_odd : ¬ Even x := by
    have he : Even (x + 1) := hxy ▸ hy_even
    rwa [Nat.even_add_one] at he
  have hx_paired : x ∈ pairedSet a := by
    rw [mem_pairedSet_iff, Nat.paritySwap_apply_odd hx_odd, hxy]
    exact ⟨hx, hy⟩
  rw [pairedSet_eq_blocks_flatten, List.mem_flatten] at hx_paired
  rcases hx_paired with ⟨r, hr_map, hx_r⟩
  rw [List.mem_map] at hr_map
  rcases hr_map with ⟨blk, hblk_mem, rfl⟩
  obtain ⟨j_nat, hj_lt, rfl⟩ := List.getElem_of_mem hblk_mem
  let B := (decomposeCol a).blocks[j_nat].start
  let L := (decomposeCol a).blocks[j_nat].len
  let P := (decomposeCol a).prefixLen j_nat
  have hc := isCanonical_decomposeCol ha.2.1 fun z hz ↦ (ha.2.2 z hz).1
  have hblk := hc.2.2.2.1 (decomposeCol a).blocks[j_nat] (List.getElem_mem hj_lt)
  have hB_odd : ¬ Even B := hblk.1
  have hL_even : Even L := hblk.2.1
  have hsym_d : IsSymplecticCol (decomposeCol a).toList := by
    rw [toList_decomposeCol]; exact hsym
  have hspec := (decomposeCol a).blockCap_spec hc hsym_d ⟨j_nat, hj_lt⟩
  rcases List.mem_range'.mp hx_r with ⟨c, hc_lt, hxc⟩
  simp only [Nat.one_mul] at hxc
  have hc_even : Even c := by
    rcases Nat.even_or_odd c with hce | ⟨r, hr⟩
    · exact hce
    · exfalso
      apply hx_odd
      rw [hxc]
      rcases Nat.even_or_odd B with hBe | ⟨s, hs⟩
      · exact absurd hBe hB_odd
      · exact ⟨s + r + 1, by dsimp only [B] at hs; omega⟩
  have hcL : c + 2 ≤ L := by
    rcases hc_even with ⟨r, hr⟩
    rcases hL_even with ⟨s, hs⟩
    dsimp only [L] at hs hc_lt ⊢
    omega
  have hBx : B ≤ x := by dsimp only [B]; omega
  have hrange_sub_a : ∀ z ∈ List.range' B L, z ∈ a := by
    intro z hz
    rcases List.mem_range'.mp hz with ⟨k, hk, hzk⟩
    simp only [Nat.one_mul] at hzk
    subst hzk
    obtain ⟨hlt, hget⟩ := (decomposeCol a).getElem_toList_prefixLen hj_lt hk
    have hmem_d : B + k ∈ (decomposeCol a).toList := by
      dsimp only [B]
      rw [← hget]
      exact List.getElem_mem hlt
    simpa [toList_decomposeCol] using hmem_d
  have ha_Ico : a.filter (fun z ↦ decide (B ≤ z ∧ z < x)) = List.range' B c := by
    refine eq_of_pairwise_lt_of_mem_iff (ha.2.1.filter _)
      (List.pairwise_iff_getElem.mpr fun i₁ i₂ hi₁ hi₂ hij ↦ by simp; omega) fun z ↦ ?_
    simp only [List.mem_filter, decide_eq_true_eq, List.mem_range']
    constructor
    · rintro ⟨_, hBz, hzx⟩
      exact ⟨z - B, by dsimp only [B] at hBz hzx hxc ⊢; omega, by omega⟩
    · rintro ⟨k, hk, rfl⟩
      refine ⟨hrange_sub_a (B + 1 * k) (List.mem_range'.mpr ⟨k, ?_, rfl⟩), by omega, ?_⟩
      · dsimp only [L]; omega
      · dsimp only [B] at hxc ⊢; omega
  have ha_pref := (length_a_filter_ge_of_prefixLen ha.2.1 (fun z hz ↦ (ha.2.2 z hz).1)
    (j := ⟨j_nat, hj_lt⟩)).2
  have ha_split := length_filter_lt_add_Ico a hBx
  rw [ha_Ico, List.length_range'] at ha_split
  have hexp_filt : (expPool n l a).filter (fun z ↦ decide (z < x)) =
      (expPool n l a).filter (fun z ↦ decide (z < B)) := by
    refine List.filter_congr fun z hz ↦ ?_
    have hz_pool : z ∈ expPool n l a := hz
    by_cases hzB : z < B
    · simp [hzB, show z < x by omega]
    · have hz_not_range : z ∉ List.range' B L := fun hmr ↦
        disjoint_expPool n l a z ⟨hrange_sub_a z hmr, hz_pool⟩
      rw [List.mem_range'] at hz_not_range
      have hge_BL : B + L ≤ z := by
        by_contra! hlt
        exact hz_not_range ⟨z - B, by omega, by omega⟩
      simp [hzB, show ¬ z < x by dsimp only [B, L] at hxc hge_BL; omega]
  have hexp_len : ((expPool n l a).filter (fun z ↦ decide (z < x))).length ≤
      (decomposeCol a).blockCap ⟨j_nat, hj_lt⟩ := by
    rw [hexp_filt, length_expPool_filter_lt_of_odd n l a hB_odd]
    exact two_mul_count_lt_block_le_blockCap n l a ⟨j_nat, hj_lt⟩
  dsimp only [B, L, P] at hspec ha_pref ha_split hexp_len ⊢
  omega

private theorem getElem_succ_eq_add_one_of_odd_mem_expPool {n l t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) {m : ℕ} (hm : m + 1 < (expCol n l a).length)
    (hm_mem : (expCol n l a)[m]'(Nat.lt_of_succ_lt hm) ∈ expPool n l a)
    (hm_odd : ¬ Even ((expCol n l a)[m]'(Nat.lt_of_succ_lt hm))) :
    (expCol n l a)[m + 1]'hm = (expCol n l a)[m]'(Nat.lt_of_succ_lt hm) + 1 ∧
      (expCol n l a)[m + 1]'hm ∈ expPool n l a ∧
      Even ((expCol n l a)[m + 1]'hm) := by
  set T := expCol n l a
  have hT_pair : T.Pairwise (· < ·) := pairwise_lt_expCol n l a
  have hsucc_pool : T[m] + 1 ∈ expPool n l a := by
    simpa [Nat.paritySwap_apply_odd hm_odd] using mem_expPool_paritySwap_iff.mp hm_mem
  have hsucc_T : T[m] + 1 ∈ T := (mem_expCol_iff ha).mpr (Or.inr hsucc_pool)
  obtain ⟨r, hr, hr_eq⟩ := List.getElem_of_mem hsucc_T
  have hm_lt_r : m < r := by
    by_contra hle
    rcases eq_or_lt_of_le (show r ≤ m by omega) with rfl | hlt
    · omega
    · have := (List.pairwise_iff_getElem.mp hT_pair) r m hr (Nat.lt_of_succ_lt hm) hlt; omega
  have h_eq : T[m + 1] = T[m] + 1 := by
    rcases eq_or_lt_of_le (Nat.succ_le_of_lt hm_lt_r) with heq | hlt
    · have heq' : m + 1 = r := heq
      simpa [heq'] using hr_eq
    · have h1 := (List.pairwise_iff_getElem.mp hT_pair) m (m + 1) (Nat.lt_of_succ_lt hm) hm
        (Nat.lt_succ_self m)
      have h2 := (List.pairwise_iff_getElem.mp hT_pair) (m + 1) r hm hr hlt
      omega
  refine ⟨h_eq, h_eq ▸ hsucc_pool, ?_⟩
  rw [h_eq, Nat.even_add_one]
  exact hm_odd

private theorem exists_pair_mem_expPoolPairs_of_even_mem {n l : ℕ} {a : List ℕ} {y : ℕ}
    (hy : y ∈ expPool n l a) (hy_even : Even y) :
    (y - 1, y) ∈ expPoolPairs n l a ∧ 1 ≤ y ∧ ¬ Even (y - 1) ∧ y - 1 ∈ expPool n l a := by
  rw [expPool_def, List.mem_flatMap] at hy
  rcases hy with ⟨p, hp, hyp⟩
  have hspec := mem_freePoolPairs_spec ((expPoolPairs_sublist n l a).subset hp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hyp
  rcases hyp with rfl | rfl
  · exact absurd hy_even hspec.2.1
  · have hy1 : 1 ≤ p.2 := by omega
    have hpeq : (p.2 - 1, p.2) = p := Prod.ext (by omega) rfl
    have hpair : (p.2 - 1, p.2) ∈ expPoolPairs n l a := hpeq ▸ hp
    have hodd : ¬ Even (p.2 - 1) := by rw [show p.2 - 1 = p.1 by omega]; exact hspec.2.1
    have hp1_mem : p.2 - 1 ∈ expPool n l a := by
      rw [expPool_def, List.mem_flatMap]
      exact ⟨p, hp, by simp [show p.2 - 1 = p.1 by omega]⟩
    exact ⟨hpair, hy1, hodd, hp1_mem⟩

private theorem remCol_take_expCol {n l t : ℕ} {a : List ℕ}
    (ha : IsStrictBoundedColumn n t a) (hsym : IsSymplecticCol a) (heven : Even (l - t)) :
    ∀ k : ℕ, (hk : k ≤ (expCol n l a).length) →
      (∀ hk0 : 0 < k,
        ¬ ((expCol n l a)[k - 1]'(by omega) ∈ expPool n l a ∧
          ¬ Even ((expCol n l a)[k - 1]'(by omega)))) →
      remCol ((expCol n l a).take k) =
        ((expCol n l a).take k).filter (fun z ↦ decide (z ∈ expPool n l a)) := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    intro hk hgood
    rcases Nat.eq_zero_or_pos k with rfl | hk0
    · simp
    · let y := (expCol n l a)[k - 1]'(by omega)
      have htake_k : (expCol n l a).take k = (expCol n l a).take (k - 1) ++ [y] := by
        have h := take_succ_eq_append (l := expCol n l a) (i := k - 1) (by omega)
        rwa [Nat.sub_add_cancel hk0] at h
      by_cases hyp : y ∈ expPool n l a
      · have hy_even : Even y := by
          by_contra hy_odd
          exact hgood hk0 ⟨hyp, hy_odd⟩
        obtain ⟨hp_pair, hy1, hx_odd, hx_pool⟩ :=
          exists_pair_mem_expPoolPairs_of_even_mem hyp hy_even
        have hx_T : y - 1 ∈ expCol n l a := (mem_expCol_iff ha).mpr (Or.inr hx_pool)
        obtain ⟨m, hm_lt, hm_eq⟩ := List.getElem_of_mem hx_T
        have hm_lt_pred : m < k - 1 := by
          by_contra hge
          rcases eq_or_lt_of_le (show k - 1 ≤ m by omega) with rfl | hlt
          · omega
          · have := (List.pairwise_iff_getElem.mp (pairwise_lt_expCol n l a))
              (k - 1) m (by omega) hm_lt hlt
            omega
        have hk2 : 2 ≤ k := by omega
        have hm_eq_k2 : m = k - 2 := by
          by_contra hne
          have hlt2 : m < k - 2 := by omega
          have h1 := (List.pairwise_iff_getElem.mp (pairwise_lt_expCol n l a))
            m (k - 2) hm_lt (by omega) hlt2
          have h2 := (List.pairwise_iff_getElem.mp (pairwise_lt_expCol n l a))
            (k - 2) (k - 1) (by omega) (by omega) (by omega)
          omega
        subst hm_eq_k2
        let x := (expCol n l a)[k - 2]'(by omega)
        have hxy : x + 1 = y := by dsimp only [x]; omega
        have hgood2 : ∀ h0 : 0 < k - 2,
            ¬ ((expCol n l a)[k - 2 - 1]'(by omega) ∈ expPool n l a ∧
              ¬ Even ((expCol n l a)[k - 2 - 1]'(by omega))) := by
          rintro h0 ⟨hmem3, hodd3⟩
          have hidx : k - 2 - 1 + 1 = k - 2 := by omega
          have hstep := getElem_succ_eq_add_one_of_odd_mem_expPool ha
            (m := k - 2 - 1) (by omega) hmem3 hodd3
          have hev_x : Even x := by
            simpa [x, hidx] using hstep.2.2
          exact hx_odd (hm_eq ▸ hev_x)
        have ih2 := ih (k - 2) (by omega) (by omega) hgood2
        have htake_k2 : (expCol n l a).take k = (expCol n l a).take (k - 2) ++ [x, y] := by
          have h1 := take_succ_eq_append (l := expCol n l a) (i := k - 2) (by omega)
          rw [show k - 2 + 1 = k - 1 by omega] at h1
          rw [htake_k, h1, List.append_assoc, List.singleton_append]
        have hlen_pref := length_take_expCol (n := n) (l := l) ha (m := k - 2) (by omega)
        have hrem_pref : remCol ((expCol n l a).take (k - 2)) =
            (expPool n l a).filter (fun z ↦ decide (z < x)) := by
          rw [ih2]
          exact filter_take_eq_filter_lt_of_pairwise (pairwise_lt_expCol n l a)
            (pairwise_lt_expPool n l a) (fun z hz ↦ (mem_expCol_iff ha).mpr (Or.inr hz))
            (by omega)
        have hbound := exp_pair_removal_bound ha hsym heven hp_pair
        rw [show y - 1 = x by omega] at hbound
        have hrem_lt : y < 2 * (((expCol n l a).take (k - 2)).length + 2) -
            (remCol ((expCol n l a).take (k - 2))).length - 1 := by
          rw [hrem_pref, hlen_pref]
          dsimp only [x] at hbound ⊢
          omega
        rw [htake_k2, remCol_append_pair,
          ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hy_even, hxy, hrem_lt⟩ hn)]
        rw [ih2, List.filter_append]
        have hxy_filt : [x, y].filter (fun z ↦ decide (z ∈ expPool n l a)) = [x, y] := by
          have hxp : x ∈ expPool n l a := by
            dsimp only [x]
            rw [hm_eq]
            exact hx_pool
          simp [hxp, hyp]
        rw [hxy_filt]
      · have hgood1 : ∀ h0 : 0 < k - 1,
            ¬ ((expCol n l a)[k - 1 - 1]'(by omega) ∈ expPool n l a ∧
              ¬ Even ((expCol n l a)[k - 1 - 1]'(by omega))) := by
          rintro h0 ⟨hmem2, hodd2⟩
          have hidx : k - 1 - 1 + 1 = k - 1 := by omega
          have hstep := getElem_succ_eq_add_one_of_odd_mem_expPool ha
            (m := k - 1 - 1) (by omega) hmem2 hodd2
          exact hyp (by simpa [y, hidx] using hstep.2.1)
        have ih1 := ih (k - 1) (by omega) (by omega) hgood1
        have hfilt_y : ((expCol n l a).take k).filter (fun z ↦ decide (z ∈ expPool n l a)) =
            ((expCol n l a).take (k - 1)).filter (fun z ↦ decide (z ∈ expPool n l a)) := by
          rw [htake_k, List.filter_append]
          simp [hyp]
        rw [hfilt_y]
        by_cases hy_even : Even y
        · rcases Nat.lt_or_ge k 2 with hk_lt2 | hk2
          · have hk1 : k = 1 := by omega
            subst hk1
            rw [htake_k]
            simp
          · let x := (expCol n l a)[k - 2]'(by omega)
            have htake_k2 : (expCol n l a).take k = (expCol n l a).take (k - 2) ++ [x, y] := by
              have h1 := take_succ_eq_append (l := expCol n l a) (i := k - 2) (by omega)
              rw [show k - 2 + 1 = k - 1 by omega] at h1
              rw [htake_k, h1, List.append_assoc, List.singleton_append]
            have htake_k1 : (expCol n l a).take (k - 1) =
                (expCol n l a).take (k - 2) ++ [x] := by
              have h1 := take_succ_eq_append (l := expCol n l a) (i := k - 2) (by omega)
              rwa [show k - 2 + 1 = k - 1 by omega] at h1
            by_cases hxy : x + 1 = y
            · have hx_not_P : x ∉ expPool n l a := by
                intro hxp
                have hx_odd : ¬ Even x := by
                  have h1 : Even (x + 1) := hxy ▸ hy_even
                  rwa [Nat.even_add_one] at h1
                have hy_swap : y ∈ expPool n l a := by
                  simpa [Nat.paritySwap_apply_odd hx_odd, hxy] using
                    mem_expPool_paritySwap_iff.mp hxp
                exact hyp hy_swap
              have hgood2 : ∀ h0 : 0 < k - 2,
                  ¬ ((expCol n l a)[k - 2 - 1]'(by omega) ∈ expPool n l a ∧
                    ¬ Even ((expCol n l a)[k - 2 - 1]'(by omega))) := by
                rintro h0 ⟨hmem3, hodd3⟩
                have hidx : k - 2 - 1 + 1 = k - 2 := by omega
                have hstep := getElem_succ_eq_add_one_of_odd_mem_expPool ha
                  (m := k - 2 - 1) (by omega) hmem3 hodd3
                exact hx_not_P (by simpa [x, hidx] using hstep.2.1)
              have ih2 := ih (k - 2) (by omega) (by omega) hgood2
              have hx_a : x ∈ a :=
                ((mem_expCol_iff ha).mp (List.getElem_mem (by omega))).resolve_right hx_not_P
              have hy_a : y ∈ a :=
                ((mem_expCol_iff ha).mp (List.getElem_mem (by omega))).resolve_right hyp
              have hbound :=
                non_expPool_pair_not_removed (n := n) (l := l) ha hsym hx_a hy_a hxy hy_even
              have hlen_pref :=
                length_take_expCol (n := n) (l := l) ha (m := k - 2) (by omega)
              have hrem_pref : remCol ((expCol n l a).take (k - 2)) =
                  (expPool n l a).filter (fun z ↦ decide (z < x)) := by
                rw [ih2]
                exact filter_take_eq_filter_lt_of_pairwise (pairwise_lt_expCol n l a)
                  (pairwise_lt_expPool n l a) (fun z hz ↦ (mem_expCol_iff ha).mpr (Or.inr hz))
                  (by omega)
              have hnot_rem : ¬ (Even y ∧ x + 1 = y ∧
                  y < 2 * (((expCol n l a).take (k - 2)).length + 2) -
                    (remCol ((expCol n l a).take (k - 2))).length - 1) := by
                rintro ⟨_, _, hlt⟩
                rw [hrem_pref, hlen_pref] at hlt
                dsimp only [x] at hbound hlt
                omega
              rw [htake_k2, remCol_append_pair,
                ite_eq_right_iff.mpr (fun h ↦ absurd h hnot_rem), ← htake_k1]
              exact ih1
            · rw [htake_k2, remCol_append_pair,
                ite_eq_right_iff.mpr (fun h ↦ absurd h.2.1 hxy), ← htake_k1]
              exact ih1
        · rw [htake_k, remCol_append_singleton_eq_of_odd hy_even]
          exact ih1

/-- **Removal subword of `expCol`**: for any admissible symplectic column `a`, `remCol (expCol n
l a) = expPool n l a`. -/
theorem remCol_expCol {n l t : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n t a)
    (hsym : IsSymplecticCol a) (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (heven : Even (l - t)) :
    remCol (expCol n l a) = expPool n l a := by
  have _ := hl
  have _ := ht
  set T := expCol n l a
  set P := expPool n l a
  have hgood : ∀ hk0 : 0 < T.length,
      ¬ (T[T.length - 1]'(by omega) ∈ P ∧ ¬ Even (T[T.length - 1]'(by omega))) := by
    rintro hk0 ⟨hmem, hodd⟩
    dsimp only [T] at hk0
    have hswap_P : T[T.length - 1] + 1 ∈ P := by
      simpa [Nat.paritySwap_apply_odd hodd] using mem_expPool_paritySwap_iff.mp hmem
    have hswap_T : T[T.length - 1] + 1 ∈ T := (mem_expCol_iff ha).mpr (Or.inr hswap_P)
    obtain ⟨i, hi, hi_eq⟩ := List.getElem_of_mem hswap_T
    dsimp only [T] at hi
    have hle : T[i] ≤ T[T.length - 1] := by
      rcases eq_or_lt_of_le (show i ≤ T.length - 1 by dsimp only [T]; omega) with rfl | hlt
      · exact le_rfl
      · exact ((List.pairwise_iff_getElem.mp (pairwise_lt_expCol n l a))
          i (T.length - 1) hi (Nat.sub_lt hk0 Nat.one_pos) hlt).le
    omega
  have hrem := remCol_take_expCol ha hsym heven T.length le_rfl hgood
  rw [List.take_length] at hrem
  rw [hrem]
  refine eq_of_pairwise_lt_of_mem_iff ((pairwise_lt_expCol n l a).filter _)
    (pairwise_lt_expPool n l a) fun z ↦ ?_
  simp only [List.mem_filter, decide_eq_true_eq]
  exact ⟨fun h ↦ h.2, fun hz ↦ ⟨(mem_expCol_iff ha).mpr (Or.inr hz), hz⟩⟩

/-- **Reduction of `expCol`**: `redCol (expCol n l a) = a` for every admissible symplectic
column `a`. -/
theorem redCol_expCol {n l t : ℕ} {a : List ℕ} (ha : IsStrictBoundedColumn n t a)
    (hsym : IsSymplecticCol a) (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (heven : Even (l - t)) :
    redCol (expCol n l a) = a := by
  rw [redCol_def, remCol_expCol ha hsym hl ht heven]
  refine eq_of_pairwise_lt_of_mem_iff ((pairwise_lt_expCol n l a).filter _) ha.2.1 fun z ↦ ?_
  simp only [List.mem_filter, decide_eq_true_eq, mem_expCol_iff ha]
  constructor
  · rintro ⟨hza | hzp, hnzp⟩
    · exact hza
    · exact absurd hzp hnzp
  · intro hza
    exact ⟨Or.inl hza, fun hzp ↦ disjoint_expPool n l a z ⟨hza, hzp⟩⟩

/-! ### 4. Inverse reduction map `exp`, equivalence `redSigmaEquiv`, and uniqueness -/

/-- Expand a single symplectic tableau `G : SymplecticTableau n (YoungDiagram.vertical t)` into
`BoundedSSYT (2 * n) (YoungDiagram.vertical l)`. -/
def expColTableau {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (heven : Even (l - t)) (G : SymplecticTableau n (YoungDiagram.vertical t)) :
    BoundedSSYT (2 * n) (YoungDiagram.vertical l) :=
  ofColList (isStrictBoundedColumn_expCol G.1.isStrictBoundedColumn_colList
    (BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2) hl ht heven)

/-- The 1-based column entries of `expColTableau hl ht heven G` equal `expCol n l G.1.colList`. -/
@[simp]
theorem colList_expColTableau {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (heven : Even (l - t)) (G : SymplecticTableau n (YoungDiagram.vertical t)) :
    (expColTableau hl ht heven G).colList = expCol n l G.1.colList := by
  simp [expColTableau]

/-- The removal subword of `expColTableau hl ht heven G` equals `expPool n l G.1.colList`. -/
theorem rem_expColTableau {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (heven : Even (l - t)) (G : SymplecticTableau n (YoungDiagram.vertical t)) :
    (expColTableau hl ht heven G).rem = expPool n l G.1.colList := by
  rw [BoundedSSYT.rem_def, colList_expColTableau]
  exact remCol_expCol G.1.isStrictBoundedColumn_colList
    (BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2) hl ht heven

/-- Reducing `expColTableau hl ht heven G` recovers `G.1.colList`. -/
theorem red_colList_expColTableau {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (heven : Even (l - t)) (G : SymplecticTableau n (YoungDiagram.vertical t)) :
    (expColTableau hl ht heven G).red.1.colList = G.1.colList := by
  rw [BoundedSSYT.colList_red, colList_expColTableau]
  exact redCol_expCol G.1.isStrictBoundedColumn_colList
    (BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2) hl ht heven

/-- **Expanding map `exp`**, inverting `TauCeti.BoundedSSYT.redSigma` on the disjoint union of
`SymplecticTableau n (YoungDiagram.vertical t)` over admissible `t`. -/
def exp {n l : ℕ} (hl : l ≤ 2 * n)
    (p : Σ t : {t : ℕ // t ≤ min l (2 * n - l) ∧ Even (l - t)},
      SymplecticTableau n (YoungDiagram.vertical t.1)) :
    BoundedSSYT (2 * n) (YoungDiagram.vertical l) :=
  expColTableau hl p.1.2.1 p.1.2.2 p.2

/-- Definitional expansion of `exp`. -/
theorem exp_def {n l : ℕ} (hl : l ≤ 2 * n)
    (p : Σ t : {t : ℕ // t ≤ min l (2 * n - l) ∧ Even (l - t)},
      SymplecticTableau n (YoungDiagram.vertical t.1)) :
    exp hl p = expColTableau hl p.1.2.1 p.1.2.2 p.2 := rfl

private theorem symplecticTableau_heq_of_colList {n t₁ t₂ : ℕ}
    {G₁ : SymplecticTableau n (YoungDiagram.vertical t₁)}
    {G₂ : SymplecticTableau n (YoungDiagram.vertical t₂)}
    (ht : t₁ = t₂) (hcol : G₁.1.colList = G₂.1.colList) : HEq G₁ G₂ := by
  subst ht
  refine heq_of_eq (Subtype.ext ?_)
  exact (boundedSSYTColEquiv n t₁).injective (Subtype.ext hcol)

/-- **Right inverse property**: `(exp hl p).redSigma = p`. -/
@[simp]
theorem redSigma_exp {n l : ℕ} (hl : l ≤ 2 * n)
    (p : Σ t : {t : ℕ // t ≤ min l (2 * n - l) ∧ Even (l - t)},
      SymplecticTableau n (YoungDiagram.vertical t.1)) :
    (exp hl p).redSigma = p := by
  rcases p with ⟨⟨t, ht, heven⟩, G⟩
  have hrem_len : (expColTableau hl ht heven G).rem.length = l - t := by
    rw [rem_expColTableau]
    exact length_expPool_eq G.1.isStrictBoundedColumn_colList
      (BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2) hl ht heven
  have hfst : l - (expColTableau hl ht heven G).rem.length = t := by
    have htl : t ≤ l := le_trans ht (min_le_left _ _)
    rw [hrem_len]
    omega
  refine Sigma.ext (Subtype.ext hfst) ?_
  exact symplecticTableau_heq_of_colList hfst (red_colList_expColTableau hl ht heven G)

/-- **Left inverse property**: `exp hl T.redSigma = T`. -/
@[simp]
theorem exp_redSigma {n l : ℕ} (hl : l ≤ 2 * n)
    (T : BoundedSSYT (2 * n) (YoungDiagram.vertical l)) :
    exp hl T.redSigma = T :=
  redSigma_injective (redSigma_exp hl T.redSigma)

/-- **Surjectivity of `TauCeti.BoundedSSYT.redSigma`** when `l ≤ 2 * n`. -/
theorem redSigma_surjective {n l : ℕ} (hl : l ≤ 2 * n) :
    Function.Surjective (BoundedSSYT.redSigma (n := n) (l := l)) :=
  fun p ↦ ⟨exp hl p, redSigma_exp hl p⟩

/-- **Bijectivity of `TauCeti.BoundedSSYT.redSigma`** when `l ≤ 2 * n`. -/
theorem redSigma_bijective {n l : ℕ} (hl : l ≤ 2 * n) :
    Function.Bijective (BoundedSSYT.redSigma (n := n) (l := l)) :=
  ⟨redSigma_injective, redSigma_surjective hl⟩

/-- **Quantum Littlewood-Richardson reduction bijection** `redSigmaEquiv` between single-column
semistandard tableaux `BoundedSSYT (2 * n) (YoungDiagram.vertical l)` and admissible
symplectic columns `SymplecticTableau n (YoungDiagram.vertical t)`. -/
def redSigmaEquiv {n l : ℕ} (hl : l ≤ 2 * n) :
    BoundedSSYT (2 * n) (YoungDiagram.vertical l) ≃
      Σ t : {t : ℕ // t ≤ min l (2 * n - l) ∧ Even (l - t)},
        SymplecticTableau n (YoungDiagram.vertical t.1) where
  toFun := BoundedSSYT.redSigma
  invFun := exp hl
  left_inv := exp_redSigma hl
  right_inv := redSigma_exp hl

/-- Componentwise surjectivity onto any fixed admissible target height `t` and symplectic
tableau `G : SymplecticTableau n (YoungDiagram.vertical t)`. -/
theorem red_t_surjective {n l t : ℕ} (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (heven : Even (l - t)) (G : SymplecticTableau n (YoungDiagram.vertical t)) :
    ∃ T : BoundedSSYT (2 * n) (YoungDiagram.vertical l),
      T.rem.length = l - t ∧ T.red.1.colList = G.1.colList :=
  ⟨expColTableau hl ht heven G, by
      rw [rem_expColTableau]
      exact length_expPool_eq G.1.isStrictBoundedColumn_colList
        (BoundedSSYT.isKingSymplectic_iff_isSymplecticCol.mp G.2) hl ht heven,
    red_colList_expColTableau hl ht heven G⟩

/-- **Uniqueness via `redCol_injOn`**: any strict bounded column `Tcol` of length `l` with
`redCol Tcol = a` must equal `expCol n l a`. -/
theorem eq_expCol_of_redCol_eq {n l t : ℕ} {Tcol a : List ℕ}
    (hT : IsStrictBoundedColumn n l Tcol) (ha : IsStrictBoundedColumn n t a)
    (hsym : IsSymplecticCol a) (hl : l ≤ 2 * n) (ht : t ≤ min l (2 * n - l))
    (heven : Even (l - t)) (hred : redCol Tcol = a) :
    Tcol = expCol n l a :=
  redCol_injOn hT (isStrictBoundedColumn_expCol ha hsym hl ht heven)
    (hred.trans (redCol_expCol ha hsym hl ht heven).symm)

end Papers.arxiv_2606_24840
