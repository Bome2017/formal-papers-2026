module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad F. Marashdeh, "A phase transition
   in the directional growth of lamplighter groups", arXiv:2607.21658 (v1),
   https://arxiv.org/abs/2607.21658v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_21658.Defs

import Mathlib.Data.Int.Interval

/-!
# Exact Word-Length Formula and Hull Decomposition for Lamplighter Groups

Establishes the exact word-length formula in `L_F = F ≀ ℤ` with respect to the standard
generating set `stdGenFinset F`:
`|x| = lampCount x + 2 * hullLength x - |cursor x|` and its equivalent form
`lampCount x + |cursor x| + 2 e_-(x) + 2 e_+(x)`, together with the hull-extension interior
decomposition separating forced endpoint lamps from interior lamps.

## Main declarations

* `Papers.arxiv_2607_21658.wordLength_lamplighter_eq`,
  `Papers.arxiv_2607_21658.coe_wordLength_lamplighter_eq`,
  `Papers.arxiv_2607_21658.wordLength_lamplighter_eq_add_ext`.
* `Papers.arxiv_2607_21658.lampCount_le_hullLength_add_one`.
* `Papers.arxiv_2607_21658.forcedEndCount`, `Papers.arxiv_2607_21658.interiorSites`,
  `Papers.arxiv_2607_21658.card_interiorSites`, `Papers.arxiv_2607_21658.interiorLampCount`,
  `Papers.arxiv_2607_21658.lampCount_eq_interiorLampCount_add_forcedEndCount`.

## Source correspondence

Corresponds to Section 2 (`\label{lem:length}`, lines 176–191) of `arXiv:2607.21658v1`.

## Formalization Notes

None.
-/

public section

open scoped Pointwise

namespace Papers.arxiv_2607_21658

/-! ### 1. Lower Bound Helpers: Tracking Cursor Trajectories Along Words -/

section LengthLowerBound

variable {F : Type*} [Group F]

private noncomputable def prefixCursor (w : List (Lamplighter F)) (k : ℕ) : ℤ :=
  cursor (w.take k).prod

private lemma prefixCursor_zero (w : List (Lamplighter F)) : prefixCursor w 0 = 0 := by
  simp [prefixCursor]

private lemma prefixCursor_length (w : List (Lamplighter F)) :
    prefixCursor w w.length = cursor w.prod := by
  simp [prefixCursor]

private lemma prod_take_succ {w : List (Lamplighter F)} {k : ℕ} (hk : k < w.length) :
    (w.take (k + 1)).prod = (w.take k).prod * w[k] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.prod_append,
    List.prod_cons, List.prod_nil, mul_one]

private lemma prefixCursor_succ (w : List (Lamplighter F)) {k : ℕ} (hk : k < w.length) :
    prefixCursor w (k + 1) = prefixCursor w k + cursor w[k] := by
  rw [prefixCursor, prod_take_succ hk, cursor_mul, prefixCursor]

private lemma mem_symmUnit_stdGenFinset_cases [Fintype F] {s : Lamplighter F}
    (hs : s ∈ Group.symmUnit (stdGenFinset F : Set (Lamplighter F))) :
    s = cursorShift ∨ s = cursorShift⁻¹ ∨ s = 1 ∨ ∃ c : F, c ≠ 1 ∧ s = lampGen c := by
  rcases Group.mem_symmUnit_iff.mp hs with hs' | hinv | rfl
  · rcases mem_stdGenFinset_iff.mp hs' with rfl | rfl | ⟨c, hc, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨c, hc, rfl⟩))
  · have hmem : s ∈ (stdGenFinset F : Set (Lamplighter F)) := by
      rw [← inv_stdGenFinset]
      exact Set.mem_inv.mpr hinv
    rcases mem_stdGenFinset_iff.mp hmem with rfl | rfl | ⟨c, hc, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr ⟨c, hc, rfl⟩))
  · exact Or.inr (Or.inr (Or.inl rfl))

private lemma exists_lampIndex_of_mem_lampSupport [Fintype F] {w : List (Lamplighter F)}
    (hw : ∀ s ∈ w, s ∈ Group.symmUnit (stdGenFinset F : Set (Lamplighter F)))
    {i : ℤ} :
    ∀ m ≤ w.length,
      ((w.take m).prod.left : Multiplicative ℤ → F) (Multiplicative.ofAdd i) ≠ 1 →
        ∃ k < m, prefixCursor w k = i ∧ ∃ c : F, c ≠ 1 ∧ w[k]? = some (lampGen c) := by
  intro m
  induction m with
  | zero =>
    intro _ hne
    simp at hne
  | succ m ih =>
    intro hm hne
    have hm_lt : m < w.length := hm
    by_cases hprev :
        ((w.take m).prod.left : Multiplicative ℤ → F) (Multiplicative.ofAdd i) ≠ 1
    · obtain ⟨k, hk, hcur, hc⟩ := ih hm_lt.le hprev
      exact ⟨k, Nat.lt_succ_of_lt hk, hcur, hc⟩
    · push Not at hprev
      have hprod := prod_take_succ hm_lt
      have hmul :
          (((w.take m).prod * w[m]).left : Multiplicative ℤ → F) (Multiplicative.ofAdd i) ≠ 1 := by
        rwa [← hprod]
      rw [RestrictedWreathProduct.mul_left_apply, hprev, one_mul] at hmul
      have hright_inv :
          (w.take m).prod.right⁻¹ • Multiplicative.ofAdd i =
            Multiplicative.ofAdd (i - prefixCursor w m) := by
        rw [smul_eq_mul, ← ofAdd_toAdd (w.take m).prod.right, ← cursor_def, ← ofAdd_neg,
          ← ofAdd_add]
        congr 1
        simp [prefixCursor, sub_eq_neg_add]
      rw [hright_inv] at hmul
      have hwm : w[m] ∈ Group.symmUnit (stdGenFinset F : Set (Lamplighter F)) :=
        hw _ (List.getElem_mem hm_lt)
      rcases mem_symmUnit_stdGenFinset_cases hwm with hm1 | hm2 | hm3 | ⟨c, hc, hmc⟩
      · exfalso; apply hmul; rw [hm1, cursorShift_left]; rfl
      · exfalso; apply hmul; rw [hm2]
        have : ((cursorShift (F := F))⁻¹).left = 1 := by
          rw [cursorShift_inv]; rfl
        rw [this]; rfl
      · exfalso; apply hmul; rw [hm3, SemidirectProduct.one_left]; rfl
      · rw [hmc, lampGen_left] at hmul
        have hpos : i - prefixCursor w m = 0 := by
          by_contra hne0
          apply hmul
          apply RestrictedBase.single_apply_of_ne
          intro heq
          apply hne0
          have := congrArg Multiplicative.toAdd heq
          simpa using this
        refine ⟨m, Nat.lt_succ_self m, by omega, c, hc, ?_⟩
        rw [List.getElem?_eq_getElem hm_lt, hmc]

private lemma lampCount_le_lampIndices_card [Fintype F] [DecidableEq (Lamplighter F)]
    {w : List (Lamplighter F)}
    (hw : ∀ s ∈ w, s ∈ Group.symmUnit (stdGenFinset F : Set (Lamplighter F))) :
    lampCount w.prod ≤
      ((Finset.range w.length).filter fun k ↦
        w[k]? ≠ some cursorShift ∧ w[k]? ≠ some cursorShift⁻¹ ∧ w[k]? ≠ some 1).card := by
  let lampIdx : Finset ℕ :=
    (Finset.range w.length).filter fun k ↦
      w[k]? ≠ some cursorShift ∧ w[k]? ≠ some cursorShift⁻¹ ∧ w[k]? ≠ some 1
  have hsub : lampSupport w.prod ⊆ lampIdx.image (prefixCursor w) := by
    intro i hi
    rw [mem_lampSupport_iff] at hi
    have hi' :
        ((w.take w.length).prod.left : Multiplicative ℤ → F) (Multiplicative.ofAdd i) ≠ 1 := by
      simpa using hi
    obtain ⟨k, hk, hcur, c, hc, hwc⟩ := exists_lampIndex_of_mem_lampSupport hw w.length le_rfl hi'
    refine Finset.mem_image.mpr ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, ?_⟩, hcur⟩
    rw [hwc]
    refine ⟨?_, ?_, ?_⟩ <;> intro heq <;> rw [Option.some.injEq] at heq
    · have := congrArg cursor heq; simp at this
    · have := congrArg cursor heq
      rw [cursor_lampGen, cursor_inv, cursor_cursorShift] at this; omega
    · exact hc (lampGen_injective (heq.trans lampGen_one.symm))
  calc
    lampCount w.prod = (lampSupport w.prod).card := lampCount_def _
    _ ≤ (lampIdx.image (prefixCursor w)).card := Finset.card_le_card hsub
    _ ≤ lampIdx.card := Finset.card_image_le

private lemma natAbs_prefixCursor_sub_le [Fintype F] [DecidableEq (Lamplighter F)]
    {w : List (Lamplighter F)}
    (hw : ∀ s ∈ w, s ∈ Group.symmUnit (stdGenFinset F : Set (Lamplighter F)))
    {m₁ m₂ : ℕ} (h12 : m₁ ≤ m₂) (h2len : m₂ ≤ w.length) :
    (prefixCursor w m₂ - prefixCursor w m₁).natAbs ≤
      ((Finset.Ico m₁ m₂).filter fun k ↦
        w[k]? = some cursorShift ∨ w[k]? = some cursorShift⁻¹).card := by
  induction m₂ with
  | zero =>
    have hm1 : m₁ = 0 := by omega
    subst hm1; simp
  | succ m₂ ih =>
    rcases eq_or_lt_of_le h12 with rfl | hlt
    · simp
    · have hm12 : m₁ ≤ m₂ := Nat.lt_succ_iff.mp hlt
      have hm2_lt : m₂ < w.length := h2len
      have ih' := ih hm12 hm2_lt.le
      have hcur : prefixCursor w (m₂ + 1) = prefixCursor w m₂ + cursor w[m₂] :=
        prefixCursor_succ w hm2_lt
      have hIco : Finset.Ico m₁ (m₂ + 1) = insert m₂ (Finset.Ico m₁ m₂) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      have hm2_notMem : m₂ ∉ Finset.Ico m₁ m₂ := by simp
      have hwm := hw _ (List.getElem_mem hm2_lt)
      have hsub_step : (Finset.Ico m₁ m₂).filter (fun k ↦
            w[k]? = some cursorShift ∨ w[k]? = some cursorShift⁻¹) ⊆
          (Finset.Ico m₁ (m₂ + 1)).filter (fun k ↦
            w[k]? = some cursorShift ∨ w[k]? = some cursorShift⁻¹) := fun k hk ↦ by
        rw [Finset.mem_filter, Finset.mem_Ico] at hk ⊢
        exact ⟨⟨hk.1.1, Nat.lt_succ_of_lt hk.1.2⟩, hk.2⟩
      rcases mem_symmUnit_stdGenFinset_cases hwm with hm1 | hm2 | hm3 | ⟨_, _, hmc⟩
      · have hcond : w[m₂]? = some (cursorShift (F := F)) ∨
            w[m₂]? = some (cursorShift (F := F))⁻¹ :=
          Or.inl (by rw [List.getElem?_eq_getElem hm2_lt, hm1])
        have hfilt : (Finset.Ico m₁ (m₂ + 1)).filter
            (fun k ↦ w[k]? = some cursorShift ∨ w[k]? = some cursorShift⁻¹) =
            insert m₂ ((Finset.Ico m₁ m₂).filter
              (fun k ↦ w[k]? = some cursorShift ∨ w[k]? = some cursorShift⁻¹)) := by
          rw [hIco, Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
        rw [hfilt, Finset.card_insert_of_notMem (fun h ↦ hm2_notMem (Finset.mem_filter.mp h).1),
          hcur, hm1, cursor_cursorShift]; omega
      · have hcond : w[m₂]? = some (cursorShift (F := F)) ∨
            w[m₂]? = some (cursorShift (F := F))⁻¹ :=
          Or.inr (by rw [List.getElem?_eq_getElem hm2_lt, hm2])
        have hfilt : (Finset.Ico m₁ (m₂ + 1)).filter
            (fun k ↦ w[k]? = some cursorShift ∨ w[k]? = some cursorShift⁻¹) =
            insert m₂ ((Finset.Ico m₁ m₂).filter
              (fun k ↦ w[k]? = some cursorShift ∨ w[k]? = some cursorShift⁻¹)) := by
          rw [hIco, Finset.filter_insert, ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
        rw [hfilt, Finset.card_insert_of_notMem (fun h ↦ hm2_notMem (Finset.mem_filter.mp h).1),
          hcur, hm2, cursor_inv, cursor_cursorShift]; omega
      · rw [hcur, hm3, cursor_one, add_zero]
        exact ih'.trans (Finset.card_le_card hsub_step)
      · rw [hcur, hmc, cursor_lampGen, add_zero]
        exact ih'.trans (Finset.card_le_card hsub_step)

private lemma exists_prefixCursor_eq_of_mem_hullFinset [Fintype F] {w : List (Lamplighter F)}
    (hw : ∀ s ∈ w, s ∈ Group.symmUnit (stdGenFinset F : Set (Lamplighter F)))
    {z : ℤ} (hz : z ∈ hullFinset w.prod) :
    ∃ k ≤ w.length, prefixCursor w k = z := by
  rw [hullFinset_def, Finset.mem_insert, Finset.mem_insert] at hz
  rcases hz with rfl | rfl | hsupp
  · exact ⟨0, Nat.zero_le _, prefixCursor_zero w⟩
  · exact ⟨w.length, le_rfl, prefixCursor_length w⟩
  · rw [mem_lampSupport_iff] at hsupp
    have hsupp' :
        ((w.take w.length).prod.left : Multiplicative ℤ → F) (Multiplicative.ofAdd z) ≠ 1 := by
      simpa using hsupp
    obtain ⟨k, hk, hcur, _⟩ := exists_lampIndex_of_mem_lampSupport hw w.length le_rfl hsupp'
    exact ⟨k, hk.le, hcur⟩

private lemma split_moveCount [DecidableEq (Lamplighter F)] (w : List (Lamplighter F))
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (h2len : k₂ ≤ w.length) :
    ((Finset.Ico 0 k₁).filter fun k ↦
        w[k]? = some cursorShift ∨ w[k]? = some cursorShift⁻¹).card +
      ((Finset.Ico k₁ k₂).filter fun k ↦
        w[k]? = some cursorShift ∨ w[k]? = some cursorShift⁻¹).card +
      ((Finset.Ico k₂ w.length).filter fun k ↦
        w[k]? = some cursorShift ∨ w[k]? = some cursorShift⁻¹).card =
      ((Finset.range w.length).filter fun k ↦
        w[k]? = some cursorShift ∨ w[k]? = some cursorShift⁻¹).card := by
  let P : ℕ → Prop := fun k ↦ w[k]? = some cursorShift ∨ w[k]? = some cursorShift⁻¹
  classical
  have hd1 : Disjoint ((Finset.Ico 0 k₁).filter P) ((Finset.Ico k₁ k₂).filter P) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk1).1).2
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk2).1).1; omega
  have hu1 : (Finset.Ico 0 k₁).filter P ∪ (Finset.Ico k₁ k₂).filter P =
      (Finset.Ico 0 k₂).filter P := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico]
    by_cases hP : P k
    · simp only [hP, and_true]; omega
    · simp [hP]
  have hd2 : Disjoint ((Finset.Ico 0 k₂).filter P) ((Finset.Ico k₂ w.length).filter P) := by
    rw [Finset.disjoint_left]; intro k hk1 hk2
    have h1 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk1).1).2
    have h2 := (Finset.mem_Ico.mp (Finset.mem_filter.mp hk2).1).1; omega
  have hu2 : (Finset.Ico 0 k₂).filter P ∪ (Finset.Ico k₂ w.length).filter P =
      (Finset.range w.length).filter P := by
    ext k; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ico, Finset.mem_range]
    by_cases hP : P k
    · simp only [hP, and_true]; omega
    · simp [hP]
  rw [← Finset.card_union_of_disjoint hd1, hu1, ← Finset.card_union_of_disjoint hd2, hu2]

private lemma moveIdx_lower [Fintype F] [DecidableEq (Lamplighter F)] {w : List (Lamplighter F)}
    (hw : ∀ s ∈ w, s ∈ Group.symmUnit (stdGenFinset F : Set (Lamplighter F)))
    {k₁ k₂ : ℕ} (h12 : k₁ ≤ k₂) (h2len : k₂ ≤ w.length) :
    (prefixCursor w k₁ - 0).natAbs + (prefixCursor w k₂ - prefixCursor w k₁).natAbs +
        (cursor w.prod - prefixCursor w k₂).natAbs ≤
      ((Finset.range w.length).filter fun k ↦
        w[k]? = some cursorShift ∨ w[k]? = some cursorShift⁻¹).card := by
  have h1 := natAbs_prefixCursor_sub_le hw (Nat.zero_le k₁) (h12.trans h2len)
  have h2 := natAbs_prefixCursor_sub_le hw h12 h2len
  have h3 := natAbs_prefixCursor_sub_le hw h2len le_rfl
  rw [prefixCursor_zero] at h1
  rw [prefixCursor_length] at h3
  rw [← split_moveCount w h12 h2len]
  omega

private lemma wordLength_lower_of_nonneg [Fintype F] {x : Lamplighter F} (hx : 0 ≤ cursor x) :
    lampCount x + 2 * hullLength x - (cursor x).natAbs ≤
      Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x := by
  classical
  have hmem := Group.mem_symmUnit_pow_wordLength (closure_stdGenFinset_eq_top (F := F)) x
  obtain ⟨w, hw, hlen⟩ := Monoid.mem_pow_iff_exists_isWordOver.mp hmem
  rcases hw with ⟨hw_mem, rfl⟩
  let lampIdx : Finset ℕ := (Finset.range w.length).filter fun k ↦
    w[k]? ≠ some cursorShift ∧ w[k]? ≠ some cursorShift⁻¹ ∧ w[k]? ≠ some 1
  let moveIdx : Finset ℕ := (Finset.range w.length).filter fun k ↦
    w[k]? = some cursorShift ∨ w[k]? = some cursorShift⁻¹
  have hdisj : Disjoint lampIdx moveIdx := by
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [lampIdx, moveIdx, Finset.mem_filter] at hk1 hk2
    tauto
  have hunion_sub : lampIdx ∪ moveIdx ⊆ Finset.range w.length := fun k hk ↦
    (Finset.mem_union.mp hk).elim (fun h ↦ (Finset.mem_filter.mp h).1)
      (fun h ↦ (Finset.mem_filter.mp h).1)
  have hcard_sum : lampIdx.card + moveIdx.card ≤ w.length := by
    rw [← Finset.card_union_of_disjoint hdisj]
    exact (Finset.card_le_card hunion_sub).trans_eq (Finset.card_range w.length)
  have h_lamp : lampCount w.prod ≤ lampIdx.card := lampCount_le_lampIndices_card hw_mem
  obtain ⟨kA, hkA_len, hkA_cur⟩ :=
    exists_prefixCursor_eq_of_mem_hullFinset hw_mem (hullLeft_mem_hullFinset w.prod)
  obtain ⟨kB, hkB_len, hkB_cur⟩ :=
    exists_prefixCursor_eq_of_mem_hullFinset hw_mem (hullRight_mem_hullFinset w.prod)
  have ha0 : hullLeft w.prod ≤ 0 := hullLeft_le_zero w.prod
  have hjb : cursor w.prod ≤ hullRight w.prod := cursor_le_hullRight w.prod
  have hL : (hullLength w.prod : ℤ) = hullRight w.prod - hullLeft w.prod := coe_hullLength _
  have hle_cur : (cursor w.prod).natAbs ≤ 2 * hullLength w.prod := by
    have := cursor_natAbs_le_hullLength w.prod
    omega
  have h_move : 2 * hullLength w.prod - (cursor w.prod).natAbs ≤ moveIdx.card := by
    rcases le_total kA kB with hAB | hBA
    · have hm := moveIdx_lower hw_mem hAB hkB_len
      change _ ≤ moveIdx.card at hm
      rw [hkA_cur, hkB_cur] at hm
      zify at hm ⊢
      rw [Int.natCast_sub hle_cur, Int.natCast_natAbs, abs_of_nonneg hx]
      have h1 : |hullLeft w.prod - 0| = -hullLeft w.prod := by
        rw [sub_zero, abs_of_nonpos ha0]
      have h2 : |hullRight w.prod - hullLeft w.prod| = hullRight w.prod - hullLeft w.prod :=
        abs_of_nonneg (by omega)
      have h3 : |cursor w.prod - hullRight w.prod| = hullRight w.prod - cursor w.prod :=
        (abs_of_nonpos (sub_nonpos.mpr hjb)).trans (neg_sub _ _)
      rw [h1, h2, h3] at hm
      omega
    · have hm := moveIdx_lower hw_mem hBA hkA_len
      change _ ≤ moveIdx.card at hm
      rw [hkB_cur, hkA_cur] at hm
      zify at hm ⊢
      rw [Int.natCast_sub hle_cur, Int.natCast_natAbs, abs_of_nonneg hx]
      have hb0 : 0 ≤ hullRight w.prod := zero_le_hullRight w.prod
      have hja : hullLeft w.prod ≤ cursor w.prod := hullLeft_le_cursor w.prod
      have h1 : |hullRight w.prod - 0| = hullRight w.prod := by
        rw [sub_zero, abs_of_nonneg hb0]
      have h2 : |hullLeft w.prod - hullRight w.prod| = hullRight w.prod - hullLeft w.prod :=
        (abs_of_nonpos (by omega)).trans (neg_sub _ _)
      have h3 : |cursor w.prod - hullLeft w.prod| = cursor w.prod - hullLeft w.prod :=
        abs_of_nonneg (sub_nonneg.mpr hja)
      rw [h1, h2, h3] at hm
      omega
  rw [← hlen]
  omega

end LengthLowerBound

/-! ### 2. Upper Bound Helpers: Explicit Geodesic Walk Construction -/

section LengthUpperBound

variable {F : Type*} [Group F]

private noncomputable def walkProd (a : ℤ) : ℕ → (ℤ → F) → Lamplighter F
  | 0, f => lampGen (f a)
  | N + 1, f => lampGen (f a) * cursorShift * walkProd (a + 1) N f

private lemma walkProd_right (a : ℤ) (N : ℕ) (f : ℤ → F) :
    (walkProd a N f).right = Multiplicative.ofAdd (N : ℤ) := by
  induction N generalizing a with
  | zero => simp [walkProd]
  | succ N ih =>
    rw [walkProd, SemidirectProduct.mul_right, SemidirectProduct.mul_right,
      lampGen_right, cursorShift_right, ih (a + 1), one_mul, ← ofAdd_add]
    congr 1
    omega

private lemma walkProd_left_apply (a : ℤ) (N : ℕ) (f : ℤ → F) (i : ℤ) :
    ((walkProd a N f).left : Multiplicative ℤ → F) (Multiplicative.ofAdd i) =
      if 0 ≤ i ∧ i ≤ (N : ℤ) then f (a + i) else 1 := by
  induction N generalizing a i with
  | zero =>
    rw [walkProd, lampGen_left]
    by_cases hi : i = 0
    · subst hi
      simp [RestrictedBase.single_apply_self]
    · have hne : Multiplicative.ofAdd i ≠ (1 : Multiplicative ℤ) := by
        intro h
        exact hi (by simpa using congrArg Multiplicative.toAdd h)
      have hcond : ¬ (0 ≤ i ∧ i ≤ ((0 : ℕ) : ℤ)) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond), RestrictedBase.single_apply_of_ne hne]
  | succ N ih =>
    rw [walkProd, mul_assoc, RestrictedWreathProduct.mul_left_apply, lampGen_left, lampGen_right,
      inv_one, one_smul]
    have hmul :
        ((cursorShift * walkProd (a + 1) N f).left : Multiplicative ℤ → F)
            (Multiplicative.ofAdd i) =
          ((walkProd (a + 1) N f).left : Multiplicative ℤ → F) (Multiplicative.ofAdd (i - 1)) := by
      rw [RestrictedWreathProduct.mul_left_apply, cursorShift_left]
      have h1 : ((1 : RestrictedBase F (Multiplicative ℤ)) : Multiplicative ℤ → F)
          (Multiplicative.ofAdd i) = 1 := rfl
      rw [h1, one_mul, cursorShift_right, smul_eq_mul, ← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]
    rw [hmul, ih (a + 1) (i - 1)]
    by_cases hi : i = 0
    · subst hi
      have hcond1 : ¬ (0 ≤ (0 - 1 : ℤ) ∧ (0 - 1 : ℤ) ≤ (N : ℤ)) := by omega
      have hcond2 : 0 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ ((N + 1 : ℕ) : ℤ) := by omega
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hcond1),
        ite_eq_left_iff.mpr (fun h ↦ absurd hcond2 h)]
      simp [RestrictedBase.single_apply_self]
    · have hne : Multiplicative.ofAdd i ≠ (1 : Multiplicative ℤ) := by
        intro h
        exact hi (by simpa using congrArg Multiplicative.toAdd h)
      rw [RestrictedBase.single_apply_of_ne hne, one_mul]
      by_cases hrange : 0 ≤ i ∧ i ≤ ((N + 1 : ℕ) : ℤ)
      · have hrange' : 0 ≤ i - 1 ∧ i - 1 ≤ (N : ℤ) := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hrange' h),
          ite_eq_left_iff.mpr (fun h ↦ absurd hrange h)]
        congr 1
        omega
      · have hrange' : ¬ (0 ≤ i - 1 ∧ i - 1 ≤ (N : ℤ)) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hrange'),
          ite_eq_right_iff.mpr (fun h ↦ absurd h hrange)]

private lemma mem_symmUnit_pow_of_pow {A : Set (Lamplighter F)} {s : Lamplighter F}
    (hs : s ∈ Group.symmUnit A) (k : ℕ) : s ^ k ∈ Group.symmUnit A ^ k := by
  induction k with
  | zero => simp [pow_zero]
  | succ k ih =>
    rw [pow_succ]
    exact Set.mul_mem_mul ih hs

private lemma wordLength_cursorShift_zpow_le [Fintype F] (z : ℤ) :
    Group.wordLength (stdGenFinset F : Set (Lamplighter F)) (cursorShift ^ z) ≤ z.natAbs := by
  by_cases hz : 0 ≤ z
  · have hz_eq : z = (z.toNat : ℤ) := (Int.toNat_of_nonneg hz).symm
    have hpow : (cursorShift (F := F)) ^ z = cursorShift ^ z.toNat := by
      conv_lhs => rw [hz_eq, zpow_natCast]
    rw [hpow]
    have hmem : cursorShift (F := F) ∈ Group.symmUnit (stdGenFinset F : Set (Lamplighter F)) :=
      Group.subset_symmUnit _ cursorShift_mem_stdGenFinset
    have hle := Group.wordLength_le_of_mem_symmUnit_pow (mem_symmUnit_pow_of_pow hmem z.toNat)
    omega
  · have hz_eq : z = -((-z).toNat : ℤ) := by omega
    have hpow : (cursorShift (F := F)) ^ z = (cursorShift⁻¹) ^ (-z).toNat := by
      conv_lhs => rw [hz_eq, zpow_neg, zpow_natCast, ← inv_pow]
    rw [hpow]
    have hmem :
        (cursorShift (F := F))⁻¹ ∈ Group.symmUnit (stdGenFinset F : Set (Lamplighter F)) :=
      Group.subset_symmUnit _ cursorShift_inv_mem_stdGenFinset
    have hle := Group.wordLength_le_of_mem_symmUnit_pow (mem_symmUnit_pow_of_pow hmem (-z).toNat)
    omega

private lemma wordLength_lampGen_le [Fintype F] [DecidableEq F] (c : F) :
    Group.wordLength (stdGenFinset F : Set (Lamplighter F)) (lampGen c) ≤
      if c = 1 then 0 else 1 := by
  by_cases hc : c = 1
  · subst hc
    simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hc)]
    exact Group.wordLength_le_one_of_mem (lampGen_mem_stdGenFinset hc)

private lemma wordLength_walkProd_le [Fintype F] [DecidableEq F] (a : ℤ) (N : ℕ) (f : ℤ → F) :
    Group.wordLength (stdGenFinset F : Set (Lamplighter F)) (walkProd a N f) ≤
      N + ∑ k ∈ Finset.range (N + 1), if f (a + k) = 1 then 0 else 1 := by
  induction N generalizing a with
  | zero =>
    simpa [walkProd] using wordLength_lampGen_le (f a)
  | succ N ih =>
    rw [walkProd]
    have h1 := Group.wordLength_mul_le (closure_stdGenFinset_eq_top (F := F))
      (lampGen (f a) * cursorShift) (walkProd (a + 1) N f)
    have h2 := Group.wordLength_mul_le (closure_stdGenFinset_eq_top (F := F))
      (lampGen (f a)) cursorShift
    have hlamp := wordLength_lampGen_le (f a)
    have hcur :
        Group.wordLength (stdGenFinset F : Set (Lamplighter F)) (cursorShift (F := F)) ≤ 1 :=
      Group.wordLength_le_one_of_mem cursorShift_mem_stdGenFinset
    have ih' := ih (a + 1)
    have hsum :
        (∑ k ∈ Finset.range (N + 1 + 1), if f (a + k) = 1 then 0 else 1) =
          (if f a = 1 then 0 else 1) +
            ∑ k ∈ Finset.range (N + 1), if f ((a + 1) + k) = 1 then 0 else 1 := by
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, add_zero, Nat.cast_add, Nat.cast_one]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring_nf
    omega

private lemma cursor_cursorShift_zpow (z : ℤ) :
    cursor ((cursorShift (F := F)) ^ z) = z := by
  rw [cursor_def, cursorShift_zpow]
  simp

private lemma mul_cursorShift_zpow_left_apply (u : Lamplighter F) (z : ℤ) (m : Multiplicative ℤ) :
    ((u * cursorShift ^ z).left : Multiplicative ℤ → F) m = (u.left : Multiplicative ℤ → F) m := by
  rw [RestrictedWreathProduct.mul_left_apply, cursorShift_zpow]
  have h1 : ((SemidirectProduct.inr (Multiplicative.ofAdd z) : Lamplighter F).left :
      Multiplicative ℤ → F) (u.right⁻¹ • m) = 1 := rfl
  rw [h1, mul_one]

private lemma cursorShift_zpow_mul_left_apply (z : ℤ) (u : Lamplighter F) (i : ℤ) :
    ((cursorShift ^ z * u).left : Multiplicative ℤ → F) (Multiplicative.ofAdd i) =
      (u.left : Multiplicative ℤ → F) (Multiplicative.ofAdd (i - z)) := by
  rw [RestrictedWreathProduct.mul_left_apply, cursorShift_zpow]
  have h1 : ((SemidirectProduct.inr (Multiplicative.ofAdd z) : Lamplighter F).left :
      Multiplicative ℤ → F) (Multiplicative.ofAdd i) = 1 := rfl
  have h2 : (SemidirectProduct.inr (Multiplicative.ofAdd z) : Lamplighter F).right⁻¹ •
      Multiplicative.ofAdd i = Multiplicative.ofAdd (i - z) := by
    change (Multiplicative.ofAdd z)⁻¹ * Multiplicative.ofAdd i = _
    rw [← ofAdd_neg, ← ofAdd_add, neg_add_eq_sub]
  rw [h1, one_mul, h2]

private lemma wordLength_upper_of_nonneg [Fintype F] {x : Lamplighter F} (hx : 0 ≤ cursor x) :
    Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x ≤
      lampCount x + 2 * hullLength x - (cursor x).natAbs := by
  classical
  let a : ℤ := hullLeft x
  let b : ℤ := hullRight x
  let N : ℕ := hullLength x
  let f : ℤ → F := fun i ↦ (x.left : Multiplicative ℤ → F) (Multiplicative.ofAdd i)
  have hN : (N : ℤ) = b - a := coe_hullLength x
  let u : Lamplighter F := cursorShift ^ a * walkProd a N f * cursorShift ^ (cursor x - b)
  have hu_eq : u = x := by
    apply SemidirectProduct.ext
    · refine RestrictedBase.ext fun m ↦ ?_
      have hm : m = Multiplicative.ofAdd (Multiplicative.toAdd m) := (ofAdd_toAdd m).symm
      rw [hm]
      set i := Multiplicative.toAdd m
      change ((cursorShift ^ a * walkProd a N f * cursorShift ^ (cursor x - b)).left :
          Multiplicative ℤ → F) (Multiplicative.ofAdd i) = f i
      rw [mul_cursorShift_zpow_left_apply, cursorShift_zpow_mul_left_apply, walkProd_left_apply]
      by_cases hi : a ≤ i ∧ i ≤ b
      · have hi' : 0 ≤ i - a ∧ i - a ≤ (N : ℤ) := by omega
        rw [ite_eq_left_iff.mpr (fun h ↦ absurd hi' h), add_sub_cancel]
      · have hi' : ¬ (0 ≤ i - a ∧ i - a ≤ (N : ℤ)) := by omega
        rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hi')]
        by_contra hne
        have hmem : i ∈ lampSupport x := mem_lampSupport_iff.mpr (Ne.symm hne)
        exact hi (mem_Icc_hull_of_mem_lampSupport hmem)
    · have hcur_u : cursor u = cursor x := by
        simp only [u, cursor_mul, cursor_cursorShift_zpow]
        have hc2 : cursor (walkProd a N f) = (N : ℤ) := by
          rw [cursor_def, walkProd_right]
          simp
        rw [hc2]
        omega
      have heq : Multiplicative.toAdd u.right = Multiplicative.toAdd x.right := by
        simpa [cursor_def] using hcur_u
      exact Multiplicative.toAdd.injective heq
  have hsum_lamp :
      (∑ k ∈ Finset.range (N + 1), if f (a + (k : ℤ)) = 1 then 0 else 1) = lampCount x := by
    have hfilt :
        (∑ k ∈ Finset.range (N + 1), if f (a + (k : ℤ)) = 1 then 0 else 1) =
          (Finset.filter (fun k : ℕ ↦ f (a + (k : ℤ)) ≠ 1) (Finset.range (N + 1))).card := by
      rw [Finset.card_filter]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      split_ifs with h1 h2 <;> simp_all
    rw [hfilt, lampCount_def]
    refine Finset.card_bij (fun k _ ↦ a + (k : ℤ)) ?_ ?_ ?_
    · intro k hk
      rw [Finset.mem_filter, Finset.mem_range] at hk
      exact mem_lampSupport_iff.mpr hk.2
    · intro k₁ _ k₂ _ heq
      omega
    · intro i hi
      have hmem := mem_Icc_hull_of_mem_lampSupport hi
      have hi' : f i ≠ 1 := mem_lampSupport_iff.mp hi
      refine ⟨(i - a).toNat, ?_, by omega⟩
      rw [Finset.mem_filter, Finset.mem_range]
      refine ⟨by omega, ?_⟩
      rwa [show a + ((i - a).toNat : ℤ) = i by omega]
  have hlen1 := wordLength_cursorShift_zpow_le (F := F) a
  have hlen2 := wordLength_walkProd_le a N f
  have hlen3 := wordLength_cursorShift_zpow_le (F := F) (cursor x - b)
  have hmul1 := Group.wordLength_mul_le (closure_stdGenFinset_eq_top (F := F))
    (cursorShift ^ a * walkProd a N f) (cursorShift ^ (cursor x - b))
  have hmul2 := Group.wordLength_mul_le (closure_stdGenFinset_eq_top (F := F))
    (cursorShift ^ a) (walkProd a N f)
  have hu_le :
      Group.wordLength (stdGenFinset F : Set (Lamplighter F)) u ≤
        a.natAbs + (N + lampCount x) + (cursor x - b).natAbs := by
    dsimp only [u]
    omega
  rw [hu_eq] at hu_le
  have ha0 : a ≤ 0 := hullLeft_le_zero x
  have hjb : cursor x ≤ b := cursor_le_hullRight x
  have hcur_le : (cursor x).natAbs ≤ 2 * N := by
    have := cursor_natAbs_le_hullLength x
    omega
  have hstep : a.natAbs + N + (cursor x - b).natAbs = 2 * N - (cursor x).natAbs := by
    zify
    rw [Int.natCast_sub hcur_le, Int.natCast_natAbs]
    have h1 : |a| = -a := abs_of_nonpos ha0
    have h2 : |cursor x - b| = b - cursor x :=
      (abs_of_nonpos (sub_nonpos.mpr hjb)).trans (neg_sub _ _)
    have h3 : |cursor x| = cursor x := abs_of_nonneg hx
    push_cast
    simp only [h1, h2, h3, hN]
    ring
  omega

end LengthUpperBound

/-! ### 3. Exact Word-Length Formula -/

section ExactLengthFormula

/-- **Exact word-length formula** in `L_F = F ≀ ℤ`:
`|x| = lampCount x + 2 * hullLength x - |cursor x|`. -/
theorem wordLength_lamplighter_eq {F : Type*} [Group F] [Fintype F] (x : Lamplighter F) :
    Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x =
      lampCount x + 2 * hullLength x - (cursor x).natAbs := by
  rcases le_total 0 (cursor x) with hx | hx
  · exact le_antisymm (wordLength_upper_of_nonneg hx) (wordLength_lower_of_nonneg hx)
  · have hy : 0 ≤ cursor (flipAut F x) := by
      rw [cursor_flipAut]
      omega
    have hflip := le_antisymm (wordLength_upper_of_nonneg hy) (wordLength_lower_of_nonneg hy)
    simpa [wordLength_flipAut, lampCount_flipAut, hullLength_flipAut, cursor_flipAut] using hflip

/-- Integer-cast form of `wordLength_lamplighter_eq`. -/
theorem coe_wordLength_lamplighter_eq {F : Type*} [Group F] [Fintype F] (x : Lamplighter F) :
    (Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x : ℤ) =
      (lampCount x : ℤ) + 2 * (hullLength x : ℤ) - |cursor x| := by
  rw [wordLength_lamplighter_eq]
  have hle : (cursor x).natAbs ≤ lampCount x + 2 * hullLength x := by
    have := cursor_natAbs_le_hullLength x
    omega
  rw [Int.natCast_sub hle, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Int.natCast_natAbs]

/-- Extension form of the exact word-length formula:
`|x| = lampCount x + |cursor x| + 2 e_-(x) + 2 e_+(x)`. -/
theorem wordLength_lamplighter_eq_add_ext {F : Type*} [Group F] [Fintype F] (x : Lamplighter F) :
    Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x =
      lampCount x + (cursor x).natAbs + 2 * leftExt x + 2 * rightExt x := by
  rw [wordLength_lamplighter_eq, hullLength_eq_abs_add_ext]
  omega

end ExactLengthFormula

/-! ### 4. Hull Decomposition and Interior Lamp Count -/

section HullDecomposition

/-- Every nontrivial lamp lies inside `[hullLeft x, hullRight x]`, so
`lampCount x ≤ hullLength x + 1`. -/
theorem lampCount_le_hullLength_add_one {F : Type*} [Group F] (x : Lamplighter F) :
    lampCount x ≤ hullLength x + 1 := by
  have hsub : lampSupport x ⊆ Finset.Icc (hullLeft x) (hullRight x) := by
    intro i hi
    exact Finset.mem_Icc.mpr (mem_Icc_hull_of_mem_lampSupport hi)
  have hcard : (Finset.Icc (hullLeft x) (hullRight x)).card = hullLength x + 1 := by
    rw [Int.card_Icc]
    have hL := coe_hullLength x
    omega
  calc
    lampCount x = (lampSupport x).card := lampCount_def x
    _ ≤ (Finset.Icc (hullLeft x) (hullRight x)).card := Finset.card_le_card hsub
    _ = hullLength x + 1 := hcard

/-- Number of forced nontrivial endpoint lamps `f = 1_{e_- > 0} + 1_{e_+ > 0} ∈ {0, 1, 2}`. -/
def forcedEndCount (eMinus ePlus : ℕ) : ℕ :=
  (if 0 < eMinus then 1 else 0) + (if 0 < ePlus then 1 else 0)

/-- Definitional unfolding of `forcedEndCount`. -/
theorem forcedEndCount_def :
    forcedEndCount = fun eMinus ePlus ↦
      (if 0 < eMinus then 1 else 0) + (if 0 < ePlus then 1 else 0) := by rfl

/-- Evaluation of `forcedEndCount`. -/
@[simp]
theorem forcedEndCount_apply (eMinus ePlus : ℕ) :
    forcedEndCount eMinus ePlus =
      (if 0 < eMinus then 1 else 0) + (if 0 < ePlus then 1 else 0) := by rfl

/-- `forcedEndCount eMinus ePlus ≤ 2`. -/
theorem forcedEndCount_le_two (eMinus ePlus : ℕ) : forcedEndCount eMinus ePlus ≤ 2 := by
  rw [forcedEndCount_apply]
  split_ifs <;> omega

/-- `forcedEndCount (leftExt x) (rightExt x) ≤ hullLength x + 1`. -/
theorem forcedEndCount_le_hullLength_add_one {F : Type*} [Group F] (x : Lamplighter F) :
    forcedEndCount (leftExt x) (rightExt x) ≤ hullLength x + 1 := by
  have hL := hullLength_eq_abs_add_ext x
  rw [forcedEndCount_apply]
  split_ifs <;> omega

/-- The interior sites of `x`, obtained from `[hullLeft x, hullRight x]` by removing `hullLeft x`
when `leftExt x > 0` and removing `hullRight x` when `rightExt x > 0`. -/
noncomputable def interiorSites {F : Type*} [Group F] (x : Lamplighter F) : Finset ℤ :=
  Finset.Icc (if 0 < leftExt x then hullLeft x + 1 else hullLeft x)
    (if 0 < rightExt x then hullRight x - 1 else hullRight x)

/-- Definitional unfolding of `interiorSites`. -/
theorem interiorSites_def {F : Type*} [Group F] (x : Lamplighter F) :
    interiorSites x =
      Finset.Icc (if 0 < leftExt x then hullLeft x + 1 else hullLeft x)
        (if 0 < rightExt x then hullRight x - 1 else hullRight x) := by rfl

/-- Membership characterization for `interiorSites x`. -/
@[simp, grind =]
theorem mem_interiorSites_iff {F : Type*} [Group F] {x : Lamplighter F} {i : ℤ} :
    i ∈ interiorSites x ↔
      hullLeft x ≤ i ∧ i ≤ hullRight x ∧
        (0 < leftExt x → i ≠ hullLeft x) ∧ (0 < rightExt x → i ≠ hullRight x) := by
  rw [interiorSites_def, Finset.mem_Icc]
  split_ifs <;> omega

/-- `interiorSites x` is contained in `[hullLeft x, hullRight x]`. -/
theorem interiorSites_subset_Icc {F : Type*} [Group F] (x : Lamplighter F) :
    interiorSites x ⊆ Finset.Icc (hullLeft x) (hullRight x) := by
  intro i hi
  rw [mem_interiorSites_iff] at hi
  exact Finset.mem_Icc.mpr ⟨hi.1, hi.2.1⟩

/-- Number of interior sites equals `hullLength x + 1 - forcedEndCount (leftExt x) (rightExt x)`. -/
theorem card_interiorSites {F : Type*} [Group F] (x : Lamplighter F) :
    (interiorSites x).card = hullLength x + 1 - forcedEndCount (leftExt x) (rightExt x) := by
  rw [interiorSites_def, Int.card_Icc, forcedEndCount_apply]
  have hL := coe_hullLength x
  have hl := coe_leftExt x
  have hr := coe_rightExt x
  have hmin : min 0 (cursor x) ≤ max 0 (cursor x) := by omega
  split_ifs <;> omega

/-- The number of nontrivial lamps of `x` on the interior sites. -/
noncomputable def interiorLampCount {F : Type*} [Group F] (x : Lamplighter F) : ℕ :=
  (lampSupport x ∩ interiorSites x).card

/-- Definitional unfolding of `interiorLampCount`. -/
theorem interiorLampCount_def {F : Type*} [Group F] (x : Lamplighter F) :
    interiorLampCount x = (lampSupport x ∩ interiorSites x).card := by rfl

/-- `interiorLampCount x ≤ (interiorSites x).card`. -/
theorem interiorLampCount_le_card_interiorSites {F : Type*} [Group F] (x : Lamplighter F) :
    interiorLampCount x ≤ (interiorSites x).card := by
  rw [interiorLampCount_def]
  exact Finset.card_le_card Finset.inter_subset_right

/-- `interiorLampCount x ≤ hullLength x + 1 - forcedEndCount (leftExt x) (rightExt x)`. -/
theorem interiorLampCount_le_hullLength_add_one_sub {F : Type*} [Group F] (x : Lamplighter F) :
    interiorLampCount x ≤ hullLength x + 1 - forcedEndCount (leftExt x) (rightExt x) :=
  (interiorLampCount_le_card_interiorSites x).trans_eq (card_interiorSites x)

/-- Decomposition of `lampCount x` into interior lamps plus forced endpoint lamps. -/
theorem lampCount_eq_interiorLampCount_add_forcedEndCount {F : Type*} [Group F]
    (x : Lamplighter F) :
    lampCount x = interiorLampCount x + forcedEndCount (leftExt x) (rightExt x) := by
  classical
  let forced : Finset ℤ := Finset.Icc (hullLeft x) (hullRight x) \ interiorSites x
  have hforced_mem : ∀ i : ℤ, i ∈ forced ↔
      (0 < leftExt x ∧ i = hullLeft x) ∨ (0 < rightExt x ∧ i = hullRight x) := by
    intro i
    simp only [forced, Finset.mem_sdiff, Finset.mem_Icc, mem_interiorSites_iff]
    constructor
    · rintro ⟨⟨h1, h2⟩, hnot⟩
      by_contra! hneither
      apply hnot
      exact ⟨h1, h2, hneither.1, hneither.2⟩
    · rintro (⟨hL, rfl⟩ | ⟨hR, rfl⟩)
      · exact ⟨⟨le_rfl, hullLeft_le_hullRight x⟩, fun h ↦ h.2.2.1 hL rfl⟩
      · exact ⟨⟨hullLeft_le_hullRight x, le_rfl⟩, fun h ↦ h.2.2.2 hR rfl⟩
  have hforced_sub : forced ⊆ lampSupport x := by
    intro i hi
    rcases (hforced_mem i).mp hi with ⟨hL, rfl⟩ | ⟨hR, rfl⟩
    · exact hullLeft_mem_lampSupport_of_leftExt_pos hL
    · exact hullRight_mem_lampSupport_of_rightExt_pos hR
  have hpart : lampSupport x = (lampSupport x ∩ interiorSites x) ∪ forced := by
    ext i
    simp only [Finset.mem_union, Finset.mem_inter, forced, Finset.mem_sdiff, Finset.mem_Icc]
    constructor
    · intro hi
      by_cases hint : i ∈ interiorSites x
      · exact Or.inl ⟨hi, hint⟩
      · exact Or.inr ⟨mem_Icc_hull_of_mem_lampSupport hi, hint⟩
    · rintro (⟨hi, _⟩ | ⟨hi_icc, hi_not⟩)
      · exact hi
      · exact hforced_sub (Finset.mem_sdiff.mpr ⟨Finset.mem_Icc.mpr hi_icc, hi_not⟩)
  have hdisj : Disjoint (lampSupport x ∩ interiorSites x) forced := by
    rw [Finset.disjoint_left]
    intro i hi hf
    exact (Finset.mem_sdiff.mp hf).2 (Finset.mem_inter.mp hi).2
  have hforced_card : forced.card = forcedEndCount (leftExt x) (rightExt x) := by
    have hcard_icc : (Finset.Icc (hullLeft x) (hullRight x)).card = hullLength x + 1 := by
      rw [Int.card_Icc]
      have := coe_hullLength x
      omega
    have hcard_sdiff : forced.card =
        (Finset.Icc (hullLeft x) (hullRight x)).card - (interiorSites x).card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (interiorSites_subset_Icc x)]
    rw [hcard_sdiff, hcard_icc, card_interiorSites]
    have hle := forcedEndCount_le_hullLength_add_one x
    omega
  rw [lampCount_def, hpart, Finset.card_union_of_disjoint hdisj, ← interiorLampCount_def,
    hforced_card]

/-- Word length in terms of `cursor`, `hullLength`, `forcedEndCount`, and `interiorLampCount`. -/
theorem wordLength_lamplighter_eq_interior {F : Type*} [Group F] [Fintype F] (x : Lamplighter F) :
    Group.wordLength (stdGenFinset F : Set (Lamplighter F)) x =
      2 * hullLength x - (cursor x).natAbs +
        forcedEndCount (leftExt x) (rightExt x) + interiorLampCount x := by
  rw [wordLength_lamplighter_eq, lampCount_eq_interiorLampCount_add_forcedEndCount]
  have := cursor_natAbs_le_hullLength x
  omega

end HullDecomposition

end Papers.arxiv_2607_21658
