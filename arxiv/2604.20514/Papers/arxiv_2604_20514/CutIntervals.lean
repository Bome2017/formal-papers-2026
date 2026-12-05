module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andreas Klippel, "Macroscopic loops in the
   random loop model on sparse random graphs", arXiv:2604.20514,
   https://arxiv.org/abs/2604.20514. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_20514.LoopModel
public import TauCeti.Combinatorics.Enumerative.PerfectMatching

/-!
# Cut-Time Intervals and Refinement Invariance

Order and interval-index properties for sorted cut sets on `UnitAddCircle`, together with
cut-set refinement invariance of `loopCount` (`loopCount_eq_orbitCount_div_two_of_subset`).

## Main declarations

- `Papers.arxiv_2604_20514.strictMono_unitCoord_timeAt`: strict monotonicity of
  `unitCoord ∘ timeAt`.
- `Papers.arxiv_2604_20514.timeAt_zero_of_zero_mem`, `intervalOf_eq_iff`,
  `intervalOf_lt_of_lt`, `intervalOf_timeAt`: cut-interval characterization.
- `Papers.arxiv_2604_20514.loopCount_eq_orbitCount_div_two_of_subset`: invariance of
  `orbitCount (loopPermOn ω S) / 2` under refining `cutTimes ω` to any finite superset `S`.

## Source correspondence

- `main.tex`: Section 2.1, Section 3.1 (cut-set representation of
  loops on `S^1`).
-/

open MeasureTheory Set TauCeti

namespace Papers.arxiv_2604_20514

public section

/-! ### Cut-set and interval API -/

lemma fin_add_one_val {n : ℕ} [NeZero n] (i : Fin n) :
    (i + 1).val = if i.val + 1 < n then i.val + 1 else 0 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Fin.val_add, Fin.val_one']
  by_cases h1 : n = 1
  · subst h1; have := i.isLt; simp only [show i.val = 0 by omega]; norm_num
  · have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1mod]
    split_ifs with hlt
    · exact Nat.mod_eq_of_lt hlt
    · have : i.val + 1 = n := by omega
      rw [this, Nat.mod_self]

lemma fin_sub_one_val {n : ℕ} [NeZero n] (i : Fin n) :
    (i - 1).val = if i.val = 0 then n - 1 else i.val - 1 := by
  have hn : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  rw [Fin.val_sub, Fin.val_one']
  by_cases h1 : n = 1
  · subst h1; have := i.isLt; simp only [show i.val = 0 by omega]; norm_num
  · have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
    rw [h1mod]
    split_ifs with h0
    · rw [h0, Nat.add_zero, Nat.mod_eq_of_lt (by omega)]
    · have : n - 1 + i.val = n + (i.val - 1) := by omega
      rw [this, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega)]

/-- The canonical `[0, 1)` coordinates of `timeAt S` are strictly increasing. -/
theorem strictMono_unitCoord_timeAt (S : Finset UnitAddCircle) :
    StrictMono fun i : Fin S.card ↦ unitCoord (timeAt S i) := by
  classical
  let e := AddCircle.equivIco (1 : ℝ) 0
  have hcard : ((S.image e).sort (· ≤ ·)).length = S.card := by
    rw [Finset.length_sort, Finset.card_image_of_injective _ e.injective]
  have hcongr : ∀ {l₁ l₂ : List UnitAddCircle} (_ : l₁ = l₂) (k : ℕ)
      (h1 : k < l₁.length) (h2 : k < l₂.length), l₁[k]'h1 = l₂[k]'h2 := by
    rintro l₁ l₂ rfl k h1 h2; rfl
  have hget : ∀ i : Fin S.card,
      e (timeAt S i) = ((S.image e).sort (· ≤ ·))[i.val]'(by rw [hcard]; exact i.isLt) := by
    intro i
    rw [timeAt_def, List.get_eq_getElem]
    have hlist : sortedTimeList S = ((S.image e).sort (· ≤ ·)).map e.symm := sortedTimeList_def S
    have heq := hcongr hlist i.val (by rw [sortedTimeList_length]; exact i.isLt)
      (by rw [List.length_map, hcard]; exact i.isLt)
    dsimp only [Fin.val_cast]
    rw [heq, List.getElem_map, e.apply_symm_apply]
  intro i j hij
  have hsort : ((S.image e).sort (· ≤ ·)).SortedLT := Finset.sortedLT_sort _
  have hlt : ((S.image e).sort (· ≤ ·))[i.val]'(by rw [hcard]; exact i.isLt) <
      ((S.image e).sort (· ≤ ·))[j.val]'(by rw [hcard]; exact j.isLt) :=
    List.pairwise_iff_getElem.1 hsort.pairwise i.val j.val
      (by rw [hcard]; exact i.isLt) (by rw [hcard]; exact j.isLt) (Fin.lt_def.1 hij)
  dsimp only
  rw [unitCoord_def, unitCoord_def, hget i, hget j]
  exact Subtype.coe_lt_coe.mpr hlt

/-- If `0 ∈ S`, the zeroth cut time `timeAt S 0` is `0`. -/
theorem timeAt_zero_of_zero_mem {S : Finset UnitAddCircle} [NeZero S.card]
    (h0 : (0 : UnitAddCircle) ∈ S) : timeAt S 0 = 0 := by
  obtain ⟨i, hi⟩ := exists_timeAt_eq h0
  by_cases hi0 : i = 0
  · exact hi0 ▸ hi
  · exfalso
    have hne0 : i.val ≠ 0 := by simpa using Fin.val_ne_of_ne hi0
    have hpos : (0 : Fin S.card) < i := Fin.lt_def.2 (Nat.pos_of_ne_zero hne0)
    have hlt := strictMono_unitCoord_timeAt S hpos
    dsimp only at hlt
    rw [hi, unitCoord_zero] at hlt
    linarith [unitCoord_nonneg (timeAt S 0)]

private lemma intervalOf_mem_and_le_of_le {S : Finset UnitAddCircle} [NeZero S.card]
    (h0 : (0 : UnitAddCircle) ∈ S) (s : UnitAddCircle) :
    unitCoord (timeAt S (intervalOf S s)) ≤ unitCoord s ∧
      ∀ j : Fin S.card, unitCoord (timeAt S j) ≤ unitCoord s → j ≤ intervalOf S s := by
  classical
  let idxs := Finset.univ.filter fun i : Fin S.card ↦ unitCoord (timeAt S i) ≤ unitCoord s
  have hne : idxs.Nonempty := ⟨0, Finset.mem_filter.2 ⟨Finset.mem_univ 0, by
    rw [timeAt_zero_of_zero_mem h0, unitCoord_zero]
    exact unitCoord_nonneg s⟩⟩
  have hinter : intervalOf S s = idxs.max' hne := by
    rw [intervalOf_def]; dsimp only; split_ifs with h; { rfl }; exact absurd hne h
  rw [hinter]
  exact ⟨(Finset.mem_filter.1 (idxs.max'_mem hne)).2,
    fun j hj ↦ idxs.le_max' j (Finset.mem_filter.2 ⟨Finset.mem_univ j, hj⟩)⟩

/-- When `0 ∈ S`, `timeAt S (intervalOf S s)` has coordinate at most `unitCoord s`. -/
theorem unitCoord_timeAt_intervalOf_le {S : Finset UnitAddCircle} [NeZero S.card]
    (h0 : (0 : UnitAddCircle) ∈ S) (s : UnitAddCircle) :
    unitCoord (timeAt S (intervalOf S s)) ≤ unitCoord s :=
  (intervalOf_mem_and_le_of_le h0 s).1

/-- When `0 ∈ S` and `s ∉ S`, `unitCoord (timeAt S (intervalOf S s)) < unitCoord s`. -/
theorem unitCoord_timeAt_intervalOf_lt {S : Finset UnitAddCircle} [NeZero S.card]
    (h0 : (0 : UnitAddCircle) ∈ S) {s : UnitAddCircle} (hs : s ∉ S) :
    unitCoord (timeAt S (intervalOf S s)) < unitCoord s := by
  refine lt_of_le_of_ne (unitCoord_timeAt_intervalOf_le h0 s) fun h ↦ ?_
  exact hs (unitCoord_injective h ▸ timeAt_mem (intervalOf S s))

/-- When `0 ∈ S` and `intervalOf S s + 1 ≠ 0`, `unitCoord s` precedes the next cut time. -/
theorem lt_unitCoord_timeAt_intervalOf_add_one {S : Finset UnitAddCircle} [NeZero S.card]
    (h0 : (0 : UnitAddCircle) ∈ S) (s : UnitAddCircle) (hi : intervalOf S s + 1 ≠ 0) :
    unitCoord s < unitCoord (timeAt S (intervalOf S s + 1)) := by
  have hne0 : (intervalOf S s + 1).val ≠ 0 := by simpa using Fin.val_ne_of_ne hi
  have hval := fin_add_one_val (intervalOf S s)
  have hlt : intervalOf S s < intervalOf S s + 1 := by
    rw [Fin.lt_def]
    split_ifs at hval with hlt'
    · omega
    · exact absurd hval hne0
  by_contra hnot
  push Not at hnot
  exact not_lt_of_ge ((intervalOf_mem_and_le_of_le h0 s).2 (intervalOf S s + 1) hnot) hlt

/-- Characterization of `intervalOf S s = i` when `0 ∈ S`. -/
theorem intervalOf_eq_iff {S : Finset UnitAddCircle} [NeZero S.card]
    (h0 : (0 : UnitAddCircle) ∈ S) (s : UnitAddCircle) (i : Fin S.card) :
    intervalOf S s = i ↔
      unitCoord (timeAt S i) ≤ unitCoord s ∧
        (i + 1 = 0 ∨ unitCoord s < unitCoord (timeAt S (i + 1))) := by
  constructor
  · rintro rfl
    refine ⟨unitCoord_timeAt_intervalOf_le h0 s, ?_⟩
    by_cases hi : intervalOf S s + 1 = 0
    · exact Or.inl hi
    · exact Or.inr (lt_unitCoord_timeAt_intervalOf_add_one h0 s hi)
  · rintro ⟨hle, hnext⟩
    have hle_max : i ≤ intervalOf S s := (intervalOf_mem_and_le_of_le h0 s).2 i hle
    refine le_antisymm ?_ hle_max
    rcases hnext with hlast | hlt
    · have hv : (i + 1).val = 0 := congrArg Fin.val hlast
      rw [fin_add_one_val] at hv
      by_cases hlt' : i.val + 1 < S.card
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hlt' h] at hv; omega
      · exact Fin.le_def.2 (by have := (intervalOf S s).isLt; omega)
    · by_contra hgt
      push Not at hgt
      have hgt_val : i.val < (intervalOf S s).val := hgt
      have hcard_lt : (intervalOf S s).val < S.card := (intervalOf S s).isLt
      have hi_lt : i.val + 1 < S.card := by omega
      have hi1_le : i + 1 ≤ intervalOf S s := by
        rw [Fin.le_def, fin_add_one_val]
        simp only [hi_lt, ↓reduceIte]
        omega
      have hmono := (strictMono_unitCoord_timeAt S).monotone hi1_le
      linarith [unitCoord_timeAt_intervalOf_le h0 s]

/-- If `0 ∈ S` and `unitCoord s < unitCoord (timeAt S j)`, then `intervalOf S s < j`. -/
theorem intervalOf_lt_of_lt {S : Finset UnitAddCircle} [NeZero S.card]
    (h0 : (0 : UnitAddCircle) ∈ S) {s : UnitAddCircle} {j : Fin S.card}
    (hs : unitCoord s < unitCoord (timeAt S j)) :
    intervalOf S s < j :=
  (strictMono_unitCoord_timeAt S).lt_iff_lt.1
    (lt_of_le_of_lt (unitCoord_timeAt_intervalOf_le h0 s) hs)

/-- `intervalOf S (timeAt S i) = i` when `0 ∈ S`. -/
theorem intervalOf_timeAt {S : Finset UnitAddCircle} [NeZero S.card]
    (h0 : (0 : UnitAddCircle) ∈ S) (i : Fin S.card) :
    intervalOf S (timeAt S i) = i := by
  rw [intervalOf_eq_iff h0]
  refine ⟨le_rfl, ?_⟩
  by_cases hi : i + 1 = 0
  · exact Or.inl hi
  · right
    apply strictMono_unitCoord_timeAt S
    rw [Fin.lt_def, fin_add_one_val]
    have hne : (i + 1).val ≠ 0 := by simpa using Fin.val_ne_of_ne hi
    split_ifs with hlt
    · omega
    · rw [fin_add_one_val, ite_eq_right_iff.mpr fun h ↦ absurd h hlt] at hne
      exact absurd rfl hne

lemma strictMono_eq_of_range_eq {m : ℕ} {f g : Fin m → ℝ}
    (hf : StrictMono f) (hg : StrictMono g)
    (hrange : Set.range f = Set.range g) : ∀ i, f i = g i := by
  intro i
  induction h : i.val using Nat.strong_induction_on generalizing i with
  | _ n ih =>
    subst h
    have hfg : ∀ j : Fin m, j < i → f j = g j := fun j hj ↦ ih j.val hj j rfl
    rcases lt_trichotomy (f i) (g i) with hlt | heq | hgt
    · have hmem : f i ∈ Set.range g := hrange ▸ Set.mem_range_self i
      obtain ⟨j, hj⟩ := hmem
      have hji : j < i := hg.lt_iff_lt.mp (hj.symm ▸ hlt)
      exact absurd (hf.injective (hj.symm.trans (hfg j hji).symm)) (ne_of_lt hji).symm
    · exact heq
    · have hmem : g i ∈ Set.range f := hrange.symm ▸ Set.mem_range_self i
      obtain ⟨j, hj⟩ := hmem
      have hji : j < i := hf.lt_iff_lt.mp (hj.symm ▸ hgt)
      exact absurd (hg.injective (hj.symm.trans (hfg j hji))) (ne_of_lt hji).symm

section CutInsert

private noncomputable def insFin [DecidableEq UnitAddCircle] {S : Finset UnitAddCircle}
    (t : UnitAddCircle) (ht_not : t ∉ S) (k : Fin (insert t S).card) (i : Fin S.card) :
    Fin (insert t S).card :=
  let e : Fin (insert t S).card ≃ Fin (S.card + 1) :=
    finCongr (Finset.card_insert_of_notMem ht_not)
  e.symm ((e k).succAbove i)

private lemma insFin_val [DecidableEq UnitAddCircle] {S : Finset UnitAddCircle}
    (t : UnitAddCircle) (ht_not : t ∉ S) (k : Fin (insert t S).card) (i : Fin S.card) :
    (insFin t ht_not k i).val = if i.val < k.val then i.val else i.val + 1 := by
  dsimp only [insFin]
  simp only [finCongr_symm, finCongr_apply, Fin.val_cast]
  let k' : Fin (S.card + 1) :=
    ⟨k.val, by rw [← Finset.card_insert_of_notMem ht_not]; exact k.isLt⟩
  by_cases h : i.val < k.val
  · have h' : i.castSucc < k' := h
    change (k'.succAbove i).val = _
    rw [Fin.succAbove_of_castSucc_lt _ _ h', Fin.val_castSucc]
    simp only [h, ↓reduceIte]
  · have h' : k' ≤ i.castSucc := not_lt.mp h
    change (k'.succAbove i).val = _
    rw [Fin.succAbove_of_le_castSucc _ _ h', Fin.val_succ]
    simp only [h, ↓reduceIte]

private lemma strictMono_insFin [DecidableEq UnitAddCircle] {S : Finset UnitAddCircle}
    (t : UnitAddCircle) (ht_not : t ∉ S) (k : Fin (insert t S).card) :
    StrictMono (insFin t ht_not k) := by
  intro i j hij
  rw [Fin.lt_def, insFin_val, insFin_val]
  split_ifs <;> omega

private lemma insFin_ne [DecidableEq UnitAddCircle] {S : Finset UnitAddCircle}
    (t : UnitAddCircle) (ht_not : t ∉ S) (k : Fin (insert t S).card) (i : Fin S.card) :
    insFin t ht_not k i ≠ k := by
  intro h
  have hv := congrArg Fin.val h
  rw [insFin_val] at hv
  split_ifs at hv <;> omega

private lemma timeAt_insert_insFin [DecidableEq UnitAddCircle] {S : Finset UnitAddCircle}
    {t : UnitAddCircle} (ht_not : t ∉ S) {k : Fin (insert t S).card}
    (hk : timeAt (insert t S) k = t) (i : Fin S.card) :
    timeAt (insert t S) (insFin t ht_not k i) = timeAt S i := by
  apply unitCoord_injective
  refine strictMono_eq_of_range_eq
    ((strictMono_unitCoord_timeAt (insert t S)).comp (strictMono_insFin t ht_not k))
    (strictMono_unitCoord_timeAt S) ?_ i
  ext r
  constructor
  · rintro ⟨j, rfl⟩
    have hmem : timeAt (insert t S) (insFin t ht_not k j) ∈ insert t S := timeAt_mem _
    rcases Finset.mem_insert.1 hmem with heq | hmemS
    · exfalso
      exact insFin_ne t ht_not k j (timeAt_injective (insert t S) (heq.trans hk.symm))
    · obtain ⟨j', hj'⟩ := exists_timeAt_eq hmemS
      exact ⟨j', by dsimp only [Function.comp_apply]; rw [hj']⟩
  · rintro ⟨j, rfl⟩
    have hmem : timeAt S j ∈ insert t S := Finset.mem_insert_of_mem (timeAt_mem j)
    obtain ⟨j', hj'⟩ := exists_timeAt_eq hmem
    have hj'ne : j' ≠ k := by
      intro h; subst h; rw [hk] at hj'; exact ht_not (hj'.symm ▸ timeAt_mem j)
    have hex : ∃ a : Fin S.card, insFin t ht_not k a = j' := by
      have hv : j'.val ≠ k.val := fun h ↦ hj'ne (Fin.ext h)
      have hcard := Finset.card_insert_of_notMem ht_not
      rcases lt_or_gt_of_ne hv with hlt | hgt
      · refine ⟨⟨j'.val, by omega⟩, ?_⟩
        ext; rw [insFin_val]; simp only [hlt, ↓reduceIte]
      · refine ⟨⟨j'.val - 1, by omega⟩, ?_⟩
        ext; rw [insFin_val]
        have hnot : ¬ (j'.val - 1 < k.val) := by omega
        simp only [hnot, ↓reduceIte]; omega
    obtain ⟨a, rfl⟩ := hex
    exact ⟨a, by dsimp only [Function.comp_apply]; rw [hj']⟩

private noncomputable def projFin [DecidableEq UnitAddCircle] {S : Finset UnitAddCircle}
    [NeZero S.card] (t : UnitAddCircle) (ht_not : t ∉ S) (k : Fin (insert t S).card)
    (j : Fin (insert t S).card) : Fin S.card :=
  if _ : j.val < k.val then
    ⟨j.val, by have := Finset.card_insert_of_notMem ht_not; omega⟩
  else
    ⟨j.val - 1, by
      have := Finset.card_insert_of_notMem ht_not
      have := Nat.pos_of_ne_zero (NeZero.ne S.card)
      omega⟩

private lemma projFin_insFin [DecidableEq UnitAddCircle] {S : Finset UnitAddCircle}
    [NeZero S.card] (t : UnitAddCircle) (ht_not : t ∉ S) (k : Fin (insert t S).card)
    (i : Fin S.card) :
    projFin t ht_not k (insFin t ht_not k i) = i := by
  ext
  dsimp only [projFin]
  split_ifs with hlt <;> simp only [insFin_val] at hlt ⊢ <;> split_ifs at * <;> omega

private lemma insFin_projFin_of_ne [DecidableEq UnitAddCircle] {S : Finset UnitAddCircle}
    [NeZero S.card] (t : UnitAddCircle) (ht_not : t ∉ S) (k : Fin (insert t S).card)
    {j : Fin (insert t S).card} (hj : j ≠ k) :
    insFin t ht_not k (projFin t ht_not k j) = j := by
  ext
  dsimp only [projFin]
  rw [insFin_val]
  have hne : j.val ≠ k.val := Fin.val_ne_of_ne hj
  split_ifs <;> simp only at * <;> omega

private noncomputable def insTop [DecidableEq UnitAddCircle] {S : Finset UnitAddCircle}
    (t : UnitAddCircle) (ht_not : t ∉ S) (k : Fin (insert t S).card)
    (i : Fin S.card) : Fin (insert t S).card :=
  if i.val + 1 = k.val then k else insFin t ht_not k i

private lemma projFin_insTop [DecidableEq UnitAddCircle] {S : Finset UnitAddCircle}
    [NeZero S.card] (t : UnitAddCircle) (ht_not : t ∉ S) {k : Fin (insert t S).card}
    (hk0 : k.val ≠ 0) (i : Fin S.card) :
    projFin t ht_not k (insTop t ht_not k i) = i := by
  dsimp only [insTop]
  split_ifs with h
  · ext
    have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
    dsimp only [projFin]
    rw [dite_eq_right_iff.mpr fun hc ↦ absurd hc (lt_irrefl k.val)]
    simp only; omega
  · exact projFin_insFin t ht_not k i

private lemma insTop_add_one [DecidableEq UnitAddCircle] {S : Finset UnitAddCircle}
    [NeZero S.card] (t : UnitAddCircle) (ht_not : t ∉ S) {k : Fin (insert t S).card}
    [NeZero (insert t S).card] (hk0 : k.val ≠ 0) (i : Fin S.card) :
    insTop t ht_not k i + 1 = insFin t ht_not k (i + 1) := by
  have hcard : (insert t S).card = S.card + 1 := Finset.card_insert_of_notMem ht_not
  have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
  by_cases h1 : i.val + 1 = k.val
  · have htop : insTop t ht_not k i = k := by simp [insTop, h1]
    rw [htop]
    ext
    rw [fin_add_one_val, insFin_val, fin_add_one_val]
    by_cases hlt_i : i.val + 1 < S.card
    · have hlt_k : k.val + 1 < (insert t S).card := by omega
      simp only [hlt_k, ↓reduceIte, hlt_i]
      rw [ite_eq_right_iff.mpr fun hc ↦ by omega]
      omega
    · have hi_last : i.val + 1 = S.card := by have := i.isLt; omega
      have hnot_k : ¬ k.val + 1 < (insert t S).card := by omega
      simp only [hnot_k, ↓reduceIte, hlt_i]
      rw [ite_eq_left_iff.mpr fun hc ↦ absurd hkpos hc]
  · have htop : insTop t ht_not k i = insFin t ht_not k i := by simp [insTop, h1]
    rw [htop]
    ext
    rw [fin_add_one_val, insFin_val, insFin_val, fin_add_one_val]
    by_cases hlt_i : i.val + 1 < S.card
    · simp only [hlt_i, ↓reduceIte]
      split_ifs with ha hb hc <;> omega
    · have hi_last : i.val + 1 = S.card := by have := i.isLt; omega
      have hk_lt : k.val < S.card + 1 := hcard ▸ k.isLt
      simp only [hlt_i, ↓reduceIte]
      have ha : ¬ i.val < k.val := by omega
      have hlt_ins : ¬ (i.val + 1 + 1 < (insert t S).card) := by omega
      simp only [ha, ↓reduceIte, hlt_ins, hkpos]

private lemma insFin_sub_one [DecidableEq UnitAddCircle] {S : Finset UnitAddCircle}
    [NeZero S.card] (t : UnitAddCircle) (ht_not : t ∉ S) {k : Fin (insert t S).card}
    [NeZero (insert t S).card] (hk0 : k.val ≠ 0) (i : Fin S.card) :
    insFin t ht_not k i - 1 = insTop t ht_not k (i - 1) := by
  have h := insTop_add_one t ht_not hk0 (i - 1)
  rw [sub_add_cancel] at h
  exact (eq_sub_of_add_eq h).symm

private lemma projFin_add_one [DecidableEq UnitAddCircle] {S : Finset UnitAddCircle}
    [NeZero S.card] (t : UnitAddCircle) (ht_not : t ∉ S) {k : Fin (insert t S).card}
    [NeZero (insert t S).card] (hk0 : k.val ≠ 0) {j : Fin (insert t S).card} :
    j + 1 ≠ k → projFin t ht_not k (j + 1) = projFin t ht_not k j + 1 := by
  have hcard : (insert t S).card = S.card + 1 := Finset.card_insert_of_notMem ht_not
  intro hj1
  by_cases hjk : j = k
  · rcases hjk with rfl
    have hkpos : 0 < j.val := Nat.pos_of_ne_zero hk0
    let kPrev : Fin S.card := ⟨j.val - 1, by have := j.isLt; omega⟩
    have htop : insTop t ht_not j kPrev = j := by
      dsimp only [insTop, kPrev]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : j.val - 1 + 1 = j.val) h
    have hj_add : j + 1 = insFin t ht_not j (kPrev + 1) := by
      conv_lhs => rw [← htop]
      exact insTop_add_one t ht_not hk0 kPrev
    have hj_proj : projFin t ht_not j j = kPrev := by
      ext; dsimp only [projFin, kPrev]
      rw [dite_eq_right_iff.mpr fun h ↦ absurd h (lt_irrefl j.val)]
    rw [hj_add, projFin_insFin, hj_proj]
  · have htop : insTop t ht_not k (projFin t ht_not k j) = j := by
      dsimp only [insTop]
      split_ifs with heq
      · exfalso; apply hj1; ext
        rw [fin_add_one_val]
        dsimp only [projFin] at heq
        split_ifs at heq with hjk'
        · have hlt' : j.val + 1 < (insert t S).card := by omega
          simp only [hlt', ↓reduceIte]; exact heq
        · exfalso; have := Fin.val_ne_of_ne hjk; dsimp only at heq; omega
      · exact insFin_projFin_of_ne t ht_not k hjk
    conv_lhs => rw [← htop, insTop_add_one t ht_not hk0]
    exact projFin_insFin t ht_not k _

private lemma projFin_sub_one [DecidableEq UnitAddCircle] {S : Finset UnitAddCircle}
    [NeZero S.card] (t : UnitAddCircle) (ht_not : t ∉ S) {k : Fin (insert t S).card}
    [NeZero (insert t S).card] (hk0 : k.val ≠ 0) {j : Fin (insert t S).card} (hj : j ≠ k) :
    projFin t ht_not k (j - 1) = projFin t ht_not k j - 1 := by
  conv_lhs => rw [← insFin_projFin_of_ne t ht_not k hj, insFin_sub_one t ht_not hk0]
  exact projFin_insTop t ht_not hk0 _

private noncomputable def embedStrand [DecidableEq UnitAddCircle] {V : Type*}
    {S : Finset UnitAddCircle} (t : UnitAddCircle) (ht_not : t ∉ S)
    (k : Fin (insert t S).card) :
    HalfStrand V S.card → HalfStrand V (insert t S).card
  | (v, i, false) => (v, insFin t ht_not k i, false)
  | (v, i, true) => (v, insTop t ht_not k i, true)

private noncomputable def projStrand [DecidableEq UnitAddCircle] {V : Type*}
    {S : Finset UnitAddCircle} [NeZero S.card] (t : UnitAddCircle) (ht_not : t ∉ S)
    (k : Fin (insert t S).card) :
    HalfStrand V (insert t S).card → HalfStrand V S.card
  | (v, j, b) => (v, projFin t ht_not k j, b)

private lemma projStrand_embedStrand [DecidableEq UnitAddCircle] {V : Type*}
    {S : Finset UnitAddCircle} [NeZero S.card] (t : UnitAddCircle) (ht_not : t ∉ S)
    {k : Fin (insert t S).card} (hk0 : k.val ≠ 0) (p : HalfStrand V S.card) :
    projStrand t ht_not k (embedStrand t ht_not k p) = p := by
  rcases p with ⟨v, i, b⟩
  cases b
  · dsimp only [embedStrand, projStrand]; rw [projFin_insFin]
  · dsimp only [embedStrand, projStrand]; rw [projFin_insTop t ht_not hk0]

private lemma loopPermOn_embedStrand_sameCycle [DecidableEq UnitAddCircle] {V : Type*}
    {G : SimpleGraph V} (ω : TimedConfig G) {S : Finset UnitAddCircle} [NeZero S.card]
    {t : UnitAddCircle} (ht_not : t ∉ S) (ht_none : ω.mark t = none)
    {k : Fin (insert t S).card} [NeZero (insert t S).card]
    (hk0 : k.val ≠ 0) (hk : timeAt (insert t S) k = t)
    (p : HalfStrand V S.card) :
    (loopPermOn ω (insert t S)).SameCycle
      (embedStrand t ht_not k p) (embedStrand t ht_not k (loopPermOn ω S p)) := by
  have hcard : (insert t S).card = S.card + 1 := Finset.card_insert_of_notMem ht_not
  have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
  have hstep_none_t : ∀ v : V,
      loopPermOn ω (insert t S) (v, k, false) =
        (v, insFin t ht_not k ⟨k.val - 1, by omega⟩, false) := by
    intro v
    rw [loopPermOn_def (ω := ω) (S := insert t S), Equiv.Perm.mul_apply, markMatching_val_apply,
      seamMap_false_none G _ _ v k (hk.symm ▸ ht_none), vertMatch_apply, Bool.not_true]
    congr 2; ext
    have hsub : (k - 1).val = k.val - 1 := by
      rw [fin_sub_one_val, ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
    rw [hsub, insFin_val, ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k.val - 1 < k.val) h]
  have hstep_none_top : ∀ v : V,
      loopPermOn ω (insert t S) (v, insFin t ht_not k ⟨k.val - 1, by omega⟩, true) =
        (v, k, true) := by
    intro v
    have hadd : insFin t ht_not k ⟨k.val - 1, by omega⟩ + 1 = k := by
      ext; rw [fin_add_one_val, insFin_val]
      simp only [show k.val - 1 < k.val by omega, ↓reduceIte]
      have : k.val < S.card + 1 := hcard ▸ k.isLt
      rw [ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k.val - 1 + 1 < (insert t S).card) h]
      omega
    rw [loopPermOn_def (ω := ω) (S := insert t S), Equiv.Perm.mul_apply, markMatching_val_apply,
      seamMap_true_none G _ _ v _ (hadd.symm ▸ hk.symm ▸ ht_none), hadd, vertMatch_apply,
      Bool.not_false]
  have h_top_fin : ∀ (w : V) (j : Fin S.card),
      (loopPermOn ω (insert t S)).SameCycle
        (w, insTop t ht_not k j, false) (w, insFin t ht_not k j, false) := by
    intro w j
    by_cases hij : j.val + 1 = k.val
    · have hj : j = ⟨k.val - 1, by have := j.isLt; omega⟩ := by ext; dsimp only; omega
      have htop : insTop t ht_not k j = k := by simp [insTop, hij]
      rw [htop, hj]
      refine ⟨(1 : ℤ), ?_⟩
      rw [zpow_one]; exact hstep_none_t w
    · have htop : insTop t ht_not k j = insFin t ht_not k j := by simp [insTop, hij]
      rw [htop]
  have h_fin_top : ∀ (w : V) (j : Fin S.card),
      (loopPermOn ω (insert t S)).SameCycle
        (w, insFin t ht_not k j, true) (w, insTop t ht_not k j, true) := by
    intro w j
    by_cases hij : j.val + 1 = k.val
    · have hj : j = ⟨k.val - 1, by have := j.isLt; omega⟩ := by ext; dsimp only; omega
      have htop : insTop t ht_not k j = k := by simp [insTop, hij]
      rw [htop, hj]
      refine ⟨(1 : ℤ), ?_⟩
      rw [zpow_one]; exact hstep_none_top w
    · have htop : insTop t ht_not k j = insFin t ht_not k j := by simp [insTop, hij]
      rw [htop]
  rcases p with ⟨v, i, b⟩
  cases b
  · dsimp only [embedStrand]
    rw [loopPermOn_def (ω := ω) (S := S), Equiv.Perm.mul_apply, markMatching_val_apply]
    have htime : timeAt (insert t S) (insFin t ht_not k i) = timeAt S i :=
      timeAt_insert_insFin ht_not hk i
    cases hm : ω.mark (timeAt S i) with
    | none =>
      rw [seamMap_false_none G S ω.mark v i hm, vertMatch_apply, Bool.not_true]
      dsimp only [embedStrand]
      have h1 : loopPermOn ω (insert t S) (v, insFin t ht_not k i, false) =
          (v, insTop t ht_not k (i - 1), false) := by
        rw [loopPermOn_def (ω := ω) (S := insert t S), Equiv.Perm.mul_apply,
          markMatching_val_apply, seamMap_false_none G _ _ v _ (htime.symm ▸ hm), vertMatch_apply,
          Bool.not_true, insFin_sub_one t ht_not hk0 i]
      refine Equiv.Perm.SameCycle.trans ⟨(1 : ℤ), ?_⟩ (h_top_fin v (i - 1))
      rw [zpow_one]; exact h1
    | some em =>
      rcases em with ⟨e, m⟩
      cases m
      · rw [seamMap_false_cross G S ω.mark v i e hm, vertMatch_apply, Bool.not_true]
        dsimp only [embedStrand]
        have h1 : loopPermOn ω (insert t S) (v, insFin t ht_not k i, false) =
            (edgeFlip e.1 v, insTop t ht_not k (i - 1), false) := by
          rw [loopPermOn_def (ω := ω) (S := insert t S), Equiv.Perm.mul_apply,
            markMatching_val_apply, seamMap_false_cross G _ _ v _ e (htime.symm ▸ hm),
            vertMatch_apply, Bool.not_true, insFin_sub_one t ht_not hk0 i]
        refine Equiv.Perm.SameCycle.trans ⟨(1 : ℤ), ?_⟩ (h_top_fin (edgeFlip e.1 v) (i - 1))
        rw [zpow_one]; exact h1
      · by_cases hv : v ∈ e.1
        · rw [seamMap_false_bar_mem G S ω.mark v i e hm hv, vertMatch_apply, Bool.not_false]
          dsimp only [embedStrand]
          have h1 : loopPermOn ω (insert t S) (v, insFin t ht_not k i, false) =
              (edgeFlip e.1 v, insFin t ht_not k i, true) := by
            rw [loopPermOn_def (ω := ω) (S := insert t S), Equiv.Perm.mul_apply,
              markMatching_val_apply, seamMap_false_bar_mem G _ _ v _ e (htime.symm ▸ hm) hv,
              vertMatch_apply, Bool.not_false]
          refine Equiv.Perm.SameCycle.trans ⟨(1 : ℤ), ?_⟩ (h_fin_top (edgeFlip e.1 v) i)
          rw [zpow_one]; exact h1
        · rw [seamMap_false_bar_not_mem G S ω.mark v i e hm hv, vertMatch_apply, Bool.not_true]
          dsimp only [embedStrand]
          have h1 : loopPermOn ω (insert t S) (v, insFin t ht_not k i, false) =
              (v, insTop t ht_not k (i - 1), false) := by
            rw [loopPermOn_def (ω := ω) (S := insert t S), Equiv.Perm.mul_apply,
              markMatching_val_apply, seamMap_false_bar_not_mem G _ _ v _ e (htime.symm ▸ hm) hv,
              vertMatch_apply, Bool.not_true, insFin_sub_one t ht_not hk0 i]
          refine Equiv.Perm.SameCycle.trans ⟨(1 : ℤ), ?_⟩ (h_top_fin v (i - 1))
          rw [zpow_one]; exact h1
  · dsimp only [embedStrand]
    rw [loopPermOn_def (ω := ω) (S := S), Equiv.Perm.mul_apply, markMatching_val_apply]
    have htime : timeAt (insert t S) (insTop t ht_not k i + 1) = timeAt S (i + 1) := by
      rw [insTop_add_one t ht_not hk0 i, timeAt_insert_insFin ht_not hk]
    cases hm : ω.mark (timeAt S (i + 1)) with
    | none =>
      rw [seamMap_true_none G S ω.mark v i hm, vertMatch_apply, Bool.not_false]
      dsimp only [embedStrand]
      have h1 : loopPermOn ω (insert t S) (v, insTop t ht_not k i, true) =
          (v, insFin t ht_not k (i + 1), true) := by
        rw [loopPermOn_def (ω := ω) (S := insert t S), Equiv.Perm.mul_apply,
          markMatching_val_apply, seamMap_true_none G _ _ v _ (htime.symm ▸ hm),
          vertMatch_apply, Bool.not_false, insTop_add_one t ht_not hk0 i]
      refine Equiv.Perm.SameCycle.trans ⟨(1 : ℤ), ?_⟩ (h_fin_top v (i + 1))
      rw [zpow_one]; exact h1
    | some em =>
      rcases em with ⟨e, m⟩
      cases m
      · rw [seamMap_true_cross G S ω.mark v i e hm, vertMatch_apply, Bool.not_false]
        dsimp only [embedStrand]
        have h1 : loopPermOn ω (insert t S) (v, insTop t ht_not k i, true) =
            (edgeFlip e.1 v, insFin t ht_not k (i + 1), true) := by
          rw [loopPermOn_def (ω := ω) (S := insert t S), Equiv.Perm.mul_apply,
            markMatching_val_apply, seamMap_true_cross G _ _ v _ e (htime.symm ▸ hm),
            vertMatch_apply, Bool.not_false, insTop_add_one t ht_not hk0 i]
        refine Equiv.Perm.SameCycle.trans ⟨(1 : ℤ), ?_⟩ (h_fin_top (edgeFlip e.1 v) (i + 1))
        rw [zpow_one]; exact h1
      · by_cases hv : v ∈ e.1
        · rw [seamMap_true_bar_mem G S ω.mark v i e hm hv, vertMatch_apply, Bool.not_true]
          dsimp only [embedStrand]
          have h1 : loopPermOn ω (insert t S) (v, insTop t ht_not k i, true) =
              (edgeFlip e.1 v, insTop t ht_not k i, false) := by
            rw [loopPermOn_def (ω := ω) (S := insert t S), Equiv.Perm.mul_apply,
              markMatching_val_apply, seamMap_true_bar_mem G _ _ v _ e (htime.symm ▸ hm) hv,
              vertMatch_apply, Bool.not_true]
          refine Equiv.Perm.SameCycle.trans ⟨(1 : ℤ), ?_⟩ (h_top_fin (edgeFlip e.1 v) i)
          rw [zpow_one]; exact h1
        · rw [seamMap_true_bar_not_mem G S ω.mark v i e hm hv, vertMatch_apply, Bool.not_false]
          dsimp only [embedStrand]
          have h1 : loopPermOn ω (insert t S) (v, insTop t ht_not k i, true) =
              (v, insFin t ht_not k (i + 1), true) := by
            rw [loopPermOn_def (ω := ω) (S := insert t S), Equiv.Perm.mul_apply,
              markMatching_val_apply, seamMap_true_bar_not_mem G _ _ v _ e (htime.symm ▸ hm) hv,
              vertMatch_apply, Bool.not_false, insTop_add_one t ht_not hk0 i]
          refine Equiv.Perm.SameCycle.trans ⟨(1 : ℤ), ?_⟩ (h_fin_top v (i + 1))
          rw [zpow_one]; exact h1

private lemma loopPermOn_projStrand_sameCycle [DecidableEq UnitAddCircle] {V : Type*}
    {G : SimpleGraph V} (ω : TimedConfig G) {S : Finset UnitAddCircle} [NeZero S.card]
    {t : UnitAddCircle} (ht_not : t ∉ S) (ht_none : ω.mark t = none)
    {k : Fin (insert t S).card} [NeZero (insert t S).card]
    (hk0 : k.val ≠ 0) (hk : timeAt (insert t S) k = t)
    (q : HalfStrand V (insert t S).card) :
    (loopPermOn ω S).SameCycle
      (projStrand t ht_not k q) (projStrand t ht_not k (loopPermOn ω (insert t S) q)) := by
  rcases q with ⟨v, j, b⟩
  cases b
  · by_cases hjk : j = k
    · rcases hjk with rfl
      rw [loopPermOn_def (ω := ω) (S := insert t S), Equiv.Perm.mul_apply, markMatching_val_apply,
        seamMap_false_none G _ _ v j (hk.symm ▸ ht_none), vertMatch_apply, Bool.not_true]
      dsimp only [projStrand]
      have hkpos : 0 < j.val := Nat.pos_of_ne_zero hk0
      have hp : projFin t ht_not j (j - 1) = projFin t ht_not j j := by
        ext
        have hjv : (j - 1).val = j.val - 1 := by
          rw [fin_sub_one_val, ite_eq_right_iff.mpr fun h ↦ absurd h hk0]
        dsimp only [projFin]
        split_ifs <;> dsimp only <;> omega
      rw [hp]
    · have htime : timeAt (insert t S) j = timeAt S (projFin t ht_not k j) := by
        conv_lhs => rw [← insFin_projFin_of_ne t ht_not k hjk]
        exact timeAt_insert_insFin ht_not hk _
      have hsub := projFin_sub_one t ht_not hk0 hjk
      dsimp only [projStrand]
      rw [loopPermOn_def (ω := ω) (S := insert t S), Equiv.Perm.mul_apply, markMatching_val_apply]
      cases hm : ω.mark (timeAt S (projFin t ht_not k j)) with
      | none =>
        rw [seamMap_false_none G _ _ v j (htime.symm ▸ hm), vertMatch_apply, Bool.not_true]
        dsimp only [projStrand]; rw [hsub]
        refine ⟨(1 : ℤ), ?_⟩
        rw [zpow_one, loopPermOn_def (ω := ω) (S := S), Equiv.Perm.mul_apply,
          markMatching_val_apply, seamMap_false_none G _ _ v _ hm, vertMatch_apply, Bool.not_true]
      | some em =>
        rcases em with ⟨e, m⟩
        cases m
        · rw [seamMap_false_cross G _ _ v j e (htime.symm ▸ hm), vertMatch_apply, Bool.not_true]
          dsimp only [projStrand]; rw [hsub]
          refine ⟨(1 : ℤ), ?_⟩
          rw [zpow_one, loopPermOn_def (ω := ω) (S := S), Equiv.Perm.mul_apply,
            markMatching_val_apply, seamMap_false_cross G _ _ v _ e hm, vertMatch_apply,
            Bool.not_true]
        · by_cases hv : v ∈ e.1
          · rw [seamMap_false_bar_mem G _ _ v j e (htime.symm ▸ hm) hv, vertMatch_apply,
              Bool.not_false]
            dsimp only [projStrand]
            refine ⟨(1 : ℤ), ?_⟩
            rw [zpow_one, loopPermOn_def (ω := ω) (S := S), Equiv.Perm.mul_apply,
              markMatching_val_apply, seamMap_false_bar_mem G _ _ v _ e hm hv, vertMatch_apply,
              Bool.not_false]
          · rw [seamMap_false_bar_not_mem G _ _ v j e (htime.symm ▸ hm) hv, vertMatch_apply,
              Bool.not_true]
            dsimp only [projStrand]; rw [hsub]
            refine ⟨(1 : ℤ), ?_⟩
            rw [zpow_one, loopPermOn_def (ω := ω) (S := S), Equiv.Perm.mul_apply,
              markMatching_val_apply, seamMap_false_bar_not_mem G _ _ v _ e hm hv, vertMatch_apply,
              Bool.not_true]
  · by_cases hj1 : j + 1 = k
    · rw [loopPermOn_def (ω := ω) (S := insert t S), Equiv.Perm.mul_apply, markMatching_val_apply,
        seamMap_true_none G _ _ v j (hj1.symm ▸ hk.symm ▸ ht_none), vertMatch_apply,
        Bool.not_false]
      dsimp only [projStrand]
      have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
      have hjv : j.val + 1 = k.val := by
        have hv := congrArg Fin.val hj1
        rw [fin_add_one_val] at hv
        split_ifs at hv with hlt
        · exact hv
        · exact absurd hv hk0.symm
      have hp : projFin t ht_not k (j + 1) = projFin t ht_not k j := by
        rw [hj1]; ext
        dsimp only [projFin]
        split_ifs <;> dsimp only <;> omega
      rw [hp]
    · have hadd := projFin_add_one t ht_not hk0 hj1
      have htime : timeAt (insert t S) (j + 1) = timeAt S (projFin t ht_not k j + 1) := by
        rw [← hadd]
        conv_lhs => rw [← insFin_projFin_of_ne t ht_not k hj1]
        exact timeAt_insert_insFin ht_not hk _
      dsimp only [projStrand]
      rw [loopPermOn_def (ω := ω) (S := insert t S), Equiv.Perm.mul_apply, markMatching_val_apply]
      cases hm : ω.mark (timeAt S (projFin t ht_not k j + 1)) with
      | none =>
        rw [seamMap_true_none G _ _ v j (htime.symm ▸ hm), vertMatch_apply, Bool.not_false]
        dsimp only [projStrand]; rw [hadd]
        refine ⟨(1 : ℤ), ?_⟩
        rw [zpow_one, loopPermOn_def (ω := ω) (S := S), Equiv.Perm.mul_apply,
          markMatching_val_apply, seamMap_true_none G _ _ v _ hm, vertMatch_apply, Bool.not_false]
      | some em =>
        rcases em with ⟨e, m⟩
        cases m
        · rw [seamMap_true_cross G _ _ v j e (htime.symm ▸ hm), vertMatch_apply, Bool.not_false]
          dsimp only [projStrand]; rw [hadd]
          refine ⟨(1 : ℤ), ?_⟩
          rw [zpow_one, loopPermOn_def (ω := ω) (S := S), Equiv.Perm.mul_apply,
            markMatching_val_apply, seamMap_true_cross G _ _ v _ e hm, vertMatch_apply,
            Bool.not_false]
        · by_cases hv : v ∈ e.1
          · rw [seamMap_true_bar_mem G _ _ v j e (htime.symm ▸ hm) hv, vertMatch_apply,
              Bool.not_true]
            dsimp only [projStrand]
            refine ⟨(1 : ℤ), ?_⟩
            rw [zpow_one, loopPermOn_def (ω := ω) (S := S), Equiv.Perm.mul_apply,
              markMatching_val_apply, seamMap_true_bar_mem G _ _ v _ e hm hv, vertMatch_apply,
              Bool.not_true]
          · rw [seamMap_true_bar_not_mem G _ _ v j e (htime.symm ▸ hm) hv, vertMatch_apply,
              Bool.not_false]
            dsimp only [projStrand]; rw [hadd]
            refine ⟨(1 : ℤ), ?_⟩
            rw [zpow_one, loopPermOn_def (ω := ω) (S := S), Equiv.Perm.mul_apply,
              markMatching_val_apply, seamMap_true_bar_not_mem G _ _ v _ e hm hv, vertMatch_apply,
              Bool.not_false]

private lemma self_sameCycle_embed_proj [DecidableEq UnitAddCircle] {V : Type*}
    {G : SimpleGraph V} (ω : TimedConfig G) {S : Finset UnitAddCircle} [NeZero S.card]
    {t : UnitAddCircle} (ht_not : t ∉ S) (ht_none : ω.mark t = none)
    {k : Fin (insert t S).card} [NeZero (insert t S).card]
    (hk0 : k.val ≠ 0) (hk : timeAt (insert t S) k = t)
    (q : HalfStrand V (insert t S).card) :
    (loopPermOn ω (insert t S)).SameCycle
      q (embedStrand t ht_not k (projStrand t ht_not k q)) := by
  have hcard : (insert t S).card = S.card + 1 := Finset.card_insert_of_notMem ht_not
  have hkpos : 0 < k.val := Nat.pos_of_ne_zero hk0
  rcases q with ⟨v, j, b⟩
  cases b
  · by_cases hjk : j = k
    · rcases hjk with rfl
      dsimp only [projStrand, embedStrand]
      refine ⟨(1 : ℤ), ?_⟩
      rw [zpow_one, loopPermOn_def (ω := ω) (S := insert t S), Equiv.Perm.mul_apply,
        markMatching_val_apply, seamMap_false_none G _ _ v j (hk.symm ▸ ht_none),
        vertMatch_apply, Bool.not_true]
      have hproj : projFin t ht_not j j = ⟨j.val - 1, by have := j.isLt; omega⟩ := by
        ext; dsimp only [projFin]
        by_cases hlt : j.val < j.val
        · exact absurd hlt (lt_irrefl _)
        · rw [dite_eq_right_iff.mpr fun h ↦ absurd h hlt]
      congr 2; ext
      rw [hproj, fin_sub_one_val, ite_eq_right_iff.mpr fun h ↦ absurd h hk0, insFin_val]
      simp only [show j.val - 1 < j.val by omega, ↓reduceIte]
    · dsimp only [projStrand, embedStrand]
      rw [insFin_projFin_of_ne t ht_not k hjk]
  · by_cases hj1 : j.val + 1 = k.val
    · have hjk : j + 1 = k := by
        ext; rw [fin_add_one_val]
        have hlt' : j.val + 1 < (insert t S).card := by have := k.isLt; omega
        simp only [hlt', ↓reduceIte]; exact hj1
      dsimp only [projStrand, embedStrand]
      have hproj : projFin t ht_not k j = ⟨j.val, by have := k.isLt; omega⟩ := by
        ext; dsimp only [projFin]
        have hlt : j.val < k.val := by omega
        simp only [hlt, ↓reduceDIte]
      have htop : insTop t ht_not k (projFin t ht_not k j) = k := by
        dsimp only [insTop]; rw [hproj]; simp only [hj1, ↓reduceIte]
      rw [htop]
      refine ⟨(1 : ℤ), ?_⟩
      rw [zpow_one, loopPermOn_def (ω := ω) (S := insert t S), Equiv.Perm.mul_apply,
        markMatching_val_apply, seamMap_true_none G _ _ v j (hjk.symm ▸ hk.symm ▸ ht_none),
        hjk, vertMatch_apply, Bool.not_false]
    · dsimp only [projStrand, embedStrand]
      have hne : j ≠ k → insTop t ht_not k (projFin t ht_not k j) = j := by
        intro hjk
        have hnot : (projFin t ht_not k j).val + 1 ≠ k.val := by
          dsimp only [projFin]
          have := Fin.val_ne_of_ne hjk
          split_ifs <;> dsimp only <;> omega
        dsimp only [insTop]
        rw [ite_eq_right_iff.mpr fun hc ↦ absurd hc hnot]
        exact insFin_projFin_of_ne t ht_not k hjk
      by_cases hjk : j = k
      · rcases hjk with rfl
        have hproj : projFin t ht_not j j = ⟨j.val - 1, by have := j.isLt; omega⟩ := by
          ext; dsimp only [projFin]
          have hlt : ¬ j.val < j.val := lt_irrefl _
          rw [dite_eq_right_iff.mpr fun h ↦ absurd h hlt]
        have htop : insTop t ht_not j (projFin t ht_not j j) = j := by
          dsimp only [insTop]; rw [hproj]
          simp only [show j.val - 1 + 1 = j.val by omega, ↓reduceIte]
        rw [htop]
      · rw [hne hjk]

private lemma sameCycle_insert_iff [DecidableEq UnitAddCircle] {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) {S : Finset UnitAddCircle} [NeZero S.card]
    (h0 : (0 : UnitAddCircle) ∈ S) {t : UnitAddCircle} (ht_not : t ∉ S)
    (ht_none : ω.mark t = none) {k : Fin (insert t S).card} [NeZero (insert t S).card]
    (hk : timeAt (insert t S) k = t) {a b : HalfStrand V S.card} :
    (loopPermOn ω S).SameCycle a b ↔
      (loopPermOn ω (insert t S)).SameCycle
        (embedStrand t ht_not k a) (embedStrand t ht_not k b) := by
  have hk0 : k.val ≠ 0 := by
    intro h
    have hk_eq : k = 0 := Fin.ext h
    subst hk_eq
    rw [timeAt_zero_of_zero_mem (Finset.mem_insert_of_mem h0)] at hk
    exact ht_not (hk ▸ h0)
  constructor
  · exact Equiv.Perm.SameCycle.map_of_forall_sameCycle_apply
      (loopPermOn_embedStrand_sameCycle ω ht_not ht_none hk0 hk)
  · intro h
    have h' := Equiv.Perm.SameCycle.map_of_forall_sameCycle_apply
      (loopPermOn_projStrand_sameCycle ω ht_not ht_none hk0 hk) h
    simpa only [projStrand_embedStrand t ht_not hk0] using h'

private lemma orbitCount_insert_eq [DecidableEq UnitAddCircle] {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) {S : Finset UnitAddCircle} [NeZero S.card]
    (h0 : (0 : UnitAddCircle) ∈ S) {t : UnitAddCircle} (ht_not : t ∉ S)
    (ht_none : ω.mark t = none) [NeZero (insert t S).card] :
    orbitCount (loopPermOn ω (insert t S)) = orbitCount (loopPermOn ω S) := by
  classical
  obtain ⟨k, hk⟩ := exists_timeAt_eq (Finset.mem_insert_self t S)
  have hk0 : k.val ≠ 0 := by
    intro h
    have hk_eq : k = 0 := Fin.ext h
    subst hk_eq
    rw [timeAt_zero_of_zero_mem (Finset.mem_insert_of_mem h0)] at hk
    exact ht_not (hk ▸ h0)
  let e : Quotient (Equiv.Perm.SameCycle.setoid (loopPermOn ω S)) ≃
      Quotient (Equiv.Perm.SameCycle.setoid (loopPermOn ω (insert t S))) :=
    { toFun := Quotient.lift (fun p ↦ ⟦embedStrand t ht_not k p⟧) fun p q h ↦
        Quotient.sound ((sameCycle_insert_iff ω h0 ht_not ht_none hk).1 h)
      invFun := Quotient.lift (fun q ↦ ⟦projStrand t ht_not k q⟧) fun p q h ↦
        Quotient.sound (Equiv.Perm.SameCycle.map_of_forall_sameCycle_apply
          (loopPermOn_projStrand_sameCycle ω ht_not ht_none hk0 hk) h)
      left_inv := fun x ↦ Quotient.inductionOn x fun p ↦ by
        simp [projStrand_embedStrand t ht_not hk0]
      right_inv := fun y ↦ Quotient.inductionOn y fun q ↦
        Quotient.sound (self_sameCycle_embed_proj ω ht_not ht_none hk0 hk q).symm }
  rw [orbitCount_def, orbitCount_def, Nat.card_congr e.symm]

private lemma sameCycle_loopPermOn_congr {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) {A B : Finset UnitAddCircle} (h : A = B)
    [NeZero A.card] [NeZero B.card] (p q : HalfStrand V A.card) :
    (loopPermOn ω A).SameCycle p q ↔
      (loopPermOn ω B).SameCycle
        (p.1, p.2.1.cast (congrArg Finset.card h), p.2.2)
        (q.1, q.2.1.cast (congrArg Finset.card h), q.2.2) := by
  subst h; rfl

/-- Refining `cutTimes ω` by inserting a mark at regular time `s ∉ ω.times` preserves the
`SameCycle` relations for the endpoints `(x, i, true)`, `(y, i, true)`, `(y, i, false)`. -/
theorem sameCycle_cutTimes_iff_refined {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (e : GraphEdge G) {s : UnitAddCircle} (hs : s ∉ ω.times)
    (m : LoopMark) {x y : V} (_he : e.1 = s(x, y))
    {k : Fin (cutTimes (ω.insertMark G e s m)).card}
    (hk : timeAt (cutTimes (ω.insertMark G e s m)) k = s) :
    let S' := cutTimes (ω.insertMark G e s m)
    ((loopPermOn ω S').SameCycle (x, k - 1, true) (y, k - 1, true) ↔
      (loopPermOn ω (cutTimes ω)).SameCycle
        (x, intervalOf (cutTimes ω) s, true) (y, intervalOf (cutTimes ω) s, true)) ∧
    ((loopPermOn ω S').SameCycle (x, k - 1, true) (y, k, false) ↔
      (loopPermOn ω (cutTimes ω)).SameCycle
        (x, intervalOf (cutTimes ω) s, true) (y, intervalOf (cutTimes ω) s, false)) := by
  classical
  let S' := cutTimes (ω.insertMark G e s m)
  have hS'_eq : S' = insert s (cutTimes ω) := by
    ext t; simp only [S', mem_cutTimes_iff, TimedConfig.times_insertMark, Finset.mem_insert]; tauto
  have hωs : ω.mark s = none := by
    by_contra h
    exact hs ((ω.mem_times_iff s).2 (Option.isSome_iff_ne_none.mpr h))
  have hstep_top : ∀ v : V, loopPermOn ω S' (v, k - 1, true) = (v, k, true) := by
    intro v
    rw [loopPermOn_def, Equiv.Perm.mul_apply, markMatching_val_apply,
      seamMap_true_none G S' ω.mark v (k - 1) (by rw [sub_add_cancel, hk, hωs]),
      sub_add_cancel, vertMatch_apply, Bool.not_false]
  have hstep_bot : ∀ v : V, loopPermOn ω S' (v, k, false) = (v, k - 1, false) := by
    intro v
    rw [loopPermOn_def, Equiv.Perm.mul_apply, markMatching_val_apply,
      seamMap_false_none G S' ω.mark v k (by rw [hk, hωs]), vertMatch_apply, Bool.not_true]
  have hsc_x : (loopPermOn ω S').SameCycle (x, k - 1, true) (x, k, true) :=
    ⟨(1 : ℤ), by rw [zpow_one]; exact hstep_top x⟩
  have hsc_y_t : (loopPermOn ω S').SameCycle (y, k - 1, true) (y, k, true) :=
    ⟨(1 : ℤ), by rw [zpow_one]; exact hstep_top y⟩
  by_cases hs0 : s = 0
  · subst hs0
    have hS' : S' = cutTimes ω := by
      simpa [Finset.insert_eq_of_mem (zero_mem_cutTimes ω)] using hS'_eq
    have hk0 : k = 0 := by
      apply timeAt_injective S'
      rw [hk, timeAt_zero_of_zero_mem (zero_mem_cutTimes _)]
    have hi0 : intervalOf (cutTimes ω) 0 = 0 := by
      have h0 : timeAt (cutTimes ω) 0 = 0 := timeAt_zero_of_zero_mem (zero_mem_cutTimes ω)
      simpa [h0] using intervalOf_timeAt (zero_mem_cutTimes ω) 0
    have hsc_x0 : (loopPermOn ω S').SameCycle (x, k - 1, true) (x, 0, true) :=
      hk0 ▸ hsc_x
    have hsc_y0 : (loopPermOn ω S').SameCycle (y, k - 1, true) (y, 0, true) :=
      hk0 ▸ hsc_y_t
    have hc1 := sameCycle_loopPermOn_congr ω hS' (x, 0, true) (y, 0, true)
    have hc2 := sameCycle_loopPermOn_congr ω hS' (x, 0, true) (y, 0, false)
    constructor
    · rw [hi0]
      exact ⟨fun h ↦ hc1.1 (hsc_x0.symm.trans (h.trans hsc_y0)),
        fun h ↦ hsc_x0.trans ((hc1.2 h).trans hsc_y0.symm)⟩
    · rw [hi0]
      exact ⟨fun h ↦ hc2.1 (hsc_x0.symm.trans (hk0 ▸ h)),
        fun h ↦ hsc_x0.trans (hk0 ▸ (hc2.2 h))⟩
  · have hs_not : s ∉ cutTimes ω := by simp [mem_cutTimes_iff, hs0, hs]
    have : NeZero (insert s (cutTimes ω)).card :=
      ⟨by rw [Finset.card_insert_of_notMem hs_not]; exact Nat.succ_ne_zero _⟩
    let eS : Fin S'.card ≃ Fin (insert s (cutTimes ω)).card :=
      finCongr (congrArg Finset.card hS'_eq)
    let k' : Fin (insert s (cutTimes ω)).card := eS k
    have hk' : timeAt (insert s (cutTimes ω)) k' = s := by
      have : ∀ (A B : Finset UnitAddCircle) (h : A = B) (i : Fin A.card),
          timeAt A i = timeAt B (i.cast (congrArg Finset.card h)) := by
        rintro A B rfl i; rfl
      exact (this S' (insert s (cutTimes ω)) hS'_eq k).symm.trans hk
    have hk'0 : k' ≠ 0 := by
      intro h; have := hk'
      rw [h, timeAt_zero_of_zero_mem (Finset.mem_insert_of_mem (zero_mem_cutTimes ω))] at this
      exact hs0 this.symm
    have hk'pos : 0 < k'.val := Nat.pos_of_ne_zero (Fin.val_ne_of_ne hk'0)
    have hcard_ins : (insert s (cutTimes ω)).card = (cutTimes ω).card + 1 :=
      Finset.card_insert_of_notMem hs_not
    have hk'lt_card : k'.val < (cutTimes ω).card + 1 := hcard_ins ▸ k'.isLt
    let kPrev : Fin (cutTimes ω).card := ⟨k'.val - 1, by omega⟩
    have hprev_sub : (k' - 1).val = k'.val - 1 := by
      rw [fin_sub_one_val, ite_eq_right_iff.mpr fun h ↦ absurd h hk'pos.ne']
    have hins_kPrev : insFin s hs_not k' kPrev = k' - 1 := by
      ext; rw [insFin_val, hprev_sub]
      have hlt : kPrev.val < k'.val := by dsimp [kPrev]; omega
      rw [ite_eq_left_iff.2 fun h ↦ absurd hlt h]
    have hi_eq : intervalOf (cutTimes ω) s = kPrev := by
      rw [intervalOf_eq_iff (zero_mem_cutTimes ω)]
      have htime_kPrev : timeAt (cutTimes ω) kPrev = timeAt (insert s (cutTimes ω)) (k' - 1) := by
        rw [← hins_kPrev]; exact (timeAt_insert_insFin hs_not hk' kPrev).symm
      constructor
      · rw [htime_kPrev]
        calc unitCoord (timeAt (insert s (cutTimes ω)) (k' - 1))
            ≤ unitCoord (timeAt (insert s (cutTimes ω)) k') :=
              (strictMono_unitCoord_timeAt _).monotone
                (Fin.le_def.2 (by rw [hprev_sub]; exact Nat.sub_le _ _))
          _ = unitCoord s := by rw [hk']
      · by_cases hi1 : kPrev + 1 = 0
        · exact Or.inl hi1
        · right
          have hk'lt : k'.val + 1 < (insert s (cutTimes ω)).card := by
            have hv := Fin.val_ne_of_ne hi1
            rw [fin_add_one_val] at hv
            by_cases hlt : kPrev.val + 1 < (cutTimes ω).card
            · dsimp [kPrev] at hlt; omega
            · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hlt] at hv; exact absurd rfl hv
          have hins_next : insFin s hs_not k' (kPrev + 1) = k' + 1 := by
            have hlt1 : kPrev.val + 1 < (cutTimes ω).card := by dsimp [kPrev]; omega
            have hlt2 : ¬ (kPrev + 1).val < k'.val := by
              rw [fin_add_one_val, ite_eq_left_iff.2 fun h ↦ absurd hlt1 h]
              dsimp [kPrev]; omega
            ext
            rw [insFin_val, ite_eq_right_iff.2 fun h ↦ absurd h hlt2, fin_add_one_val,
              fin_add_one_val, ite_eq_left_iff.2 fun h ↦ absurd hlt1 h,
              ite_eq_left_iff.2 fun h ↦ absurd hk'lt h]
            dsimp [kPrev]; omega
          have htime_next : timeAt (cutTimes ω) (kPrev + 1) =
              timeAt (insert s (cutTimes ω)) (k' + 1) := by
            rw [← hins_next]; exact (timeAt_insert_insFin hs_not hk' _).symm
          rw [htime_next]
          calc unitCoord s = unitCoord (timeAt (insert s (cutTimes ω)) k') := by rw [hk']
            _ < unitCoord (timeAt (insert s (cutTimes ω)) (k' + 1)) :=
              strictMono_unitCoord_timeAt _ (Fin.lt_def.2 (by
                rw [fin_add_one_val, ite_eq_left_iff.2 fun h ↦ absurd hk'lt h]
                exact Nat.lt_succ_self _))
    have hinsTop_kPrev : insTop s hs_not k' kPrev = k' := by
      dsimp only [insTop, kPrev]
      exact ite_eq_left_iff.mpr fun h ↦ absurd (by omega : k'.val - 1 + 1 = k'.val) h
    have hsc_y_f : (loopPermOn ω S').SameCycle (y, k, false) (y, k - 1, false) :=
      ⟨(1 : ℤ), by rw [zpow_one]; exact hstep_bot y⟩
    have hc1 := sameCycle_loopPermOn_congr ω hS'_eq (x, k, true) (y, k, true)
    have hc2 := sameCycle_loopPermOn_congr ω hS'_eq (x, k, true) (y, k - 1, false)
    have hcast_k : k.cast (congrArg Finset.card hS'_eq) = insTop s hs_not k' kPrev := by
      rw [hinsTop_kPrev]; rfl
    have hcast_ksub : (k - 1).cast (congrArg Finset.card hS'_eq) = insFin s hs_not k' kPrev := by
      rw [hins_kPrev]; ext
      have hk0' : k.val ≠ 0 := fun h ↦ hk'0 (Fin.ext (by simpa [k', eS] using h))
      rw [Fin.val_cast, fin_sub_one_val, ite_eq_right_iff.mpr fun h ↦ absurd h hk0']
      simpa [k', eS] using hprev_sub.symm
    have h1_emb := (sameCycle_insert_iff ω (zero_mem_cutTimes ω) hs_not hωs hk'
      (a := (x, kPrev, true)) (b := (y, kPrev, true)))
    have h2_emb := (sameCycle_insert_iff ω (zero_mem_cutTimes ω) hs_not hωs hk'
      (a := (x, kPrev, true)) (b := (y, kPrev, false)))
    dsimp only [embedStrand] at h1_emb h2_emb
    constructor
    · rw [hi_eq]
      constructor
      · intro h
        have h' := hc1.1 (hsc_x.symm.trans (h.trans hsc_y_t))
        rw [hcast_k] at h'
        exact h1_emb.2 h'
      · intro h
        have h' := h1_emb.1 h
        rw [← hcast_k] at h'
        exact hsc_x.trans ((hc1.2 h').trans hsc_y_t.symm)
    · rw [hi_eq]
      constructor
      · intro h
        have h' := hc2.1 (hsc_x.symm.trans (h.trans hsc_y_f))
        rw [hcast_k, hcast_ksub] at h'
        exact h2_emb.2 h'
      · intro h
        have h' := h2_emb.1 h
        rw [← hcast_k, ← hcast_ksub] at h'
        exact hsc_x.trans ((hc2.2 h').trans hsc_y_f.symm)

end CutInsert

private lemma orbitCount_loopPermOn_congr {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) {A B : Finset UnitAddCircle} (h : A = B)
    [NeZero A.card] [NeZero B.card] :
    orbitCount (loopPermOn ω A) = orbitCount (loopPermOn ω B) := by
  subst h; rfl

/-- Refining `cutTimes ω` to any finite superset `S` preserves `orbitCount (loopPermOn ω S) / 2`. -/
theorem loopCount_eq_orbitCount_div_two_of_subset {V : Type*} {G : SimpleGraph V}
    (ω : TimedConfig G) (S : Finset UnitAddCircle) [NeZero S.card]
    (hsub : cutTimes ω ⊆ S) :
    orbitCount (loopPermOn ω S) / 2 = loopCount ω := by
  classical
  have haux : ∀ T : Finset UnitAddCircle,
      ∀ [NeZero (T ∪ cutTimes ω).card],
      orbitCount (loopPermOn ω (T ∪ cutTimes ω)) =
        orbitCount (loopPermOn ω (cutTimes ω)) := by
    intro T
    induction T using Finset.induction_on with
    | empty =>
      intro _
      exact orbitCount_loopPermOn_congr ω (Finset.empty_union _)
    | @insert t T ht ih =>
      intro _
      by_cases hmem : t ∈ T ∪ cutTimes ω
      · have heq : insert t T ∪ cutTimes ω = T ∪ cutTimes ω := by
          ext x
          simp only [Finset.mem_union, Finset.mem_insert]
          rcases Finset.mem_union.1 hmem with ht' | hc' <;>
            exact ⟨by rintro ((rfl | hx) | hx) <;> tauto, fun hx ↦ by tauto⟩
        have : NeZero (T ∪ cutTimes ω).card :=
          ⟨Finset.card_ne_zero.mpr ⟨0, Finset.mem_union_right _ (zero_mem_cutTimes ω)⟩⟩
        exact (orbitCount_loopPermOn_congr ω heq).trans ih
      · have ht_not_cut : t ∉ cutTimes ω := fun h ↦ hmem (Finset.mem_union_right _ h)
        have ht_not_times : t ∉ ω.times := fun h ↦ ht_not_cut (times_subset_cutTimes ω h)
        have ht_none : ω.mark t = none := by
          by_contra h
          have hsome : (ω.mark t).isSome := Option.isSome_iff_ne_none.mpr h
          exact ht_not_times ((ω.mem_times_iff t).2 hsome)
        have h0 : (0 : UnitAddCircle) ∈ T ∪ cutTimes ω :=
          Finset.mem_union_right _ (zero_mem_cutTimes ω)
        have : NeZero (T ∪ cutTimes ω).card := ⟨Finset.card_ne_zero.mpr ⟨0, h0⟩⟩
        have heq : insert t T ∪ cutTimes ω = insert t (T ∪ cutTimes ω) := Finset.insert_union t T _
        have : NeZero (insert t (T ∪ cutTimes ω)).card :=
          ⟨Finset.card_ne_zero.mpr ⟨0, Finset.mem_insert_of_mem h0⟩⟩
        exact (orbitCount_loopPermOn_congr ω heq).trans
          ((orbitCount_insert_eq ω h0 hmem ht_none).trans ih)
  have hunion : (S \ cutTimes ω) ∪ cutTimes ω = S := Finset.sdiff_union_of_subset hsub
  have : NeZero ((S \ cutTimes ω) ∪ cutTimes ω).card := ⟨by rw [hunion]; exact NeZero.ne S.card⟩
  have heq : orbitCount (loopPermOn ω S) = orbitCount (loopPermOn ω (cutTimes ω)) :=
    (orbitCount_loopPermOn_congr ω hunion.symm).trans (haux (S \ cutTimes ω))
  rw [heq, loopCount_def]

end

end Papers.arxiv_2604_20514
