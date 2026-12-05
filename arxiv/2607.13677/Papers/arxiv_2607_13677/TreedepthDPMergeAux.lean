module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi-Jun Chang, Yi-Xuan Lee, Meng-Tsung Tsai,
   "Local Certification of Vertex and Edge Connectivity", arXiv:2607.13677,
   https://arxiv.org/abs/2607.13677. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_13677.TreedepthDPBase

/-!
# Treedepth Dynamic Programming: Child-Merge Structural Lemmas

This module provides the computable child-merge verification predicate `CheckMergeChildrenDP` and
the core merge/split lemmas powering `lem_merge_children` (`main.tex:1102-1214`):

- `mergePartialSol_valid`: merging valid partial solutions on disjoint, non-adjacent child regions
  preserves `IsValidPartialSol`;
- `split_valid_partialSol`: decomposing a valid partial solution on `Int₁ ∪ Int₂` into a canonical
  `IsSublistPartition` and valid partial solutions on `Int₁` and `Int₂`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

section DPMergeAux

variable {V : Type*} {G : SimpleGraph V}

/-- Locally checkable child-merge specification (`main.tex:1102-1214`):
`T` is a valid merge of `T₁` (first `i - 1` children) and `T₂` (child `i`), using boundary
`info : LocalAncInfo α t`. -/
structure CheckMergeChildrenDP {α : Type*} [DecidableEq α] {t : ℕ}
    (info : LocalAncInfo α t) (T₁ T₂ T : DPTable α t) : Prop where
  /-- Every stored entry comes from merging valid entries on a sublist partition, capped at `dpTau`
  with distinct slots. -/
  entries_valid : ∀ sd : StateDesc t,
    (T.entries sd).length ≤ dpTau ∧
    ((T.entries sd).map PartialSol.slot).Nodup ∧
    ∀ Q ∈ T.entries sd,
      sd.2.Sublist (patternIntervals sd.1) ∧
      ∃ J₁ J₂, IsSublistPartition sd.2 J₁ J₂ ∧
        ∃ Q₁ ∈ T₁.entries (sd.1, J₁), ∃ Q₂ ∈ T₂.entries (sd.1, J₂),
          Q = mergePartialSol info Q₁ Q₂
  /-- Coverage of merged pairs up to the `dpTau` cap. -/
  entries_cov : ∀ (π : CyclePattern t) (J J₁ J₂ : List (ℕ × ℕ)),
    J.Sublist (patternIntervals π) → IsSublistPartition J J₁ J₂ →
    (T.entries (π, J)).length = dpTau ∨
    ∀ Q₁ ∈ T₁.entries (π, J₁), ∀ Q₂ ∈ T₂.entries (π, J₂),
      ∃ Q ∈ T.entries (π, J), Q.slot = (mergePartialSol info Q₁ Q₂).slot
  /-- Monotonicity against `T₁.ell`. -/
  ell_le_left : T.ell ≤ T₁.ell
  /-- Monotonicity against `T₂.ell`. -/
  ell_le_right : T.ell ≤ T₂.ell
  /-- Cap `T.ell ≤ 10`. -/
  ell_le_ten : T.ell ≤ 10
  /-- Minimality against all complete non-facial merged cycles. -/
  ell_complete : ∀ (π : CyclePattern t) (J₁ J₂ : List (ℕ × ℕ)),
    IsSublistPartition (patternIntervals π) J₁ J₂ →
    ∀ Q₁ ∈ T₁.entries (π, J₁), ∀ Q₂ ∈ T₂.entries (π, J₂),
      let Q := mergePartialSol info Q₁ Q₂
      (∀ k < π.len, (Q.slot[k]?.join).isSome) →
      isNonFacialComplete Q = true → T.ell ≤ π.len
  /-- Witness whenever `T.ell < min T₁.ell T₂.ell`. -/
  ell_sound : T.ell < min T₁.ell T₂.ell →
    ∃ (π : CyclePattern t) (J₁ J₂ : List (ℕ × ℕ)),
      IsSublistPartition (patternIntervals π) J₁ J₂ ∧
      ∃ Q₁ ∈ T₁.entries (π, J₁), ∃ Q₂ ∈ T₂.entries (π, J₂),
        let Q := mergePartialSol info Q₁ Q₂
        (∀ k < π.len, (Q.slot[k]?.join).isSome) ∧
        isNonFacialComplete Q = true ∧ π.len = T.ell

/-- Merging two valid partial solutions on disjoint, non-adjacent internal regions `Int₁, Int₂`
yields a valid partial solution on `Int₁ ∪ Int₂`. -/
theorem mergePartialSol_valid {M : PlanarMap G} {t : ℕ}
    {anc : Fin t → V ⊕ Face M} {Int₁ Int₂ : Set (V ⊕ Face M)}
    (hdisj_anc₁ : Disjoint (Set.range anc) Int₁)
    (hdisj_anc₂ : Disjoint (Set.range anc) Int₂)
    (hdisj_int : Disjoint Int₁ Int₂)
    (hno_edge : ∀ x ∈ Int₁, ∀ y ∈ Int₂, ¬ (augRadialGraph M).Adj x y)
    {π : CyclePattern t} {J J₁ J₂ : List (ℕ × ℕ)}
    (hJsub : J.Sublist (patternIntervals π))
    (hpart : IsSublistPartition J J₁ J₂)
    {Q₁ Q₂ : PartialSol (V ⊕ Face M)}
    (hQ₁ : IsValidPartialSol M anc Int₁ π J₁ Q₁)
    (hQ₂ : IsValidPartialSol M anc Int₂ π J₂ Q₂) :
    IsValidPartialSol M anc (Int₁ ∪ Int₂) π J
      (mergePartialSol (planarLocalAncInfo M anc) Q₁ Q₂) := by
  classical
  let info := planarLocalAncInfo M anc
  let Q := mergePartialSol info Q₁ Q₂
  obtain ⟨hl1, hcl1, hp1, hnd1, hrad1, hch1, hcd1⟩ := hQ₁
  obtain ⟨hl2, hcl2, hp2, hnd2, hrad2, hch2, hcd2⟩ := hQ₂
  have hm := π.len_bounds
  have hQlen : Q.slot.length = π.len := by simp [Q, mergePartialSol_slot, hl1]
  have hQclen : Q.tripleCands.length = π.len := by simp [Q, mergePartialSol_tripleCands, hl1]
  have hQslot : ∀ (k : ℕ) (hk : k < π.len),
      Q.slot[k]?.join =
        match Q₁.slot[k]?.join with | some x => some x | none => Q₂.slot[k]?.join := by
    intro k hk
    simp only [Q, mergePartialSol_slot, hl1, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.join_some]
    cases Q₁.slot[k]?.join <;> rfl
  have hagree : ∀ (k : ℕ) (hk : k < π.len),
      (Q₁.slot[k]?.join = none ∨ Q₂.slot[k]?.join = none ∨
        ∃ i : Fin t, π.seq[k]'hk = some i ∧ Q₁.slot[k]?.join = some (anc i) ∧
          Q₂.slot[k]?.join = some (anc i)) := by
    intro k hk
    have p1 := hp1 k hk; have p2 := hp2 k hk
    cases hseq : π.seq[k]'hk with
    | some i => rw [hseq] at p1 p2; exact Or.inr (Or.inr ⟨i, rfl, p1, p2⟩)
    | none =>
      rw [hseq] at p1 p2
      by_cases h1 : ∃ I ∈ J₁, isInternalSlotOf π.len I k = true
      · have h2 : ¬ ∃ I ∈ J₂, isInternalSlotOf π.len I k = true := by
          rintro ⟨I₂, hI₂, hI₂k⟩
          obtain ⟨I₁, hI₁, hI₁k⟩ := h1
          have hne : I₁ ≠ I₂ := fun heq ↦ hpart.disj I₁ hI₁ (heq ▸ hI₂)
          have hfalse := isPatternInterval_disjoint_internal
            (hJsub.subset (hpart.sub₁.subset hI₁)) (hJsub.subset (hpart.sub₂.subset hI₂)) hne hI₁k
          rw [hfalse] at hI₂k; simp at hI₂k
        rw [ite_eq_right h2] at p2; exact Or.inr (Or.inl p2)
      · rw [ite_eq_right h1] at p1; exact Or.inl p1
  have hplace : ∀ (k : ℕ) (hk : k < π.len),
      match π.seq[k]'hk with
      | some i => Q.slot[k]?.join = some (anc i)
      | none =>
        if ∃ I ∈ J, isInternalSlotOf π.len I k = true then
          ∃ w ∈ Int₁ ∪ Int₂, Q.slot[k]?.join = some w
        else Q.slot[k]?.join = none := by
    intro k hk
    rw [hQslot k hk]
    have p1 := hp1 k hk; have p2 := hp2 k hk
    cases hseq : π.seq[k]'hk with
    | some i => rw [hseq] at p1; rw [p1]
    | none =>
      rw [hseq] at p1 p2
      by_cases hJ : ∃ I ∈ J, isInternalSlotOf π.len I k = true
      · rw [ite_eq_left hJ]
        obtain ⟨I, hIJ, hIk⟩ := hJ
        rcases (hpart.mem_iff I).mp hIJ with h1 | h2
        · have hex1 : ∃ I ∈ J₁, isInternalSlotOf π.len I k = true := ⟨I, h1, hIk⟩
          rw [ite_eq_left hex1] at p1
          obtain ⟨w, hw, hweq⟩ := p1
          exact ⟨w, Or.inl hw, by rw [hweq]⟩
        · have hex2 : ∃ I ∈ J₂, isInternalSlotOf π.len I k = true := ⟨I, h2, hIk⟩
          have hnot1 : ¬ ∃ I ∈ J₁, isInternalSlotOf π.len I k = true := by
            rintro ⟨I₁, hI₁, hI₁k⟩
            have hne : I₁ ≠ I := fun heq ↦ hpart.disj I₁ hI₁ (heq ▸ h2)
            have hfalse := isPatternInterval_disjoint_internal
              (hJsub.subset (hpart.sub₁.subset hI₁)) (hJsub.subset hIJ) hne hI₁k
            rw [hfalse] at hIk; simp at hIk
          rw [ite_eq_right hnot1] at p1; rw [ite_eq_left hex2] at p2
          obtain ⟨w, hw, hweq⟩ := p2
          exact ⟨w, Or.inr hw, by rw [p1, hweq]⟩
      · rw [ite_eq_right hJ]
        have hnot1 : ¬ ∃ I ∈ J₁, isInternalSlotOf π.len I k = true := fun ⟨I, h1, hIk⟩ ↦
          hJ ⟨I, hpart.sub₁.subset h1, hIk⟩
        have hnot2 : ¬ ∃ I ∈ J₂, isInternalSlotOf π.len I k = true := fun ⟨I, h2, hIk⟩ ↦
          hJ ⟨I, hpart.sub₂.subset h2, hIk⟩
        rw [ite_eq_right hnot1] at p1; rw [ite_eq_right hnot2] at p2
        rw [p1, p2]
  have hfrom : ∀ (k : ℕ) (hk : k < π.len) (x : V ⊕ Face M), Q.slot[k]?.join = some x →
      (Q₁.slot[k]?.join = some x ∧ Q₂.slot[k]?.join = some x ∧ x ∈ Set.range anc) ∨
      (Q₁.slot[k]?.join = some x ∧ Q₂.slot[k]?.join = none ∧ x ∈ Int₁) ∨
      (Q₁.slot[k]?.join = none ∧ Q₂.slot[k]?.join = some x ∧ x ∈ Int₂) := by
    intro k hk x hx
    rw [hQslot k hk] at hx
    rcases hagree k hk with h1 | h2 | ⟨i, hseq, h1, h2⟩
    · rw [h1] at hx
      have p2 := hp2 k hk
      cases hs : π.seq[k]'hk with
      | some i =>
        have p1 := hp1 k hk; rw [hs, h1] at p1; simp at p1
      | none =>
        rw [hs] at p2
        split_ifs at p2 with hex2
        · obtain ⟨w, hw, hweq⟩ := p2
          dsimp only at hx
          rw [hx] at hweq; exact Or.inr (Or.inr ⟨h1, hx, (Option.some.inj hweq) ▸ hw⟩)
        · rw [p2] at hx; simp at hx
    · cases h1 : Q₁.slot[k]?.join with
      | none => rw [h1, h2] at hx; simp at hx
      | some y =>
        rw [h1] at hx; have hyx : y = x := Option.some.inj hx; subst hyx
        have p1 := hp1 k hk
        cases hs : π.seq[k]'hk with
        | some i => have p2 := hp2 k hk; rw [hs, h2] at p2; simp at p2
        | none =>
          rw [hs] at p1
          split_ifs at p1 with hex1
          · obtain ⟨w, hw, hweq⟩ := p1
            rw [h1] at hweq; exact Or.inr (Or.inl ⟨rfl, h2, (Option.some.inj hweq) ▸ hw⟩)
          · rw [p1] at h1; simp at h1
    · rw [h1] at hx; have : anc i = x := Option.some.inj hx; subst this
      exact Or.inl ⟨h1, h2, ⟨i, rfl⟩⟩
  have hnodup : (Q.slot.filterMap id).Nodup := by
    have hinj_slot : ∀ (a b : ℕ) (ha : a < Q.slot.length) (hb : b < Q.slot.length)
        (x : V ⊕ Face M), Q.slot[a]'ha = some x → Q.slot[b]'hb = some x → a = b := by
      intro a b ha hb x hxa hxb
      have ha' : a < π.len := by omega
      have hb' : b < π.len := by omega
      have gxa : Q.slot[a]?.join = some x := by rw [List.getElem?_eq_getElem ha, hxa]; rfl
      have gxb : Q.slot[b]?.join = some x := by rw [List.getElem?_eq_getElem hb, hxb]; rfl
      rcases hfrom a ha' x gxa with ⟨h1a, _, hra⟩ | ⟨h1a, _, hi1a⟩ | ⟨_, h2a, hi2a⟩ <;>
        rcases hfrom b hb' x gxb with ⟨h1b, _, hrb⟩ | ⟨h1b, _, hi1b⟩ | ⟨_, h2b, hi2b⟩
      · exact slot_getElem_inj_of_filterMap_nodup hnd1 (by omega) (by omega) h1a h1b
      · exact (Set.disjoint_left.mp hdisj_anc₁ hra hi1b).elim
      · exact (Set.disjoint_left.mp hdisj_anc₂ hra hi2b).elim
      · exact (Set.disjoint_left.mp hdisj_anc₁ hrb hi1a).elim
      · exact slot_getElem_inj_of_filterMap_nodup hnd1 (by omega) (by omega) h1a h1b
      · exact (Set.disjoint_left.mp hdisj_int hi1a hi2b).elim
      · exact (Set.disjoint_left.mp hdisj_anc₂ hrb hi2a).elim
      · exact (Set.disjoint_left.mp hdisj_int hi1b hi2a).elim
      · exact slot_getElem_inj_of_filterMap_nodup hnd2 (by omega) (by omega) h2a h2b
    suffices ∀ L : List (Option (V ⊕ Face M)),
        (∀ (a b : ℕ) (ha : a < L.length) (hb : b < L.length) (x : V ⊕ Face M),
          L[a]'ha = some x → L[b]'hb = some x → a = b) → (L.filterMap id).Nodup from
      this Q.slot hinj_slot
    intro L
    induction L with
    | nil => intro _; simp
    | cons hd tl ih =>
      intro h
      have htl : (tl.filterMap id).Nodup := ih fun a b ha hb x hxa hxb ↦
        Nat.succ.inj (h (a + 1) (b + 1) (Nat.succ_lt_succ ha) (Nat.succ_lt_succ hb) x hxa hxb)
      cases hd with
      | none => simpa using htl
      | some x =>
        simp only [List.filterMap_cons, id_eq, List.nodup_cons]
        refine ⟨fun hmem ↦ ?_, htl⟩
        obtain ⟨o, ho, hoid⟩ := List.mem_filterMap.mp hmem
        cases o with
        | none => simp at hoid
        | some y =>
          have : y = x := Option.some.inj hoid; subst this
          obtain ⟨j, hj, htlj⟩ := List.getElem_of_mem ho
          have := h 0 (j + 1) (Nat.zero_lt_succ _) (Nat.succ_lt_succ hj) y rfl htlj
          omega
  have hrad : ∀ (k : ℕ) (hk : k < π.len) (x y : V ⊕ Face M),
      Q.slot[k]?.join = some x → Q.slot[(k + 1) % π.len]?.join = some y →
      (radialGraph M).Adj x y := by
    intro k hk x y hx hy
    have hk1 : (k + 1) % π.len < π.len := Nat.mod_lt _ (by omega)
    rcases hfrom k hk x hx with ⟨hx1, hx2, _⟩ | ⟨hx1, _, hxi1⟩ | ⟨_, hx2, hxi2⟩ <;>
      rcases hfrom ((k + 1) % π.len) hk1 y hy with
        ⟨hy1, hy2, _⟩ | ⟨hy1, _, hyi1⟩ | ⟨_, hy2, hyi2⟩
    · exact hrad1 k hk x y hx1 hy1
    · exact hrad1 k hk x y hx1 hy1
    · exact hrad2 k hk x y hx2 hy2
    · exact hrad1 k hk x y hx1 hy1
    · exact hrad1 k hk x y hx1 hy1
    · exfalso
      have p1 := hp1 k hk; have p2 := hp2 ((k + 1) % π.len) hk1
      cases hs1 : π.seq[k]'hk with
      | some i =>
        rw [hs1] at p1
        exact Set.disjoint_left.mp hdisj_anc₁ ⟨i, Option.some.inj (p1.symm.trans hx1)⟩ hxi1
      | none =>
        cases hs2 : π.seq[(k + 1) % π.len]'hk1 with
        | some i =>
          rw [hs2] at p2
          exact Set.disjoint_left.mp hdisj_anc₂ ⟨i, Option.some.inj (p2.symm.trans hy2)⟩ hyi2
        | none =>
          rw [hs1] at p1; rw [hs2] at p2
          have hex1 : ∃ I ∈ J₁, isInternalSlotOf π.len I k = true := by
            by_contra hn; rw [ite_eq_right hn] at p1; rw [p1] at hx1; simp at hx1
          have hex2 : ∃ I ∈ J₂, isInternalSlotOf π.len I ((k + 1) % π.len) = true := by
            by_contra hn; rw [ite_eq_right hn] at p2; rw [p2] at hy2; simp at hy2
          obtain ⟨I₁, hI₁, hI₁k⟩ := hex1
          obtain ⟨I₂, hI₂, hI₂k⟩ := hex2
          obtain ⟨s₁, hs₁0, hs₁l, hks₁⟩ := isInternalSlotOf_eq_true.mp hI₁k
          have sp1 := (isPatternInterval_iff π I₁).mp
            ((mem_patternIntervals_iff π).mp (hJsub.subset (hpart.sub₁.subset hI₁)))
          have hmod_next : (I₁.1 + (s₁ + 1)) % π.len = (k + 1) % π.len := by
            rw [← add_assoc, Nat.add_mod (I₁.1 + s₁) 1, hks₁,
              Nat.mod_eq_of_lt (by omega : 1 < π.len)]
          by_cases hlast : s₁ + 1 = I₁.2
          · have hsm := sp1.2.2.2.2.1
            rw [← hlast, hmod_next, List.getElem?_eq_getElem hk1, hs2] at hsm; simp at hsm
          · have hI₁_next : isInternalSlotOf π.len I₁ ((k + 1) % π.len) = true :=
              isInternalSlotOf_eq_true.mpr ⟨s₁ + 1, by omega, by omega, hmod_next⟩
            have hne : I₁ ≠ I₂ := fun heq ↦ hpart.disj I₁ hI₁ (heq ▸ hI₂)
            have hf := isPatternInterval_disjoint_internal
              (hJsub.subset (hpart.sub₁.subset hI₁)) (hJsub.subset (hpart.sub₂.subset hI₂))
              hne hI₁_next
            rw [hf] at hI₂k; simp at hI₂k
    · exact hrad2 k hk x y hx2 hy2
    · exfalso
      have p2 := hp2 k hk; have p1 := hp1 ((k + 1) % π.len) hk1
      cases hs2 : π.seq[k]'hk with
      | some i =>
        rw [hs2] at p2
        exact Set.disjoint_left.mp hdisj_anc₂ ⟨i, Option.some.inj (p2.symm.trans hx2)⟩ hxi2
      | none =>
        cases hs1 : π.seq[(k + 1) % π.len]'hk1 with
        | some i =>
          rw [hs1] at p1
          exact Set.disjoint_left.mp hdisj_anc₁ ⟨i, Option.some.inj (p1.symm.trans hy1)⟩ hyi1
        | none =>
          rw [hs2] at p2; rw [hs1] at p1
          have hex2 : ∃ I ∈ J₂, isInternalSlotOf π.len I k = true := by
            by_contra hn; rw [ite_eq_right hn] at p2; rw [p2] at hx2; simp at hx2
          have hex1 : ∃ I ∈ J₁, isInternalSlotOf π.len I ((k + 1) % π.len) = true := by
            by_contra hn; rw [ite_eq_right hn] at p1; rw [p1] at hy1; simp at hy1
          obtain ⟨I₂, hI₂, hI₂k⟩ := hex2
          obtain ⟨I₁, hI₁, hI₁k⟩ := hex1
          obtain ⟨s₂, hs₂0, hs₂l, hks₂⟩ := isInternalSlotOf_eq_true.mp hI₂k
          have sp2 := (isPatternInterval_iff π I₂).mp
            ((mem_patternIntervals_iff π).mp (hJsub.subset (hpart.sub₂.subset hI₂)))
          have hmod_next : (I₂.1 + (s₂ + 1)) % π.len = (k + 1) % π.len := by
            rw [← add_assoc, Nat.add_mod (I₂.1 + s₂) 1, hks₂,
              Nat.mod_eq_of_lt (by omega : 1 < π.len)]
          by_cases hlast : s₂ + 1 = I₂.2
          · have hsm := sp2.2.2.2.2.1
            rw [← hlast, hmod_next, List.getElem?_eq_getElem hk1, hs1] at hsm; simp at hsm
          · have hI₂_next : isInternalSlotOf π.len I₂ ((k + 1) % π.len) = true :=
              isInternalSlotOf_eq_true.mpr ⟨s₂ + 1, by omega, by omega, hmod_next⟩
            have hne : I₂ ≠ I₁ := fun heq ↦ hpart.disj I₁ hI₁ (heq ▸ hI₂)
            have hf := isPatternInterval_disjoint_internal
              (hJsub.subset (hpart.sub₂.subset hI₂)) (hJsub.subset (hpart.sub₁.subset hI₁))
              hne hI₂_next
            rw [hf] at hI₁k; simp at hI₁k
    · exact hrad2 k hk x y hx2 hy2
  have hchord : ∀ (a b : ℕ) (_ : a < π.len) (_ : b < π.len) (u w : V),
      Q.slot[a]?.join = some (.inl u) → Q.slot[b]?.join = some (.inl w) → G.Adj u w →
      ((a + 2) % π.len = b ∨ (b + 2) % π.len = a) ∧
      (∀ f : Face M, (a + 2) % π.len = b →
        Q.slot[(a + 1) % π.len]?.join = some (.inr f) → EdgeIncidentFace M s(u, w) f) ∧
      (∀ f : Face M, (b + 2) % π.len = a →
        Q.slot[(b + 1) % π.len]?.join = some (.inr f) → EdgeIncidentFace M s(u, w) f) := by
    intro a b ha hb u w hua hwb hadj
    have hnoG12 : ∀ x ∈ Int₁, ∀ y ∈ Int₂, ∀ a' b' : V,
        x = .inl a' → y = .inl b' → ¬ G.Adj a' b' := fun x hx y hy a' b' h1 h2 hab' ↦
      hno_edge x hx y hy (by rw [h1, h2]; exact hab')
    have hside_mid : ∀ (k : ℕ) (hk : k < π.len) (u' w' : V) (f : Face M),
        (k + 2) % π.len < π.len →
        Q.slot[k]?.join = some (.inl u') → Q.slot[(k + 1) % π.len]?.join = some (.inr f) →
        Q.slot[(k + 2) % π.len]?.join = some (.inl w') →
        (Q₁.slot[k]?.join = some (.inl u') ∧ Q₁.slot[(k + 2) % π.len]?.join = some (.inl w') →
          Q₁.slot[(k + 1) % π.len]?.join = some (.inr f) ∨
          (Q₂.slot[k]?.join = some (.inl u') ∧ Q₂.slot[(k + 1) % π.len]?.join = some (.inr f) ∧
           Q₂.slot[(k + 2) % π.len]?.join = some (.inl w'))) ∧
        (Q₂.slot[k]?.join = some (.inl u') ∧ Q₂.slot[(k + 2) % π.len]?.join = some (.inl w') →
          Q₂.slot[(k + 1) % π.len]?.join = some (.inr f) ∨
          (Q₁.slot[k]?.join = some (.inl u') ∧ Q₁.slot[(k + 1) % π.len]?.join = some (.inr f) ∧
           Q₁.slot[(k + 2) % π.len]?.join = some (.inl w'))) := by
      intro k hk u' w' f hk2 hu' hf' hw'
      have hk1 : (k + 1) % π.len < π.len := Nat.mod_lt _ (by omega)
      have hrad_uf : (radialGraph M).Adj (.inl u') (.inr f) := hrad k hk _ _ hu' hf'
      have hrad_fw : (radialGraph M).Adj (.inr f) (.inl w') := by
        have hmod : ((k + 1) % π.len + 1) % π.len = (k + 2) % π.len := by
          rw [Nat.add_mod _ 1, Nat.mod_mod, ← Nat.add_mod]
        exact hrad ((k + 1) % π.len) hk1 _ _ hf' (by simpa [hmod] using hw')
      constructor
      · rintro ⟨hu1, hw1⟩
        rcases hfrom ((k + 1) % π.len) hk1 (.inr f) hf' with
            ⟨hf1, _, _⟩ | ⟨hf1, _, _⟩ | ⟨_, hf2, hfi2⟩
        · exact Or.inl hf1
        · exact Or.inl hf1
        · rcases hfrom k hk (.inl u') hu' with ⟨_, hu2, _⟩ | ⟨_, _, hui1⟩ | ⟨hnu1, _, _⟩
          · rcases hfrom ((k + 2) % π.len) hk2 (.inl w') hw' with
                ⟨_, hw2, _⟩ | ⟨_, _, hwi1⟩ | ⟨hnw1, _, _⟩
            · exact Or.inr ⟨hu2, hf2, hw2⟩
            · exact (hno_edge (.inl w') hwi1 (.inr f) hfi2
                (radialGraph_le_augRadialGraph M hrad_fw.symm)).elim
            · rw [hnw1] at hw1; simp at hw1
          · exact (hno_edge (.inl u') hui1 (.inr f) hfi2
              (radialGraph_le_augRadialGraph M hrad_uf)).elim
          · rw [hnu1] at hu1; simp at hu1
      · rintro ⟨hu2, hw2⟩
        rcases hfrom ((k + 1) % π.len) hk1 (.inr f) hf' with
            ⟨_, hf2, _⟩ | ⟨hf1, _, hfi1⟩ | ⟨_, hf2, _⟩
        · exact Or.inl hf2
        · rcases hfrom k hk (.inl u') hu' with ⟨hu1, _, _⟩ | ⟨_, hnu2, _⟩ | ⟨_, _, hui2⟩
          · rcases hfrom ((k + 2) % π.len) hk2 (.inl w') hw' with
                ⟨hw1, _, _⟩ | ⟨_, hnw2, _⟩ | ⟨_, _, hwi2⟩
            · exact Or.inr ⟨hu1, hf1, hw1⟩
            · rw [hnw2] at hw2; simp at hw2
            · exact (hno_edge (.inr f) hfi1 (.inl w') hwi2
                (radialGraph_le_augRadialGraph M hrad_fw)).elim
          · rw [hnu2] at hu2; simp at hu2
          · exact (hno_edge (.inr f) hfi1 (.inl u') hui2
              (radialGraph_le_augRadialGraph M hrad_uf.symm)).elim
        · exact Or.inl hf2
    rcases hfrom a ha (.inl u) hua with ⟨ha1, ha2, _⟩ | ⟨ha1, _, hai1⟩ | ⟨_, ha2, hai2⟩ <;>
      rcases hfrom b hb (.inl w) hwb with ⟨hb1, hb2, _⟩ | ⟨hb1, _, hbi1⟩ | ⟨_, hb2, hbi2⟩
    · obtain ⟨hd, hf1, hf2⟩ := hch1 a b ha hb u w ha1 hb1 hadj
      obtain ⟨_, hf1', hf2'⟩ := hch2 a b ha hb u w ha2 hb2 hadj
      refine ⟨hd, fun f hdist hf ↦ ?_, fun f hdist hf ↦ ?_⟩
      · rcases (hside_mid a ha u w f (Nat.mod_lt _ (by omega)) hua hf (by rwa [hdist])).1
            ⟨ha1, by rwa [hdist]⟩ with h1 | ⟨_, h2, _⟩
        · exact hf1 f hdist h1
        · exact hf1' f hdist h2
      · rcases (hside_mid b hb w u f (Nat.mod_lt _ (by omega)) hwb hf (by rwa [hdist])).1
            ⟨hb1, by rwa [hdist]⟩ with h1 | ⟨_, h2, _⟩
        · exact hf2 f hdist h1
        · exact hf2' f hdist h2
    · obtain ⟨hd, hf1, hf2⟩ := hch1 a b ha hb u w ha1 hb1 hadj
      refine ⟨hd, fun f hdist hf ↦ ?_, fun f hdist hf ↦ ?_⟩
      · rcases (hside_mid a ha u w f (Nat.mod_lt _ (by omega)) hua hf (by rwa [hdist])).1
            ⟨ha1, by rwa [hdist]⟩ with h1 | ⟨_, _, hw2⟩
        · exact hf1 f hdist h1
        · rw [hdist] at hw2
          rcases hfrom b hb (.inl w) hwb with ⟨_, _, hr⟩ | ⟨_, hn, _⟩ | ⟨_, _, hi2⟩
          · exact (Set.disjoint_left.mp hdisj_anc₁ hr hbi1).elim
          · rw [hn] at hw2; simp at hw2
          · exact (Set.disjoint_left.mp hdisj_int hbi1 hi2).elim
      · rcases (hside_mid b hb w u f (Nat.mod_lt _ (by omega)) hwb hf (by rwa [hdist])).1
            ⟨hb1, by rwa [hdist]⟩ with h1 | ⟨hw2, _, _⟩
        · exact hf2 f hdist h1
        · rcases hfrom b hb (.inl w) hwb with ⟨_, _, hr⟩ | ⟨_, hn, _⟩ | ⟨_, _, hi2⟩
          · exact (Set.disjoint_left.mp hdisj_anc₁ hr hbi1).elim
          · rw [hn] at hw2; simp at hw2
          · exact (Set.disjoint_left.mp hdisj_int hbi1 hi2).elim
    · obtain ⟨hd, hf1, hf2⟩ := hch2 a b ha hb u w ha2 hb2 hadj
      refine ⟨hd, fun f hdist hf ↦ ?_, fun f hdist hf ↦ ?_⟩
      · rcases (hside_mid a ha u w f (Nat.mod_lt _ (by omega)) hua hf (by rwa [hdist])).2
            ⟨ha2, by rwa [hdist]⟩ with h2 | ⟨_, _, hw1⟩
        · exact hf1 f hdist h2
        · rw [hdist] at hw1
          rcases hfrom b hb (.inl w) hwb with ⟨_, _, hr⟩ | ⟨_, _, hi1⟩ | ⟨hn, _, _⟩
          · exact (Set.disjoint_left.mp hdisj_anc₂ hr hbi2).elim
          · exact (Set.disjoint_left.mp hdisj_int hi1 hbi2).elim
          · rw [hn] at hw1; simp at hw1
      · rcases (hside_mid b hb w u f (Nat.mod_lt _ (by omega)) hwb hf (by rwa [hdist])).2
            ⟨hb2, by rwa [hdist]⟩ with h2 | ⟨hw1, _, _⟩
        · exact hf2 f hdist h2
        · rcases hfrom b hb (.inl w) hwb with ⟨_, _, hr⟩ | ⟨_, _, hi1⟩ | ⟨hn, _, _⟩
          · exact (Set.disjoint_left.mp hdisj_anc₂ hr hbi2).elim
          · exact (Set.disjoint_left.mp hdisj_int hi1 hbi2).elim
          · rw [hn] at hw1; simp at hw1
    · obtain ⟨hd, hf1, hf2⟩ := hch1 a b ha hb u w ha1 hb1 hadj
      refine ⟨hd, fun f hdist hf ↦ ?_, fun f hdist hf ↦ ?_⟩
      · rcases (hside_mid a ha u w f (Nat.mod_lt _ (by omega)) hua hf (by rwa [hdist])).1
            ⟨ha1, by rwa [hdist]⟩ with h1 | ⟨hu2, _, _⟩
        · exact hf1 f hdist h1
        · rcases hfrom a ha (.inl u) hua with ⟨_, _, hr⟩ | ⟨_, hn, _⟩ | ⟨_, _, hi2⟩
          · exact (Set.disjoint_left.mp hdisj_anc₁ hr hai1).elim
          · rw [hn] at hu2; simp at hu2
          · exact (Set.disjoint_left.mp hdisj_int hai1 hi2).elim
      · rcases (hside_mid b hb w u f (Nat.mod_lt _ (by omega)) hwb hf (by rwa [hdist])).1
            ⟨hb1, by rwa [hdist]⟩ with h1 | ⟨_, _, hu2⟩
        · exact hf2 f hdist h1
        · rw [hdist] at hu2
          rcases hfrom a ha (.inl u) hua with ⟨_, _, hr⟩ | ⟨_, hn, _⟩ | ⟨_, _, hi2⟩
          · exact (Set.disjoint_left.mp hdisj_anc₁ hr hai1).elim
          · rw [hn] at hu2; simp at hu2
          · exact (Set.disjoint_left.mp hdisj_int hai1 hi2).elim
    · obtain ⟨hd, hf1, hf2⟩ := hch1 a b ha hb u w ha1 hb1 hadj
      refine ⟨hd, fun f hdist hf ↦ ?_, fun f hdist hf ↦ ?_⟩
      · rcases (hside_mid a ha u w f (Nat.mod_lt _ (by omega)) hua hf (by rwa [hdist])).1
            ⟨ha1, by rwa [hdist]⟩ with h1 | ⟨hu2, _, _⟩
        · exact hf1 f hdist h1
        · rcases hfrom a ha (.inl u) hua with ⟨_, _, hr⟩ | ⟨_, hn, _⟩ | ⟨_, _, hi2⟩
          · exact (Set.disjoint_left.mp hdisj_anc₁ hr hai1).elim
          · rw [hn] at hu2; simp at hu2
          · exact (Set.disjoint_left.mp hdisj_int hai1 hi2).elim
      · rcases (hside_mid b hb w u f (Nat.mod_lt _ (by omega)) hwb hf (by rwa [hdist])).1
            ⟨hb1, by rwa [hdist]⟩ with h1 | ⟨_, _, hu2⟩
        · exact hf2 f hdist h1
        · rw [hdist] at hu2
          rcases hfrom a ha (.inl u) hua with ⟨_, _, hr⟩ | ⟨_, hn, _⟩ | ⟨_, _, hi2⟩
          · exact (Set.disjoint_left.mp hdisj_anc₁ hr hai1).elim
          · rw [hn] at hu2; simp at hu2
          · exact (Set.disjoint_left.mp hdisj_int hai1 hi2).elim
    · exact (hnoG12 (.inl u) hai1 (.inl w) hbi2 u w rfl rfl hadj).elim
    · obtain ⟨hd, hf1, hf2⟩ := hch2 a b ha hb u w ha2 hb2 hadj
      refine ⟨hd, fun f hdist hf ↦ ?_, fun f hdist hf ↦ ?_⟩
      · rcases (hside_mid a ha u w f (Nat.mod_lt _ (by omega)) hua hf (by rwa [hdist])).2
            ⟨ha2, by rwa [hdist]⟩ with h2 | ⟨hu1, _, _⟩
        · exact hf1 f hdist h2
        · rcases hfrom a ha (.inl u) hua with ⟨_, _, hr⟩ | ⟨_, _, hi1⟩ | ⟨hn, _, _⟩
          · exact (Set.disjoint_left.mp hdisj_anc₂ hr hai2).elim
          · exact (Set.disjoint_left.mp hdisj_int hi1 hai2).elim
          · rw [hn] at hu1; simp at hu1
      · rcases (hside_mid b hb w u f (Nat.mod_lt _ (by omega)) hwb hf (by rwa [hdist])).2
            ⟨hb2, by rwa [hdist]⟩ with h2 | ⟨_, _, hu1⟩
        · exact hf2 f hdist h2
        · rw [hdist] at hu1
          rcases hfrom a ha (.inl u) hua with ⟨_, _, hr⟩ | ⟨_, _, hi1⟩ | ⟨hn, _, _⟩
          · exact (Set.disjoint_left.mp hdisj_anc₂ hr hai2).elim
          · exact (Set.disjoint_left.mp hdisj_int hi1 hai2).elim
          · rw [hn] at hu1; simp at hu1
    · exact (hnoG12 (.inl w) hbi1 (.inl u) hai2 w u rfl rfl hadj.symm).elim
    · obtain ⟨hd, hf1, hf2⟩ := hch2 a b ha hb u w ha2 hb2 hadj
      refine ⟨hd, fun f hdist hf ↦ ?_, fun f hdist hf ↦ ?_⟩
      · rcases (hside_mid a ha u w f (Nat.mod_lt _ (by omega)) hua hf (by rwa [hdist])).2
            ⟨ha2, by rwa [hdist]⟩ with h2 | ⟨hu1, _, _⟩
        · exact hf1 f hdist h2
        · rcases hfrom a ha (.inl u) hua with ⟨_, _, hr⟩ | ⟨_, _, hi1⟩ | ⟨hn, _, _⟩
          · exact (Set.disjoint_left.mp hdisj_anc₂ hr hai2).elim
          · exact (Set.disjoint_left.mp hdisj_int hi1 hai2).elim
          · rw [hn] at hu1; simp at hu1
      · rcases (hside_mid b hb w u f (Nat.mod_lt _ (by omega)) hwb hf (by rwa [hdist])).2
            ⟨hb2, by rwa [hdist]⟩ with h2 | ⟨_, _, hu1⟩
        · exact hf2 f hdist h2
        · rw [hdist] at hu1
          rcases hfrom a ha (.inl u) hua with ⟨_, _, hr⟩ | ⟨_, _, hi1⟩ | ⟨hn, _, _⟩
          · exact (Set.disjoint_left.mp hdisj_anc₂ hr hai2).elim
          · exact (Set.disjoint_left.mp hdisj_int hi1 hai2).elim
          · rw [hn] at hu1; simp at hu1
  have hcands : ∀ (k : ℕ) (hk : k < π.len),
      match Q.slot[k]?.join, Q.slot[(k + 1) % π.len]?.join, Q.slot[(k + 2) % π.len]?.join with
      | some (.inl u), some (.inr f), some (.inl w) =>
        ∃ S : List (V ⊕ Face M), Q.tripleCands[k]?.join = some S ∧
          (∀ x ∈ S, ∃ g : Face M, x = .inr g) ∧
          (∀ g : Face M, .inr g ∈ S ↔ g ∈ StepCand M u f w)
      | _, _, _ => Q.tripleCands[k]?.join = none := by
    intro k hk
    have hk1 : (k + 1) % π.len < π.len := Nat.mod_lt _ (by omega)
    have hk2 : (k + 2) % π.len < π.len := Nat.mod_lt _ (by omega)
    have hQc : Q.tripleCands[k]?.join =
        match Q₁.tripleCands[k]?.join with
        | some S => some S
        | none =>
          match Q₂.tripleCands[k]?.join with
          | some S => some S
          | none =>
            match Q.slot[k]?.join, Q.slot[(k + 1) % π.len]?.join,
                Q.slot[(k + 2) % π.len]?.join with
            | some u, some f, some w =>
              if info.isVert u && !info.isVert f && info.isVert w then some [f] else none
            | _, _, _ => none := by
      dsimp only [Q]
      rw [mergePartialSol_tripleCands]
      simp only [hl1, List.getElem?_map, List.getElem?_range hk, Option.map_some,
        Option.join_some]
      cases Q₁.tripleCands[k]?.join <;> try rfl
      cases Q₂.tripleCands[k]?.join <;> try rfl
      cases (mergePartialSol info Q₁ Q₂).slot[k]?.join <;> try rfl
      cases (mergePartialSol info Q₁ Q₂).slot[(k + 1) % π.len]?.join <;> try rfl
      cases (mergePartialSol info Q₁ Q₂).slot[(k + 2) % π.len]?.join <;> rfl
    have hc1 := hcd1 k hk; have hc2 := hcd2 k hk
    cases h0 : Q.slot[k]?.join with
    | none =>
      have h01 : Q₁.slot[k]?.join = none := by
        rw [hQslot k hk] at h0
        cases h : Q₁.slot[k]?.join with
        | none => rfl
        | some _ => rw [h] at h0; simp at h0
      have h02 : Q₂.slot[k]?.join = none := by rw [hQslot k hk, h01] at h0; exact h0
      rw [h01] at hc1; rw [h02] at hc2
      rw [hQc, hc1, hc2, h0]
    | some x0 =>
      cases x0 with
      | inr f0 =>
        have h1n : Q₁.tripleCands[k]?.join = none := by
          cases hx : Q₁.slot[k]?.join with
          | none => rw [hx] at hc1; exact hc1
          | some y =>
            have : y = .inr f0 := by rw [hQslot k hk, hx] at h0; exact Option.some.inj h0
            rw [hx, this] at hc1; exact hc1
        have h2n : Q₂.tripleCands[k]?.join = none := by
          cases hx : Q₂.slot[k]?.join with
          | none => rw [hx] at hc2; exact hc2
          | some y =>
            have : y = .inr f0 := by
              rcases hfrom k hk (.inr f0) h0 with ⟨_, hy, _⟩ | ⟨_, hn, _⟩ | ⟨_, hy, _⟩
              · exact Option.some.inj (hx.symm.trans hy)
              · rw [hn] at hx; simp at hx
              · exact Option.some.inj (hx.symm.trans hy)
            rw [hx, this] at hc2; exact hc2
        rw [hQc, h1n, h2n, h0]
        cases Q.slot[(k + 1) % π.len]?.join <;> cases Q.slot[(k + 2) % π.len]?.join <;>
          simp [info, planarLocalAncInfo_isVert]
      | inl u =>
        cases h1 : Q.slot[(k + 1) % π.len]?.join with
        | none =>
          have h11 : Q₁.slot[(k + 1) % π.len]?.join = none := by
            rw [hQslot _ hk1] at h1
            cases h : Q₁.slot[(k + 1) % π.len]?.join with
            | none => rfl
            | some _ => rw [h] at h1; simp at h1
          have h12 : Q₂.slot[(k + 1) % π.len]?.join = none := by
            rw [hQslot _ hk1, h11] at h1; exact h1
          have h1n : Q₁.tripleCands[k]?.join = none := by
            cases h : Q₁.slot[k]?.join with
            | none => rw [h] at hc1; exact hc1
            | some a => cases a <;> rw [h, h11] at hc1 <;> exact hc1
          have h2n : Q₂.tripleCands[k]?.join = none := by
            cases h : Q₂.slot[k]?.join with
            | none => rw [h] at hc2; exact hc2
            | some a => cases a <;> rw [h, h12] at hc2 <;> exact hc2
          simp [hQc, h1n, h2n, h0, h1]
        | some x1 =>
          cases x1 with
          | inl v1 =>
            have h1n : Q₁.tripleCands[k]?.join = none := by
              cases h : Q₁.slot[k]?.join with
              | none => rw [h] at hc1; exact hc1
              | some a =>
                cases a with
                | inr _ => rw [h] at hc1; exact hc1
                | inl _ =>
                  cases hb : Q₁.slot[(k + 1) % π.len]?.join with
                  | none => rw [h, hb] at hc1; exact hc1
                  | some b =>
                    have : b = .inl v1 := by rw [hQslot _ hk1, hb] at h1; exact Option.some.inj h1
                    rw [h, hb, this] at hc1; exact hc1
            have h2n : Q₂.tripleCands[k]?.join = none := by
              cases h : Q₂.slot[k]?.join with
              | none => rw [h] at hc2; exact hc2
              | some a =>
                cases a with
                | inr _ => rw [h] at hc2; exact hc2
                | inl _ =>
                  cases hb : Q₂.slot[(k + 1) % π.len]?.join with
                  | none => rw [h, hb] at hc2; exact hc2
                  | some b =>
                    have : b = .inl v1 := by
                      rcases hfrom _ hk1 (.inl v1) h1 with ⟨_, hy, _⟩ | ⟨_, hn, _⟩ | ⟨_, hy, _⟩
                      · exact Option.some.inj (hb.symm.trans hy)
                      · rw [hn] at hb; simp at hb
                      · exact Option.some.inj (hb.symm.trans hy)
                    rw [h, hb, this] at hc2; exact hc2
            rw [hQc, h1n, h2n, h0, h1]
            cases Q.slot[(k + 2) % π.len]?.join <;> simp [info, planarLocalAncInfo_isVert]
          | inr f =>
            cases h2 : Q.slot[(k + 2) % π.len]?.join with
            | none =>
              have h21 : Q₁.slot[(k + 2) % π.len]?.join = none := by
                rw [hQslot _ hk2] at h2
                cases h : Q₁.slot[(k + 2) % π.len]?.join with
                | none => rfl
                | some _ => rw [h] at h2; simp at h2
              have h22 : Q₂.slot[(k + 2) % π.len]?.join = none := by
                rw [hQslot _ hk2, h21] at h2; exact h2
              have h1n : Q₁.tripleCands[k]?.join = none := by
                cases ha : Q₁.slot[k]?.join with
                | none => rw [ha] at hc1; exact hc1
                | some a => cases a with
                  | inr _ => rw [ha] at hc1; exact hc1
                  | inl _ => cases hb : Q₁.slot[(k + 1) % π.len]?.join with
                    | none => rw [ha, hb] at hc1; exact hc1
                    | some b => cases b <;> rw [ha, hb, h21] at hc1 <;> exact hc1
              have h2n : Q₂.tripleCands[k]?.join = none := by
                cases ha : Q₂.slot[k]?.join with
                | none => rw [ha] at hc2; exact hc2
                | some a => cases a with
                  | inr _ => rw [ha] at hc2; exact hc2
                  | inl _ => cases hb : Q₂.slot[(k + 1) % π.len]?.join with
                    | none => rw [ha, hb] at hc2; exact hc2
                    | some b => cases b <;> rw [ha, hb, h22] at hc2 <;> exact hc2
              simp [hQc, h1n, h2n, h0, h1, h2]
            | some x2 =>
              cases x2 with
              | inr f2 =>
                have h1n : Q₁.tripleCands[k]?.join = none := by
                  cases ha : Q₁.slot[k]?.join with
                  | none => rw [ha] at hc1; exact hc1
                  | some a => cases a with
                    | inr _ => rw [ha] at hc1; exact hc1
                    | inl _ => cases hb : Q₁.slot[(k + 1) % π.len]?.join with
                      | none => rw [ha, hb] at hc1; exact hc1
                      | some b => cases b with
                        | inl _ => rw [ha, hb] at hc1; exact hc1
                        | inr _ => cases hc : Q₁.slot[(k + 2) % π.len]?.join with
                          | none => rw [ha, hb, hc] at hc1; exact hc1
                          | some c =>
                            have : c = .inr f2 := by
                              rw [hQslot _ hk2, hc] at h2; exact Option.some.inj h2
                            rw [ha, hb, hc, this] at hc1; exact hc1
                have h2n : Q₂.tripleCands[k]?.join = none := by
                  cases ha : Q₂.slot[k]?.join with
                  | none => rw [ha] at hc2; exact hc2
                  | some a => cases a with
                    | inr _ => rw [ha] at hc2; exact hc2
                    | inl _ => cases hb : Q₂.slot[(k + 1) % π.len]?.join with
                      | none => rw [ha, hb] at hc2; exact hc2
                      | some b => cases b with
                        | inl _ => rw [ha, hb] at hc2; exact hc2
                        | inr _ => cases hc : Q₂.slot[(k + 2) % π.len]?.join with
                          | none => rw [ha, hb, hc] at hc2; exact hc2
                          | some c =>
                            have : c = .inr f2 := by
                              rcases hfrom _ hk2 (.inr f2) h2 with
                                  ⟨_, hy, _⟩ | ⟨_, hn, _⟩ | ⟨_, hy, _⟩
                              · exact Option.some.inj (hc.symm.trans hy)
                              · rw [hn] at hc; simp at hc
                              · exact Option.some.inj (hc.symm.trans hy)
                            rw [ha, hb, hc, this] at hc2; exact hc2
                simp [hQc, h1n, h2n, h0, h1, h2, info, planarLocalAncInfo_isVert]
              | inl w =>
                have hrad_uf := hrad k hk _ _ h0 h1
                have hrad_fw : (radialGraph M).Adj (.inr f) (.inl w) := by
                  have hmod : ((k + 1) % π.len + 1) % π.len = (k + 2) % π.len := by
                    rw [Nat.add_mod _ 1, Nat.mod_mod, ← Nat.add_mod]
                  exact hrad ((k + 1) % π.len) hk1 _ _ h1 (by simpa [hmod] using h2)
                rcases hfrom k hk (.inl u) h0 with
                    ⟨hu1, hu2, _⟩ | ⟨hu1, hnu2, hui1⟩ | ⟨hnu1, hu2, hui2⟩ <;>
                  rcases hfrom _ hk1 (.inr f) h1 with
                      ⟨hf1, hf2, _⟩ | ⟨hf1, hnf2, hfi1⟩ | ⟨hnf1, hf2, hfi2⟩ <;>
                  rcases hfrom _ hk2 (.inl w) h2 with
                      ⟨hw1, hw2, _⟩ | ⟨hw1, hnw2, hwi1⟩ | ⟨hnw1, hw2, hwi2⟩
                · rw [hu1, hf1, hw1] at hc1; obtain ⟨S, hS, hSi, hSiff⟩ := hc1
                  exact ⟨S, by rw [hQc, hS], hSi, hSiff⟩
                · rw [hu1, hf1, hw1] at hc1; obtain ⟨S, hS, hSi, hSiff⟩ := hc1
                  exact ⟨S, by rw [hQc, hS], hSi, hSiff⟩
                · rw [hu2, hf2, hw2] at hc2; rw [hu1, hf1, hnw1] at hc1
                  obtain ⟨S, hS, hSi, hSiff⟩ := hc2
                  exact ⟨S, by rw [hQc, hc1, hS], hSi, hSiff⟩
                · rw [hu1, hf1, hw1] at hc1; obtain ⟨S, hS, hSi, hSiff⟩ := hc1
                  exact ⟨S, by rw [hQc, hS], hSi, hSiff⟩
                · rw [hu1, hf1, hw1] at hc1; obtain ⟨S, hS, hSi, hSiff⟩ := hc1
                  exact ⟨S, by rw [hQc, hS], hSi, hSiff⟩
                · exact (hno_edge (.inr f) hfi1 (.inl w) hwi2
                    (radialGraph_le_augRadialGraph M hrad_fw)).elim
                · rw [hu2, hf2, hw2] at hc2; rw [hu1, hnf1] at hc1
                  obtain ⟨S, hS, hSi, hSiff⟩ := hc2
                  exact ⟨S, by rw [hQc, hc1, hS], hSi, hSiff⟩
                · exact (hno_edge (.inl w) hwi1 (.inr f) hfi2
                    (radialGraph_le_augRadialGraph M hrad_fw.symm)).elim
                · rw [hu2, hf2, hw2] at hc2; rw [hu1, hnf1] at hc1
                  obtain ⟨S, hS, hSi, hSiff⟩ := hc2
                  exact ⟨S, by rw [hQc, hc1, hS], hSi, hSiff⟩
                · rw [hu1, hf1, hw1] at hc1; obtain ⟨S, hS, hSi, hSiff⟩ := hc1
                  exact ⟨S, by rw [hQc, hS], hSi, hSiff⟩
                · rw [hu1, hf1, hw1] at hc1; obtain ⟨S, hS, hSi, hSiff⟩ := hc1
                  exact ⟨S, by rw [hQc, hS], hSi, hSiff⟩
                · rw [hu1, hf1, hnw1] at hc1; rw [hnu2] at hc2
                  refine ⟨[.inr f],
                    by simp [hQc, hc1, hc2, h0, h1, h2, info, planarLocalAncInfo_isVert],
                    by simp, fun g ↦ ?_⟩
                  rw [List.mem_singleton, Sum.inr.injEq, mem_stepCand_iff]
                  refine ⟨fun h ↦ Or.inl h, fun h ↦ ?_⟩
                  rcases h with h | ⟨hf_inc, _⟩
                  · exact h
                  · exfalso
                    obtain ⟨d, _, hedge⟩ := (edgeIncidentFace_iff M).mp hf_inc
                    have hadj : G.Adj u w := by
                      rcases Sym2.eq_iff.mp hedge with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
                      · exact h1' ▸ h2' ▸ d.adj
                      · exact h2' ▸ h1' ▸ d.adj.symm
                    exact hno_edge (.inl u) hui1 (.inl w) hwi2 hadj
                · rw [hu1, hf1, hw1] at hc1; obtain ⟨S, hS, hSi, hSiff⟩ := hc1
                  exact ⟨S, by rw [hQc, hS], hSi, hSiff⟩
                · rw [hu1, hf1, hw1] at hc1; obtain ⟨S, hS, hSi, hSiff⟩ := hc1
                  exact ⟨S, by rw [hQc, hS], hSi, hSiff⟩
                · exact (hno_edge (.inr f) hfi1 (.inl w) hwi2
                    (radialGraph_le_augRadialGraph M hrad_fw)).elim
                · exact (hno_edge (.inl u) hui1 (.inr f) hfi2
                    (radialGraph_le_augRadialGraph M hrad_uf)).elim
                · exact (hno_edge (.inl u) hui1 (.inr f) hfi2
                    (radialGraph_le_augRadialGraph M hrad_uf)).elim
                · exact (hno_edge (.inl u) hui1 (.inr f) hfi2
                    (radialGraph_le_augRadialGraph M hrad_uf)).elim
                · rw [hu2, hf2, hw2] at hc2; rw [hnu1] at hc1
                  obtain ⟨S, hS, hSi, hSiff⟩ := hc2
                  exact ⟨S, by rw [hQc, hc1, hS], hSi, hSiff⟩
                · rw [hnu1] at hc1; rw [hu2, hf2, hnw2] at hc2
                  refine ⟨[.inr f],
                    by simp [hQc, hc1, hc2, h0, h1, h2, info, planarLocalAncInfo_isVert],
                    by simp, fun g ↦ ?_⟩
                  rw [List.mem_singleton, Sum.inr.injEq, mem_stepCand_iff]
                  refine ⟨fun h ↦ Or.inl h, fun h ↦ ?_⟩
                  rcases h with h | ⟨hf_inc, _⟩
                  · exact h
                  · exfalso
                    obtain ⟨d, _, hedge⟩ := (edgeIncidentFace_iff M).mp hf_inc
                    have hadj : G.Adj w u := by
                      rcases Sym2.eq_iff.mp hedge with ⟨h1', h2'⟩ | ⟨h1', h2'⟩
                      · exact (h1' ▸ h2' ▸ d.adj).symm
                      · exact h2' ▸ h1' ▸ d.adj
                    exact hno_edge (.inl w) hwi1 (.inl u) hui2 hadj
                · rw [hu2, hf2, hw2] at hc2; rw [hnu1] at hc1
                  obtain ⟨S, hS, hSi, hSiff⟩ := hc2
                  exact ⟨S, by rw [hQc, hc1, hS], hSi, hSiff⟩
                · exact (hno_edge (.inr f) hfi1 (.inl u) hui2
                    (radialGraph_le_augRadialGraph M hrad_uf.symm)).elim
                · exact (hno_edge (.inr f) hfi1 (.inl u) hui2
                    (radialGraph_le_augRadialGraph M hrad_uf.symm)).elim
                · exact (hno_edge (.inr f) hfi1 (.inl u) hui2
                    (radialGraph_le_augRadialGraph M hrad_uf.symm)).elim
                · rw [hu2, hf2, hw2] at hc2; rw [hnu1] at hc1
                  obtain ⟨S, hS, hSi, hSiff⟩ := hc2
                  exact ⟨S, by rw [hQc, hc1, hS], hSi, hSiff⟩
                · exact (hno_edge (.inl w) hwi1 (.inr f) hfi2
                    (radialGraph_le_augRadialGraph M hrad_fw.symm)).elim
                · rw [hu2, hf2, hw2] at hc2; rw [hnu1] at hc1
                  obtain ⟨S, hS, hSi, hSiff⟩ := hc2
                  exact ⟨S, by rw [hQc, hc1, hS], hSi, hSiff⟩
  exact ⟨hQlen, hQclen, hplace, hnodup, hrad, hchord, hcands⟩

/-- Split a valid partial solution `Q` on `Int₁ ∪ Int₂` (when no edge of `augRadialGraph M`
crosses `Int₁` and `Int₂`) into a canonical `IsSublistPartition` `J = J₁ ⊎ J₂` and valid partial
solutions `Q₁, Q₂` on `Int₁` and `Int₂`. -/
theorem split_valid_partialSol {M : PlanarMap G} {t : ℕ}
    {anc : Fin t → V ⊕ Face M} {Int₁ Int₂ : Set (V ⊕ Face M)}
    (hno_edge : ∀ x ∈ Int₁, ∀ y ∈ Int₂, ¬ (augRadialGraph M).Adj x y)
    {π : CyclePattern t} {J : List (ℕ × ℕ)}
    (hJsub : J.Sublist (patternIntervals π))
    {Q : PartialSol (V ⊕ Face M)} (hQ : IsValidPartialSol M anc (Int₁ ∪ Int₂) π J Q) :
    ∃ J₁ J₂, IsSublistPartition J J₁ J₂ ∧
      ∃ Q₁ Q₂ : PartialSol (V ⊕ Face M),
        IsValidPartialSol M anc Int₁ π J₁ Q₁ ∧
        IsValidPartialSol M anc Int₂ π J₂ Q₂ ∧
        (mergePartialSol (planarLocalAncInfo M anc) Q₁ Q₂).slot = Q.slot := by
  classical
  obtain ⟨hslen, hclen, hplace, hnodup, hrad, hchord, hcands⟩ := hQ
  have hm := π.len_bounds
  have hI_side : ∀ I ∈ J,
      (∀ s : ℕ, 0 < s → s < I.2 → ∃ w ∈ Int₁, Q.slot[(I.1 + s) % π.len]?.join = some w) ∨
      (∀ s : ℕ, 0 < s → s < I.2 → ∃ w ∈ Int₂, Q.slot[(I.1 + s) % π.len]?.join = some w) := by
    intro I hIJ
    have sp := (isPatternInterval_iff π I).mp ((mem_patternIntervals_iff π).mp (hJsub.subset hIJ))
    have hI2 : 2 ≤ I.2 := sp.2.1
    have hstep_mem : ∀ s : ℕ, 0 < s → s < I.2 →
        ∃ w ∈ Int₁ ∪ Int₂, Q.slot[(I.1 + s) % π.len]?.join = some w := by
      intro s hs0 hsl
      have hk := Nat.mod_lt (I.1 + s) (by omega : 0 < π.len)
      have hp := hplace ((I.1 + s) % π.len) hk
      have hnone := sp.2.2.2.2.2 s hsl hs0
      rw [List.getElem?_eq_getElem hk] at hnone
      cases hseq : π.seq[(I.1 + s) % π.len]'hk with
      | some _ => rw [hseq] at hnone; simp at hnone
      | none =>
        rw [hseq] at hp
        have hex : ∃ I' ∈ J, isInternalSlotOf π.len I' ((I.1 + s) % π.len) = true :=
          ⟨I, hIJ, isInternalSlotOf_eq_true.mpr ⟨s, hs0, hsl, rfl⟩⟩
        rw [ite_eq_left hex] at hp; exact hp
    obtain ⟨w₁, hw₁, hq₁⟩ := hstep_mem 1 (by omega) (by omega)
    rcases hw₁ with hw₁ | hw₁
    · left
      intro s hs0 hsl
      induction s with
      | zero => omega
      | succ s ih =>
        by_cases hs0' : s = 0
        · subst hs0'; exact ⟨w₁, hw₁, hq₁⟩
        · obtain ⟨wp, hwp, hqp⟩ := ih (by omega) (by omega)
          obtain ⟨wc, hwc, hqc⟩ := hstep_mem (s + 1) (by omega) hsl
          rcases hwc with hwc | hwc
          · exact ⟨wc, hwc, hqc⟩
          · exfalso
            have hmod : ((I.1 + s) % π.len + 1) % π.len = (I.1 + (s + 1)) % π.len := by
              rw [Nat.add_mod _ 1, Nat.mod_mod, ← Nat.add_mod, add_assoc]
            have hr := hrad ((I.1 + s) % π.len) (Nat.mod_lt _ (by omega)) wp wc hqp
              (by simpa [hmod] using hqc)
            exact hno_edge wp hwp wc hwc (radialGraph_le_augRadialGraph M hr)
    · right
      intro s hs0 hsl
      induction s with
      | zero => omega
      | succ s ih =>
        by_cases hs0' : s = 0
        · subst hs0'; exact ⟨w₁, hw₁, hq₁⟩
        · obtain ⟨wp, hwp, hqp⟩ := ih (by omega) (by omega)
          obtain ⟨wc, hwc, hqc⟩ := hstep_mem (s + 1) (by omega) hsl
          rcases hwc with hwc | hwc
          · exfalso
            have hmod : ((I.1 + s) % π.len + 1) % π.len = (I.1 + (s + 1)) % π.len := by
              rw [Nat.add_mod _ 1, Nat.mod_mod, ← Nat.add_mod, add_assoc]
            have hr := hrad ((I.1 + s) % π.len) (Nat.mod_lt _ (by omega)) wp wc hqp
              (by simpa [hmod] using hqc)
            exact hno_edge wc hwc wp hwp (radialGraph_le_augRadialGraph M hr.symm)
          · exact ⟨wc, hwc, hqc⟩
  let inSide1 (I : ℕ × ℕ) : Bool :=
    decide (∀ s : ℕ, 0 < s → s < I.2 → ∃ w ∈ Int₁, Q.slot[(I.1 + s) % π.len]?.join = some w)
  let J₁ := J.filter inSide1
  let J₂ := J.filter (fun I ↦ !inSide1 I)
  have hpart : IsSublistPartition J J₁ J₂ := by
    refine ⟨List.filter_sublist, List.filter_sublist, fun I ↦ ?_, fun I h1 h2 ↦ ?_⟩
    · simp only [J₁, J₂, List.mem_filter, Bool.not_eq_true']
      constructor
      · intro h; cases hb : inSide1 I <;> simp [h]
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · simp only [J₁, J₂, List.mem_filter, Bool.not_eq_true'] at h1 h2
      rw [h1.2] at h2; simp at h2
  let keepSide (Js : List (ℕ × ℕ)) (k : ℕ) : Bool :=
    match π.seq[k]?.join with
    | some _ => true
    | none => Js.any fun I ↦ isInternalSlotOf π.len I k
  let mkSub (Js : List (ℕ × ℕ)) : PartialSol (V ⊕ Face M) :=
    let sl := (List.range π.len).map fun k ↦ if keepSide Js k then Q.slot[k]?.join else none
    let tc := (List.range π.len).map fun k ↦
      if keepSide Js k && keepSide Js ((k + 1) % π.len) && keepSide Js ((k + 2) % π.len) then
        Q.tripleCands[k]?.join
      else none
    ⟨sl, tc⟩
  let Q₁ := mkSub J₁
  let Q₂ := mkSub J₂
  have hsub_valid : ∀ (Js : List (ℕ × ℕ)) (IntS : Set (V ⊕ Face M)),
      (∀ I ∈ Js, ∀ s : ℕ, 0 < s → s < I.2 →
        ∃ w ∈ IntS, Q.slot[(I.1 + s) % π.len]?.join = some w) →
      IsValidPartialSol M anc IntS π Js (mkSub Js) := by
    intro Js IntS hJsInt
    have hsl : ∀ (k : ℕ) (hk : k < π.len),
        (mkSub Js).slot[k]?.join = if keepSide Js k then Q.slot[k]?.join else none := by
      intro k hk; simp [mkSub, hk]
    have htc : ∀ (k : ℕ) (hk : k < π.len),
        (mkSub Js).tripleCands[k]?.join =
          if keepSide Js k && keepSide Js ((k + 1) % π.len) &&
              keepSide Js ((k + 2) % π.len) then
            Q.tripleCands[k]?.join
          else none := by
      intro k hk; simp [mkSub, hk]
    have hsub_some : ∀ (k : ℕ) (hk : k < π.len) (x : V ⊕ Face M),
        (mkSub Js).slot[k]?.join = some x → keepSide Js k = true ∧ Q.slot[k]?.join = some x := by
      intro k hk x hx
      rw [hsl k hk] at hx
      by_cases hkeep : keepSide Js k = true
      · exact ⟨hkeep, by simpa [hkeep] using hx⟩
      · simp [hkeep] at hx
    refine ⟨by simp [mkSub], by simp [mkSub], ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      rw [hsl k hk]
      have hp := hplace k hk
      cases hseq : π.seq[k]'hk with
      | some i =>
        rw [hseq] at hp
        have hks : keepSide Js k = true := by
          simp [keepSide, List.getElem?_eq_getElem hk, hseq]
        simp [hks, hp]
      | none =>
        by_cases hex : ∃ I ∈ Js, isInternalSlotOf π.len I k = true
        · rw [ite_eq_left hex]
          have hks : keepSide Js k = true := by
            simp [keepSide, List.getElem?_eq_getElem hk, hseq, List.any_eq_true, hex]
          rw [ite_eq_left hks]
          obtain ⟨I, hIJs, hIk⟩ := hex
          obtain ⟨s, hs0, hsl', hks'⟩ := isInternalSlotOf_eq_true.mp hIk
          rw [← hks']; exact hJsInt I hIJs s hs0 hsl'
        · rw [ite_eq_right hex]
          have hks : keepSide Js k = false := by
            simp only [keepSide, List.getElem?_eq_getElem hk, hseq, Option.join_some]
            exact Bool.eq_false_iff.mpr fun h ↦ hex (List.any_eq_true.mp h)
          simp [hks]
    · have hsublist : ((mkSub Js).slot.filterMap id).Sublist (Q.slot.filterMap id) := by
        have hEq : Q.slot = (List.range π.len).map fun k ↦ Q.slot[k]?.join := by
          refine List.ext_getElem (by simp [hslen]) fun k hk₁ hk₂ ↦ ?_
          simp only [List.getElem_map, List.getElem_range]
          rw [List.getElem?_eq_getElem hk₁]; rfl
        rw [hEq]
        dsimp only [mkSub]
        suffices ∀ (L : List ℕ),
            ((L.map fun k ↦ if keepSide Js k then Q.slot[k]?.join else none).filterMap id).Sublist
            ((L.map fun k ↦ Q.slot[k]?.join).filterMap id) from this (List.range π.len)
        intro L
        induction L with
        | nil => simp
        | cons k tl ih =>
          simp only [List.map_cons, List.filterMap_cons, id_eq]
          by_cases hk : keepSide Js k = true
          · rw [ite_eq_left hk]
            cases Q.slot[k]?.join with
            | none => exact ih
            | some x => exact List.Sublist.cons_cons x ih
          · rw [ite_eq_right hk]
            cases Q.slot[k]?.join with
            | none => exact ih
            | some x => exact List.Sublist.cons x ih
      exact hnodup.sublist hsublist
    · intro k hk x y hx hy
      exact hrad k hk x y (hsub_some k hk x hx).2
        (hsub_some ((k + 1) % π.len) (Nat.mod_lt _ (by omega)) y hy).2
    · intro a b ha hb u w hua hwb hadj
      obtain ⟨hd, hf1, hf2⟩ := hchord a b ha hb u w (hsub_some a ha _ hua).2
        (hsub_some b hb _ hwb).2 hadj
      exact ⟨hd,
        fun f hdist hf ↦ hf1 f hdist (hsub_some _ (Nat.mod_lt _ (by omega)) _ hf).2,
        fun f hdist hf ↦ hf2 f hdist (hsub_some _ (Nat.mod_lt _ (by omega)) _ hf).2⟩
    · intro k hk
      have hk1 := Nat.mod_lt (k + 1) (by omega : 0 < π.len)
      have hk2 := Nat.mod_lt (k + 2) (by omega : 0 < π.len)
      have hc := hcands k hk
      rw [htc k hk]
      by_cases hkeep : (keepSide Js k && keepSide Js ((k + 1) % π.len) &&
          keepSide Js ((k + 2) % π.len)) = true
      · rw [ite_eq_left hkeep]
        simp only [Bool.and_eq_true] at hkeep
        rw [hsl k hk, hsl _ hk1, hsl _ hk2, ite_eq_left hkeep.1.1, ite_eq_left hkeep.1.2,
          ite_eq_left hkeep.2]
        exact hc
      · rw [ite_eq_right hkeep]
        simp only [Bool.and_eq_true, not_and] at hkeep
        by_cases h0 : keepSide Js k = true
        · by_cases h1 : keepSide Js ((k + 1) % π.len) = true
          · have h2 : keepSide Js ((k + 2) % π.len) = false :=
              Bool.eq_false_iff.mpr fun h ↦ hkeep ⟨h0, h1⟩ h
            rw [hsl _ hk2, h2]; simp only [Bool.false_eq_true, ↓reduceIte]
            cases (mkSub Js).slot[k]?.join with
            | none => simp
            | some x0 => cases x0 with
              | inr _ => simp
              | inl _ => cases (mkSub Js).slot[(k + 1) % π.len]?.join with
                | none => simp
                | some x1 => cases x1 <;> simp
          · have h1f : keepSide Js ((k + 1) % π.len) = false := Bool.eq_false_iff.mpr h1
            rw [hsl _ hk1, h1f]; simp only [Bool.false_eq_true, ↓reduceIte]
            cases (mkSub Js).slot[k]?.join with
            | none => simp
            | some x0 => cases x0 <;> simp
        · have h0f : keepSide Js k = false := Bool.eq_false_iff.mpr h0
          rw [hsl k hk, h0f]; simp only [Bool.false_eq_true, ↓reduceIte]
  have hQ₁_valid : IsValidPartialSol M anc Int₁ π J₁ Q₁ := by
    refine hsub_valid J₁ Int₁ fun I hI ↦ of_decide_eq_true (List.mem_filter.mp hI).2
  have hQ₂_valid : IsValidPartialSol M anc Int₂ π J₂ Q₂ := by
    refine hsub_valid J₂ Int₂ fun I hI ↦ ?_
    have hIJ := (List.mem_filter.mp hI).1
    have hnot1 : ¬ ∀ s : ℕ, 0 < s → s < I.2 →
        ∃ w ∈ Int₁, Q.slot[(I.1 + s) % π.len]?.join = some w := by
      have hf := (List.mem_filter.mp hI).2
      simp only [inSide1, Bool.not_eq_true', decide_eq_false_iff_not] at hf
      exact hf
    exact (hI_side I hIJ).resolve_left hnot1
  refine ⟨J₁, J₂, hpart, Q₁, Q₂, hQ₁_valid, hQ₂_valid, ?_⟩
  refine List.ext_getElem (by simp [mergePartialSol_slot, Q₁, mkSub, hslen]) fun k hk₁ hk₂ ↦ ?_
  have hk : k < π.len := by omega
  have h1 : (mergePartialSol (planarLocalAncInfo M anc) Q₁ Q₂).slot[k]?.join =
      (mergePartialSol (planarLocalAncInfo M anc) Q₁ Q₂).slot[k]'hk₁ := by
    rw [List.getElem?_eq_getElem hk₁]; rfl
  have h2 : Q.slot[k]?.join = Q.slot[k]'hk₂ := by rw [List.getElem?_eq_getElem hk₂]; rfl
  rw [← h1, ← h2]
  simp only [mergePartialSol_slot, Q₁, Q₂, mkSub, List.length_map, List.length_range,
    List.getElem?_map, List.getElem?_range hk, Option.map_some, Option.join_some]
  by_cases hk1 : keepSide J₁ k = true
  · rw [ite_eq_left hk1]
    cases hq : Q.slot[k]?.join with
    | some x => rfl
    | none => by_cases hk2' : keepSide J₂ k = true <;> simp [hk2']
  · rw [ite_eq_right hk1]
    by_cases hk2' : keepSide J₂ k = true
    · rw [ite_eq_left hk2']
    · rw [ite_eq_right hk2']
      have hp := hplace k hk
      cases hseq : π.seq[k]'hk with
      | some i =>
        have : keepSide J₁ k = true := by simp [keepSide, List.getElem?_eq_getElem hk, hseq]
        exact (hk1 this).elim
      | none =>
        rw [hseq] at hp
        have hnotJ : ¬ ∃ I ∈ J, isInternalSlotOf π.len I k = true := by
          rintro ⟨I, hIJ, hIk⟩
          rcases (hpart.mem_iff I).mp hIJ with h1' | h2'
          · exact hk1 (by
              simp only [keepSide, List.getElem?_eq_getElem hk, hseq, Option.join_some,
                List.any_eq_true]
              exact ⟨I, h1', hIk⟩)
          · exact hk2' (by
              simp only [keepSide, List.getElem?_eq_getElem hk, hseq, Option.join_some,
                List.any_eq_true]
              exact ⟨I, h2', hIk⟩)
        rw [ite_eq_right hnotJ] at hp; exact hp.symm


end DPMergeAux

end Papers.arxiv_2607_13677
