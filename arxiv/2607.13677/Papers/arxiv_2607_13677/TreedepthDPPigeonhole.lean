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

public import Papers.arxiv_2607_13677.TreedepthDPMergeAux

/-!
# Treedepth Dynamic Programming: Pigeonhole and Cycle Decomposition Lemmas

This module proves the two pigeonhole/decomposition lemmas powering `lem_merge_children` in
Section 4.4 of Yi-Jun Chang, Yi-Xuan Lee, and Meng-Tsung Tsai, *"Local Certification of Vertex and
Edge Connectivity"* (`arXiv:2607.13677`, `main.tex:1165-1214`):

- `exists_nonFacial_merge_of_dpTau`: pigeonhole via `lem_badpaths` showing that `dpTau = 36^5 + 1`
  distinct-slot solutions on one side must produce a non-`G`-facial merge with any complementary
  partial solution;
- `cycle_to_split_partialSols`: decomposing any `G`-chordless non-`G`-facial cycle of length `≤ 10`
  straddling `Int₁` and `Int₂` into a pattern `π` and nonempty complementary partial solutions.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

section DPPigeonhole

variable {V : Type*} [Finite V] {G : SimpleGraph V}

/-- Pigeonhole via `lem_badpaths`: if one side has `dpTau = 36^5 + 1` distinct-slot valid solutions
for `(π, J₁)` and the other side has at least one valid solution `Q₂` for `(π, J₂)` with `J₂ ≠ []`
and `J₁ ⊎ J₂ = patternIntervals π` realizing a complete cycle, then at least one `Q₁` merges with
`Q₂` to yield a **non-`G`-facial** complete cycle. -/
theorem exists_nonFacial_merge_of_dpTau (h3 : G.IsVertexConnected 3) {M : PlanarMap G}
    [DecidableEq (V ⊕ Face M)] {t : ℕ}
    {anc : Fin t → V ⊕ Face M} {Int₁ Int₂ : Set (V ⊕ Face M)}
    (hdisj_anc₁ : Disjoint (Set.range anc) Int₁)
    (hdisj_anc₂ : Disjoint (Set.range anc) Int₂)
    (hdisj_int : Disjoint Int₁ Int₂)
    (hno_edge : ∀ x ∈ Int₁, ∀ y ∈ Int₂, ¬ (augRadialGraph M).Adj x y)
    {π : CyclePattern t} {J₁ J₂ : List (ℕ × ℕ)}
    (hpart : IsSublistPartition (patternIntervals π) J₁ J₂)
    (hJ₂_ne : J₂ ≠ [])
    {L₁ : List (PartialSol (V ⊕ Face M))} (hL₁_len : L₁.length = dpTau)
    (hL₁_nd : (L₁.map PartialSol.slot).Nodup)
    (hL₁_val : ∀ Q₁ ∈ L₁, IsValidPartialSol M anc Int₁ π J₁ Q₁)
    {Q₂ : PartialSol (V ⊕ Face M)} (hQ₂_val : IsValidPartialSol M anc Int₂ π J₂ Q₂)
    (hcomp : ∀ Q₁ ∈ L₁, ∀ k < π.len,
      ((mergePartialSol (planarLocalAncInfo M anc) Q₁ Q₂).slot[k]?.join).isSome) :
    ∃ Q₁ ∈ L₁, isNonFacialComplete (mergePartialSol (planarLocalAncInfo M anc) Q₁ Q₂) = true := by
  classical
  have hm := π.len_bounds
  obtain ⟨I₀, hI₀_mem⟩ := List.exists_mem_of_ne_nil J₂ hJ₂_ne
  have hI₀_pat : I₀ ∈ patternIntervals π := hpart.sub₂.subset hI₀_mem
  have hI₀_sp := (isPatternInterval_iff π I₀).mp ((mem_patternIntervals_iff π).mp hI₀_pat)
  have hI₀_ge2 : 2 ≤ I₀.2 := hI₀_sp.2.1
  have hI₀_lt : I₀.2 < π.len := hI₀_sp.2.2.1
  have hQ₂_slot_I₀ : ∀ s : ℕ, s ≤ I₀.2 →
      ∃ x : V ⊕ Face M, Q₂.slot[(I₀.1 + s) % π.len]?.join = some x := by
    intro s hs
    have hk := Nat.mod_lt (I₀.1 + s) (by omega : 0 < π.len)
    have hp := hQ₂_val.place ((I₀.1 + s) % π.len) hk
    by_cases hs0 : s = 0
    · subst hs0
      have hsm := hI₀_sp.2.2.2.1
      have hp0 := hQ₂_val.place I₀.1 hI₀_sp.1
      rw [Nat.add_zero, Nat.mod_eq_of_lt hI₀_sp.1]
      rw [List.getElem?_eq_getElem hI₀_sp.1] at hsm
      cases hseq : π.seq[I₀.1]'hI₀_sp.1 with
      | none => rw [hseq] at hsm; simp at hsm
      | some i => rw [hseq] at hp0; exact ⟨anc i, hp0⟩
    · by_cases hsl : s = I₀.2
      · subst hsl
        have hsm := hI₀_sp.2.2.2.2.1
        rw [List.getElem?_eq_getElem hk] at hsm
        cases hseq : π.seq[(I₀.1 + I₀.2) % π.len]'hk with
        | none => rw [hseq] at hsm; simp at hsm
        | some i => rw [hseq] at hp; exact ⟨anc i, hp⟩
      · have hnone := hI₀_sp.2.2.2.2.2 s (by omega) (by omega)
        rw [List.getElem?_eq_getElem hk] at hnone
        cases hseq : π.seq[(I₀.1 + s) % π.len]'hk with
        | some _ => rw [hseq] at hnone; simp at hnone
        | none =>
          rw [hseq] at hp
          have hex : ∃ I ∈ J₂, isInternalSlotOf π.len I ((I₀.1 + s) % π.len) = true :=
            ⟨I₀, hI₀_mem, isInternalSlotOf_eq_true.mpr ⟨s, by omega, by omega, rfl⟩⟩
          rw [ite_eq_left hex] at hp
          obtain ⟨w, _, hweq⟩ := hp; exact ⟨w, hweq⟩
  let P₀ : List (V ⊕ Face M) := (List.range (I₀.2 + 1)).attach.map fun s ↦
    (hQ₂_slot_I₀ s.1 (Nat.lt_succ_iff.mp (List.mem_range.mp s.2))).choose
  have hP₀_len : P₀.length = I₀.2 + 1 := by simp [P₀]
  have hP₀_get : ∀ (s : ℕ) (hs : s < I₀.2 + 1),
      Q₂.slot[(I₀.1 + s) % π.len]?.join = some (P₀[s]'(by omega)) := by
    intro s hs
    simp only [P₀, List.getElem_map, List.getElem_attach, List.getElem_range]
    exact (hQ₂_slot_I₀ s (by omega)).choose_spec
  have hmap_some_aux : ∀ L : List (Option (V ⊕ Face M)), (∀ o ∈ L, o.isSome) →
      L = (L.filterMap id).map some := by
    intro L
    induction L with
    | nil => intro _; rfl
    | cons hd tl ih =>
      intro h; cases hd with
      | none => simp at h
      | some x => simpa using ih fun o ho ↦ h o (List.mem_cons_of_mem _ ho)
  have hP₀_sub : ∀ Q₁ ∈ L₁,
      IsCyclicSubpath P₀ (mergePartialSol (planarLocalAncInfo M anc) Q₁ Q₂).toCycle := by
    intro Q₁ hQ₁
    let Q := mergePartialSol (planarLocalAncInfo M anc) Q₁ Q₂
    have hQv := mergePartialSol_valid hdisj_anc₁ hdisj_anc₂ hdisj_int hno_edge
      (List.Sublist.refl _) hpart (hL₁_val Q₁ hQ₁) hQ₂_val
    have hsp := hQv.toCycle_spec h3 (hcomp Q₁ hQ₁)
    have hClen : Q.toCycle.length = π.len := hsp.1
    rw [isCyclicSubpath_iff]
    refine ⟨I₀.1, Or.inl ?_⟩
    rw [List.prefix_iff_eq_take]
    refine List.ext_getElem (by simp [hP₀_len]; omega) fun s hs₁ hs₂ ↦ ?_
    rw [List.getElem_take, List.getElem_rotate]
    have hmap : Q.slot = Q.toCycle.map some := by
      rw [PartialSol.toCycle_eq]
      exact hmap_some_aux Q.slot fun o ho ↦ by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
        have h1 := hcomp Q₁ hQ₁ k (by rw [← hQv.slot_length]; exact hk)
        rwa [List.getElem?_eq_getElem hk] at h1
    have hQget : Q.slot[(I₀.1 + s) % π.len]?.join =
        some (Q.toCycle[(s + I₀.1) % Q.toCycle.length]'(Nat.mod_lt _ (by omega))) := by
      have hk := Nat.mod_lt (I₀.1 + s) (by omega : 0 < π.len)
      rw [List.getElem?_eq_getElem (by rw [hQv.slot_length]; exact hk)]
      simp [hmap, hClen, add_comm]
    have hP0s := hP₀_get s (by omega)
    have hQeqQ₂ : Q.slot[(I₀.1 + s) % π.len]?.join = Q₂.slot[(I₀.1 + s) % π.len]?.join := by
      have hk := Nat.mod_lt (I₀.1 + s) (by omega : 0 < π.len)
      have hms : Q.slot[(I₀.1 + s) % π.len]?.join =
          match Q₁.slot[(I₀.1 + s) % π.len]?.join with
          | some x => some x
          | none => Q₂.slot[(I₀.1 + s) % π.len]?.join := by
        simp only [Q, mergePartialSol_slot, (hL₁_val Q₁ hQ₁).slot_length, List.getElem?_map,
          List.getElem?_range hk, Option.map_some, Option.join_some]
        cases Q₁.slot[(I₀.1 + s) % π.len]?.join <;> rfl
      rw [hms]
      cases h1 : Q₁.slot[(I₀.1 + s) % π.len]?.join with
      | none => rfl
      | some x =>
        have hp1 := (hL₁_val Q₁ hQ₁).place ((I₀.1 + s) % π.len) hk
        have hp2 := hQ₂_val.place ((I₀.1 + s) % π.len) hk
        cases hseq : π.seq[(I₀.1 + s) % π.len]'hk with
        | some i => rw [hseq] at hp1 hp2; rw [← h1, hp1, hp2]
        | none =>
          exfalso
          have hs0 : 0 < s := by
            by_contra h0; have hs0' : s = 0 := by omega
            subst hs0'
            have hseq' : π.seq[I₀.1]'hI₀_sp.1 = none := by
              simpa [Nat.add_zero, Nat.mod_eq_of_lt hI₀_sp.1] using hseq
            have hsm := hI₀_sp.2.2.2.1; rw [List.getElem?_eq_getElem hI₀_sp.1, hseq'] at hsm
            simp at hsm
          have hsl : s < I₀.2 := by
            by_contra hge; have hs2' : s = I₀.2 := by omega
            subst hs2'; have hsm := hI₀_sp.2.2.2.2.1
            rw [List.getElem?_eq_getElem hk, hseq] at hsm; simp at hsm
          rw [hseq] at hp1
          by_cases hex1 : ∃ I ∈ J₁, isInternalSlotOf π.len I ((I₀.1 + s) % π.len) = true
          · obtain ⟨I₁, hI₁, hI₁k⟩ := hex1
            have hne : I₁ ≠ I₀ := fun heq ↦ hpart.disj I₁ hI₁ (heq ▸ hI₀_mem)
            have h2k : isInternalSlotOf π.len I₀ ((I₀.1 + s) % π.len) = true :=
              isInternalSlotOf_eq_true.mpr ⟨s, hs0, hsl, rfl⟩
            have hf := isPatternInterval_disjoint_internal (hpart.sub₁.subset hI₁) hI₀_pat hne hI₁k
            rw [hf] at h2k; simp at h2k
          · rw [ite_eq_right hex1] at hp1; rw [hp1] at h1; simp at h1
    rw [hQeqQ₂, hP0s] at hQget
    exact Option.some.inj hQget
  have hL₁_ne : L₁ ≠ [] := fun h ↦ by simp [h, dpTau_eq] at hL₁_len
  obtain ⟨Q₁_0, hQ₁_0⟩ := List.exists_mem_of_ne_nil L₁ hL₁_ne
  have hP₀_path : IsSimplePathList (radialGraph M) P₀ := by
    let Q := mergePartialSol (planarLocalAncInfo M anc) Q₁_0 Q₂
    have hQv := mergePartialSol_valid hdisj_anc₁ hdisj_anc₂ hdisj_int hno_edge
      (List.Sublist.refl _) hpart (hL₁_val Q₁_0 hQ₁_0) hQ₂_val
    have hCcyc := (hQv.toCycle_spec h3 (hcomp Q₁_0 hQ₁_0)).2.2.1
    have hsub := hP₀_sub Q₁_0 hQ₁_0
    have hP₀_ne : P₀ ≠ [] := fun h ↦ by simp [h] at hP₀_len
    rcases isCyclicSubpath_iff.mp hsub with ⟨r, hpre | hpre⟩
    · have hCr := isSimpleCycleList_iff.mp (hCcyc.rotate r)
      rw [isSimplePathList_iff]
      refine ⟨hP₀_ne,
        (List.nodup_rotate.mpr (isSimpleCycleList_iff.mp hCcyc).2.1).sublist hpre.sublist,
        List.isChain_iff_getElem.mpr fun i hi ↦ ?_⟩
      have hst := hCr.2.2 i (lt_of_lt_of_le (by omega) hpre.length_le)
      simp only [Nat.mod_eq_of_lt (lt_of_lt_of_le hi hpre.length_le)] at hst
      rwa [← List.IsPrefix.getElem hpre (by omega), ← List.IsPrefix.getElem hpre hi] at hst
    · have hCr := isSimpleCycleList_iff.mp (hCcyc.reverse.rotate r)
      rw [isSimplePathList_iff]
      refine ⟨hP₀_ne, (List.nodup_rotate.mpr (List.nodup_reverse.mpr
        (isSimpleCycleList_iff.mp hCcyc).2.1)).sublist hpre.sublist,
        List.isChain_iff_getElem.mpr fun i hi ↦ ?_⟩
      have hst := hCr.2.2 i (lt_of_lt_of_le (by omega) hpre.length_le)
      simp only [Nat.mod_eq_of_lt (lt_of_lt_of_le hi hpre.length_le)] at hst
      rwa [← List.IsPrefix.getElem hpre (by omega), ← List.IsPrefix.getElem hpre hi] at hst
  by_contra hno_good; push Not at hno_good
  have hI_ends : ∀ I ∈ J₁, ∃ u v : V ⊕ Face M, u ≠ v ∧
      ∀ Q₁ ∈ L₁, Q₁.slot[I.1]?.join = some u ∧ Q₁.slot[(I.1 + I.2) % π.len]?.join = some v := by
    intro I hI
    have hsp := (isPatternInterval_iff π I).mp
      ((mem_patternIntervals_iff π).mp (hpart.sub₁.subset hI))
    have hI2_ge : 2 ≤ I.2 := hsp.2.1
    have hI2_lt : I.2 < π.len := hsp.2.2.1
    have hs1 := hsp.2.2.2.1; have hs2 := hsp.2.2.2.2.1
    have hmod_lt : (I.1 + I.2) % π.len < π.len := Nat.mod_lt _ (by omega)
    rw [List.getElem?_eq_getElem hsp.1] at hs1
    rw [List.getElem?_eq_getElem hmod_lt] at hs2
    cases h1 : π.seq[I.1]'hsp.1 with
    | none => rw [h1] at hs1; simp at hs1
    | some i₁ =>
      cases h2 : π.seq[(I.1 + I.2) % π.len]'hmod_lt with
      | none => rw [h2] at hs2; simp at hs2
      | some i₂ =>
        refine ⟨anc i₁, anc i₂, fun heq ↦ ?_, fun Q₁ hQ₁ ↦ ?_⟩
        · have hp1 := (hL₁_val Q₁_0 hQ₁_0).place I.1 hsp.1
          have hp2 := (hL₁_val Q₁_0 hQ₁_0).place ((I.1 + I.2) % π.len) hmod_lt
          rw [h1] at hp1; rw [h2] at hp2
          have hidx_ne : I.1 ≠ (I.1 + I.2) % π.len := by
            by_cases hlt : I.1 + I.2 < π.len
            · rw [Nat.mod_eq_of_lt hlt]; omega
            · rw [show I.1 + I.2 = (I.1 + I.2 - π.len) + π.len by omega, Nat.add_mod_right,
                Nat.mod_eq_of_lt (by omega)]; omega
          have hnd := (hL₁_val Q₁_0 hQ₁_0).nodup
          have hsl := (hL₁_val Q₁_0 hQ₁_0).slot_length
          exact hidx_ne (slot_getElem_inj_of_filterMap_nodup hnd
            (by rw [hsl]; exact hsp.1) (by rw [hsl]; exact hmod_lt)
            hp1 (heq ▸ hp2))
        · have hp1 := (hL₁_val Q₁ hQ₁).place I.1 hsp.1
          have hp2 := (hL₁_val Q₁ hQ₁).place ((I.1 + I.2) % π.len) hmod_lt
          rw [h1] at hp1; rw [h2] at hp2; exact ⟨hp1, hp2⟩
  let BadPathSet (I : ℕ × ℕ) (hI : I ∈ J₁) : Set (List (V ⊕ Face M)) :=
    {P' : List (V ⊕ Face M) |
      P'.length = I.2 + 1 ∧
      P'.head? = some (hI_ends I hI).choose ∧
      P'.getLast? = some (hI_ends I hI).choose_spec.choose ∧
      ∃ C : List (V ⊕ Face M),
        IsGFacialCycle M C ∧ C.length ≤ 10 ∧
        IsCyclicSubpath P₀ C ∧ IsCyclicSubpath P' C}
  have hBad_card : ∀ (I : ℕ × ℕ) (hI : I ∈ J₁),
      (BadPathSet I hI).Finite ∧ (BadPathSet I hI).ncard ≤ 36 := by
    intro I hI
    have hsp := (isPatternInterval_iff π I).mp
      ((mem_patternIntervals_iff π).mp (hpart.sub₁.subset hI))
    have hI2_ge : 2 ≤ I.2 := hsp.2.1
    have hI2_lt : I.2 < π.len := hsp.2.2.1
    have hfin : (BadPathSet I hI).Finite := by
      have _ : Finite (Face M) := finite_face M
      let f : List (V ⊕ Face M) → Option (Fin (I.2 + 1) → V ⊕ Face M) := fun L ↦
        if h : L.length = I.2 + 1 then some fun k ↦ L[k.1]'(by omega) else none
      have hinj : Set.InjOn f (BadPathSet I hI) := by
        intro L₁ h1 L₂ h2 heq
        dsimp only [f] at heq
        rw [dite_eq_left_of_eq_true (eq_true h1.1), dite_eq_left_of_eq_true (eq_true h2.1)] at heq
        have hf := Option.some.inj heq
        refine List.ext_getElem (h1.1.trans h2.1.symm) fun k hk₁ hk₂ ↦
          congrFun hf ⟨k, by rw [← h1.1]; exact hk₁⟩
      exact Set.Finite.of_finite_image (Set.toFinite _) hinj
    exact ⟨hfin, lem_badpaths h3 M hP₀_path (by omega)⟩
  have hQ₁_in_bad : ∀ Q₁ ∈ L₁, ∀ (I : ℕ × ℕ) (hI : I ∈ J₁),
      (Q₁.intervalPath I).filterMap id ∈ BadPathSet I hI := by
    intro Q₁ hQ₁ I hI
    have hsp := (isPatternInterval_iff π I).mp
      ((mem_patternIntervals_iff π).mp (hpart.sub₁.subset hI))
    have hI2_ge : 2 ≤ I.2 := hsp.2.1
    have hI2_lt : I.2 < π.len := hsp.2.2.1
    let Q := mergePartialSol (planarLocalAncInfo M anc) Q₁ Q₂
    have hQv := mergePartialSol_valid hdisj_anc₁ hdisj_anc₂ hdisj_int hno_edge
      (List.Sublist.refl _) hpart (hL₁_val Q₁ hQ₁) hQ₂_val
    have hspec := hQv.toCycle_spec h3 (hcomp Q₁ hQ₁)
    have hfac : IsGFacialCycle M Q.toCycle := by
      have hfalse := hno_good Q₁ hQ₁
      by_contra hnf
      exact hfalse (hspec.2.2.2.2.mpr hnf)
    have hQ₁_len := (hL₁_val Q₁ hQ₁).slot_length
    have hslot_some : ∀ s : ℕ, s < I.2 + 1 →
        ∃ x : V ⊕ Face M, Q₁.slot[(I.1 + s) % π.len]?.join = some x := by
      intro s hs
      have hk := Nat.mod_lt (I.1 + s) (by omega : 0 < π.len)
      by_cases hs0 : s = 0
      · subst hs0; rw [Nat.add_zero, Nat.mod_eq_of_lt hsp.1]
        exact ⟨_, ((hI_ends I hI).choose_spec.choose_spec.2 Q₁ hQ₁).1⟩
      · by_cases hsl : s = I.2
        · subst hsl; exact ⟨_, ((hI_ends I hI).choose_spec.choose_spec.2 Q₁ hQ₁).2⟩
        · have hp := (hL₁_val Q₁ hQ₁).place ((I.1 + s) % π.len) hk
          have hnone := hsp.2.2.2.2.2 s (by omega) (by omega)
          rw [List.getElem?_eq_getElem hk] at hnone
          cases hseq : π.seq[(I.1 + s) % π.len]'hk with
          | some _ => rw [hseq] at hnone; simp at hnone
          | none =>
            rw [hseq] at hp
            have hex : ∃ I' ∈ J₁, isInternalSlotOf π.len I' ((I.1 + s) % π.len) = true :=
              ⟨I, hI, isInternalSlotOf_eq_true.mpr ⟨s, by omega, by omega, rfl⟩⟩
            rw [ite_eq_left hex] at hp
            obtain ⟨w, _, hweq⟩ := hp; exact ⟨w, hweq⟩
    have hmapQ : Q.slot = Q.toCycle.map some := by
      rw [PartialSol.toCycle_eq]
      exact hmap_some_aux Q.slot fun o ho ↦ by
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ho
        have h1 := hcomp Q₁ hQ₁ k (by rw [← hQv.slot_length]; exact hk)
        rwa [List.getElem?_eq_getElem hk] at h1
    have hIP_eq : Q₁.intervalPath I = ((Q.toCycle.rotate I.1).take (I.2 + 1)).map some := by
      have hClen : Q.toCycle.length = π.len := hspec.1
      refine List.ext_getElem (by simp [PartialSol.intervalPath_eq, hClen]; omega)
        fun s hs₁ hs₂ ↦ ?_
      simp only [PartialSol.intervalPath_eq, hQ₁_len, List.getElem_map, List.getElem_range,
        List.getElem_take, List.getElem_rotate]
      have hk := Nat.mod_lt (I.1 + s) (by omega : 0 < π.len)
      obtain ⟨x, hx⟩ := hslot_some s (by simpa [PartialSol.intervalPath_eq] using hs₁)
      have hQms : Q.slot[(I.1 + s) % π.len]?.join = some x := by
        simp only [Q, mergePartialSol_slot, hQ₁_len, List.getElem?_map,
          List.getElem?_range hk, Option.map_some, Option.join_some, hx]
      have hQget : Q.slot[(I.1 + s) % π.len]?.join =
          some (Q.toCycle[(s + I.1) % Q.toCycle.length]'(Nat.mod_lt _ (by omega))) := by
        rw [List.getElem?_eq_getElem (by rw [hQv.slot_length]; exact hk)]
        simp [hmapQ, add_comm, hClen]
      rw [hx, hQms.symm.trans hQget]
    have hP'_eq_take :
        (Q₁.intervalPath I).filterMap id = (Q.toCycle.rotate I.1).take (I.2 + 1) := by
      rw [hIP_eq]
      induction ((Q.toCycle.rotate I.1).take (I.2 + 1)) with
      | nil => rfl
      | cons a l _ => simp
    have hP'_len : ((Q₁.intervalPath I).filterMap id).length = I.2 + 1 := by
      rw [hP'_eq_take, List.length_take, List.length_rotate, hspec.1]; omega
    have hP'_sub : IsCyclicSubpath ((Q₁.intervalPath I).filterMap id) Q.toCycle := by
      rw [isCyclicSubpath_iff, hP'_eq_take]
      exact ⟨I.1, Or.inl (List.take_prefix _ _)⟩
    have hP'_head : ((Q₁.intervalPath I).filterMap id).head? = some (hI_ends I hI).choose := by
      have h0 : (Q₁.intervalPath I).head? = some (some (hI_ends I hI).choose) := by
        rw [List.head?_eq_getElem?]
        simp only [PartialSol.intervalPath_eq, hQ₁_len, List.getElem?_map,
          List.getElem?_range (by omega : 0 < I.2 + 1), Option.map_some, Nat.add_zero,
          Nat.mod_eq_of_lt hsp.1]
        exact congrArg some ((hI_ends I hI).choose_spec.choose_spec.2 Q₁ hQ₁).1
      cases hip : Q₁.intervalPath I with
      | nil => rw [hip] at h0; simp at h0
      | cons hd tl =>
        rw [hip] at h0; have : hd = some (hI_ends I hI).choose := Option.some.inj h0
        subst this; simp
    have hP'_last : ((Q₁.intervalPath I).filterMap id).getLast? =
        some (hI_ends I hI).choose_spec.choose := by
      rw [List.getLast?_eq_getElem?, List.getElem?_eq_getElem (by omega)]
      have hlast_ip : (Q₁.intervalPath I)[I.2]'(by simp [PartialSol.intervalPath_eq]) =
          some (hI_ends I hI).choose_spec.choose := by
        simp only [PartialSol.intervalPath_eq, hQ₁_len, List.getElem_map, List.getElem_range]
        exact ((hI_ends I hI).choose_spec.choose_spec.2 Q₁ hQ₁).2
      have hlast_map : (Q₁.intervalPath I)[I.2]'(by simp [PartialSol.intervalPath_eq]) =
          some (((Q₁.intervalPath I).filterMap id)[I.2]'(by omega)) := by
        have htmp := congrArg (fun L ↦ L[I.2]?) hIP_eq
        simp only [List.getElem?_eq_getElem
          (by simp [PartialSol.intervalPath_eq] : I.2 < (Q₁.intervalPath I).length),
          List.getElem?_map, ← hP'_eq_take,
          List.getElem?_eq_getElem (by omega : I.2 < ((Q₁.intervalPath I).filterMap id).length),
          Option.map_some] at htmp
        exact Option.some.inj htmp
      have heq := Option.some.inj (hlast_map.symm.trans hlast_ip)
      simp only [hP'_len, Nat.add_sub_cancel, heq]
    have hClen10 : Q.toCycle.length ≤ 10 := by rw [hspec.1]; omega
    exact ⟨hP'_len, hP'_head, hP'_last, Q.toCycle, hfac, hClen10, hP₀_sub Q₁ hQ₁, hP'_sub⟩
  let enc : Fin L₁.length → ∀ I : {I // I ∈ J₁}, (hBad_card I.1 I.2).1.toFinset :=
    fun idx I ↦ ⟨((L₁[idx.1]'idx.2).intervalPath I.1).filterMap id,
      ((hBad_card I.1 I.2).1.mem_toFinset).mpr (hQ₁_in_bad _ (List.getElem_mem _) I.1 I.2)⟩
  have henc_inj : Function.Injective enc := by
    intro a b hab
    apply Fin.ext
    by_contra hne
    have hslot_ne : (L₁[a.1]'a.2).slot ≠ (L₁[b.1]'b.2).slot := by
      intro heq
      have := (List.Nodup.getElem_inj_iff hL₁_nd).mp (by simpa using heq :
        (L₁.map PartialSol.slot)[a.1]'(by simp [a.2]) =
        (L₁.map PartialSol.slot)[b.1]'(by simp [b.2]))
      exact hne this
    apply hslot_ne
    have ha_val := hL₁_val _ (List.getElem_mem a.2)
    have hb_val := hL₁_val _ (List.getElem_mem b.2)
    refine List.ext_getElem (ha_val.slot_length.trans hb_val.slot_length.symm) fun k hk₁ hk₂ ↦ ?_
    have hk : k < π.len := by rw [← ha_val.slot_length]; exact hk₁
    have h1 : (L₁[a.1]'a.2).slot[k]?.join = (L₁[a.1]'a.2).slot[k]'hk₁ := by
      rw [List.getElem?_eq_getElem hk₁]; rfl
    have h2 : (L₁[b.1]'b.2).slot[k]?.join = (L₁[b.1]'b.2).slot[k]'hk₂ := by
      rw [List.getElem?_eq_getElem hk₂]; rfl
    rw [← h1, ← h2]
    have hpa := ha_val.place k hk
    have hpb := hb_val.place k hk
    cases hseq : π.seq[k]'hk with
    | some i => rw [hseq] at hpa hpb; exact hpa.trans hpb.symm
    | none =>
      rw [hseq] at hpa hpb
      by_cases hex : ∃ I ∈ J₁, isInternalSlotOf π.len I k = true
      · obtain ⟨I, hIJ₁, hIk⟩ := hex
        obtain ⟨s, hs0, hsl, hks⟩ := isInternalSlotOf_eq_true.mp hIk
        have hpath_eq : ((L₁[a.1]'a.2).intervalPath I).filterMap id =
            ((L₁[b.1]'b.2).intervalPath I).filterMap id :=
          congrArg Subtype.val (congrFun hab ⟨I, hIJ₁⟩)
        have hip_eq : (L₁[a.1]'a.2).intervalPath I = (L₁[b.1]'b.2).intervalPath I := by
          have hall : ∀ (Q₁ : PartialSol (V ⊕ Face M)), Q₁ ∈ L₁ →
              Q₁.intervalPath I = ((Q₁.intervalPath I).filterMap id).map some := by
            intro Q₁ hQ₁
            have hQ₁v := hL₁_val Q₁ hQ₁
            have hsp := (isPatternInterval_iff π I).mp
              ((mem_patternIntervals_iff π).mp (hpart.sub₁.subset hIJ₁))
            exact hmap_some_aux (Q₁.intervalPath I) fun o ho ↦ by
              rw [PartialSol.intervalPath_eq] at ho
              obtain ⟨t', ht', rfl⟩ := List.mem_map.mp ho
              rw [List.mem_range] at ht'
              rw [hQ₁v.slot_length]
              by_cases ht0 : t' = 0
              · subst ht0; rw [Nat.add_zero, Nat.mod_eq_of_lt hsp.1]
                rw [((hI_ends I hIJ₁).choose_spec.choose_spec.2 Q₁ hQ₁).1]; rfl
              · by_cases htl : t' = I.2
                · subst htl; rw [((hI_ends I hIJ₁).choose_spec.choose_spec.2 Q₁ hQ₁).2]; rfl
                · have hk' := Nat.mod_lt (I.1 + t') (by omega : 0 < π.len)
                  have hp' := hQ₁v.place ((I.1 + t') % π.len) hk'
                  have hnone := hsp.2.2.2.2.2 t' (by omega) (by omega)
                  rw [List.getElem?_eq_getElem hk'] at hnone
                  cases hs' : π.seq[(I.1 + t') % π.len]'hk' with
                  | some _ => rw [hs'] at hnone; simp at hnone
                  | none =>
                    rw [hs'] at hp'
                    have hex' : ∃ I' ∈ J₁, isInternalSlotOf π.len I' ((I.1 + t') % π.len) = true :=
                      ⟨I, hIJ₁, isInternalSlotOf_eq_true.mpr ⟨t', by omega, by omega, rfl⟩⟩
                    rw [ite_eq_left hex'] at hp'
                    obtain ⟨w, _, hweq⟩ := hp'; rw [hweq]; rfl
          rw [hall _ (List.getElem_mem a.2), hall _ (List.getElem_mem b.2), hpath_eq]
        have hget := congrArg (fun L ↦ L[s]?) hip_eq
        simp only [PartialSol.intervalPath_eq, ha_val.slot_length, hb_val.slot_length,
          List.getElem?_map, List.getElem?_range (by omega : s < I.2 + 1), Option.map_some,
          hks] at hget
        exact Option.some.inj hget
      · rw [ite_eq_right hex] at hpa hpb; exact hpa.trans hpb.symm
  have hcard_le := Fintype.card_le_of_injective enc henc_inj
  rw [Fintype.card_fin, Fintype.card_pi] at hcard_le
  have hprod_le :
      (∏ I : {I // I ∈ J₁}, Fintype.card (hBad_card I.1 I.2).1.toFinset) ≤ 36 ^ 5 := by
    have heach : ∀ I : {I // I ∈ J₁}, Fintype.card (hBad_card I.1 I.2).1.toFinset ≤ 36 := fun I ↦ by
      rw [Fintype.card_coe]
      have h2 := (hBad_card I.1 I.2).2
      have h3' : ((hBad_card I.1 I.2).1.toFinset : Set (List (V ⊕ Face M))).ncard =
          (hBad_card I.1 I.2).1.toFinset.card := Set.ncard_coe_finset _
      rw [← h3', Set.Finite.coe_toFinset]; exact h2
    have hJ₁_card : Fintype.card {I // I ∈ J₁} ≤ 5 := by
      have hsub : J₁.toFinset ⊆ (patternIntervals π).toFinset := fun I hI ↦
        List.mem_toFinset.mpr (hpart.sub₁.subset (List.mem_toFinset.mp hI))
      have h1 : Fintype.card {I // I ∈ J₁} = J₁.toFinset.card := by
        rw [← Fintype.card_coe]
        exact Fintype.card_congr ⟨fun x ↦ ⟨x.1, List.mem_toFinset.mpr x.2⟩,
          fun x ↦ ⟨x.1, List.mem_toFinset.mp x.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
      have h2 : (patternIntervals π).toFinset.card ≤ (patternIntervals π).length :=
        List.toFinset_card_le _
      have h5 := patternIntervals_length_le_five π
      have h3' := Finset.card_le_card hsub
      omega
    calc (∏ I : {I // I ∈ J₁}, Fintype.card (hBad_card I.1 I.2).1.toFinset)
        ≤ ∏ _I : {I // I ∈ J₁}, 36 := Finset.prod_le_prod fun I _ ↦ heach I
      _ = 36 ^ Fintype.card {I // I ∈ J₁} := by rw [Finset.prod_const, Finset.card_univ]
      _ ≤ 36 ^ 5 := Nat.pow_le_pow_right (by decide) hJ₁_card
  rw [hL₁_len, dpTau_eq] at hcard_le
  omega

/-- Given any `G`-chordless non-`G`-facial cycle `C` in `range anc ∪ Int₁ ∪ Int₂` (with
`C.length ≤ 10`) that uses vertices from both `Int₁` and `Int₂`, build its pattern `π`, a canonical
`IsSublistPartition` `patternIntervals π = J₁ ⊎ J₂` (both nonempty), and valid partial solutions
`Q₁, Q₂` merging to `C`. -/
theorem cycle_to_split_partialSols {M : PlanarMap G} {t : ℕ}
    {anc : Fin t → V ⊕ Face M}
    {Int₁ Int₂ : Set (V ⊕ Face M)}
    (hdisj_anc₁ : Disjoint (Set.range anc) Int₁)
    (hdisj_anc₂ : Disjoint (Set.range anc) Int₂)
    (hdisj_int : Disjoint Int₁ Int₂)
    (hno_edge : ∀ x ∈ Int₁, ∀ y ∈ Int₂, ¬ (augRadialGraph M).Adj x y)
    {C : List (V ⊕ Face M)} (hC_sub : ∀ x ∈ C, x ∈ Set.range anc ∪ (Int₁ ∪ Int₂))
    (hC_ch : IsGChordlessCycle M C) (hC_nf : ¬ IsGFacialCycle M C)
    (hC_len10 : C.length ≤ 10)
    (huse1 : ∃ x ∈ C, x ∈ Int₁) (huse2 : ∃ x ∈ C, x ∈ Int₂) :
    ∃ (π : CyclePattern t) (J₁ J₂ : List (ℕ × ℕ)),
      π.len = C.length ∧
      IsSublistPartition (patternIntervals π) J₁ J₂ ∧
      J₁ ≠ [] ∧ J₂ ≠ [] ∧
      ∃ Q₁ Q₂ : PartialSol (V ⊕ Face M),
        IsValidPartialSol M anc Int₁ π J₁ Q₁ ∧
        IsValidPartialSol M anc Int₂ π J₂ Q₂ ∧
        (mergePartialSol (planarLocalAncInfo M anc) Q₁ Q₂).slot = C.map some := by
  classical
  have hCcyc := (isGChordlessCycle_iff.mp hC_ch).1
  have hC' := isSimpleCycleList_iff.mp hCcyc
  have hCeven := hCcyc.even_length_radial
  have h6 := six_le_length_of_isGChordlessCycle_not_isGFacialCycle hC_ch hC_nf
  have hlen_valid : C.length = 6 ∨ C.length = 8 ∨ C.length = 10 := by
    rcases hCeven.1 with ⟨m, hm⟩; omega
  let seq : List (Option (Fin t)) := C.map fun x ↦
    if h : ∃ i : Fin t, anc i = x then some h.choose else none
  let π : CyclePattern t := {
    seq := seq
    len_valid := by simpa [seq] using hlen_valid
    nodup_some := fun a b i ha hb ↦ by
      simp only [seq, List.getElem_map] at ha hb
      split_ifs at ha with h1
      split_ifs at hb with h2
      have hi1 : h1.choose = i := Option.some.inj ha
      have hi2 : h2.choose = i := Option.some.inj hb
      have hCeq : C[a.1]'(by simpa [seq] using a.2) = C[b.1]'(by simpa [seq] using b.2) := by
        rw [← h1.choose_spec, ← h2.choose_spec, hi1, hi2]
      exact Fin.ext ((List.Nodup.getElem_inj_iff hC'.2.1).mp hCeq)
  }
  have hπlen : π.len = C.length := by simp [π, CyclePattern.len_eq_length, seq]
  have hπseq : π.seq.length = C.length := hπlen
  have htwo_anc : ∃ (a b : ℕ) (ha : a < C.length) (hb : b < C.length), a ≠ b ∧
      C[a]'ha ∈ Set.range anc ∧ C[b]'hb ∈ Set.range anc := by
    obtain ⟨x₁, hx₁C, hx₁⟩ := huse1
    obtain ⟨x₂, hx₂C, hx₂⟩ := huse2
    obtain ⟨i₁, hi₁, hCi₁⟩ := List.getElem_of_mem hx₁C
    obtain ⟨i₂, hi₂, hCi₂⟩ := List.getElem_of_mem hx₂C
    have hcross : ∀ (s t' : ℕ) (hs : s < C.length) (ht : t' < C.length),
        C[s]'hs ∈ Int₁ → C[t']'ht ∈ Int₂ →
        ∃ d : ℕ, 0 < d ∧ d < (t' + C.length - s) % C.length ∧
          C[(s + d) % C.length]'(Nat.mod_lt _ (by omega)) ∈ Set.range anc := by
      intro s t' hs ht hs1 ht2
      have hst_ne : s ≠ t' := fun h ↦ Set.disjoint_left.mp hdisj_int hs1 (h ▸ ht2)
      let dist := (t' + C.length - s) % C.length
      have hdist_end : (s + dist) % C.length = t' := by
        dsimp only [dist]
        by_cases hlt : s < t'
        · rw [show t' + C.length - s = (t' - s) + C.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : t' - s < C.length), show s + (t' - s) = t' by omega,
            Nat.mod_eq_of_lt ht]
        · have hlt' : t' < s := by omega
          rw [Nat.mod_eq_of_lt (by omega : t' + C.length - s < C.length),
            show s + (t' + C.length - s) = t' + C.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt ht]
      by_contra hno; push Not at hno
      have hind : ∀ d : ℕ, d ≤ dist → C[(s + d) % C.length]'(Nat.mod_lt _ (by omega)) ∈ Int₁ := by
        intro d
        induction d with
        | zero => intro _; simpa [Nat.mod_eq_of_lt hs] using hs1
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hstep := hC'.2.2 ((s + d) % C.length) (Nat.mod_lt _ (by omega))
          have hmod : ((s + d) % C.length + 1) % C.length = (s + (d + 1)) % C.length := by
            rw [Nat.add_mod _ 1, Nat.mod_mod, ← Nat.add_mod, add_assoc]
          simp only [hmod] at hstep
          have hsub := hC_sub _ (List.getElem_mem (Nat.mod_lt (s + (d + 1)) (by omega)))
          rcases hsub with hanc | (h1 | h2)
          · by_cases hlt : d + 1 < dist
            · exact (hno (d + 1) (by omega) hlt hanc).elim
            · have heq : d + 1 = dist := by omega
              simp only [heq, hdist_end] at hanc
              exact (Set.disjoint_left.mp hdisj_anc₂ hanc ht2).elim
          · exact h1
          · exact (hno_edge _ hprev _ h2 (radialGraph_le_augRadialGraph M hstep)).elim
      have hcontra := hind dist le_rfl
      simp only [hdist_end] at hcontra
      exact Set.disjoint_left.mp hdisj_int hcontra ht2
    obtain ⟨d₁, hd₁0, hd₁lt, ha⟩ := hcross i₁ i₂ hi₁ hi₂ (hCi₁ ▸ hx₁) (hCi₂ ▸ hx₂)
    have hcross2 : ∃ d : ℕ, 0 < d ∧ d < (i₁ + C.length - i₂) % C.length ∧
        C[(i₂ + d) % C.length]'(Nat.mod_lt _ (by omega)) ∈ Set.range anc := by
      have hst_ne : i₂ ≠ i₁ := fun h ↦
        Set.disjoint_left.mp hdisj_int (hCi₁ ▸ hx₁) (h ▸ hCi₂ ▸ hx₂)
      let dist := (i₁ + C.length - i₂) % C.length
      have hdist_end : (i₂ + dist) % C.length = i₁ := by
        dsimp only [dist]
        by_cases hlt : i₂ < i₁
        · rw [show i₁ + C.length - i₂ = (i₁ - i₂) + C.length by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt (by omega : i₁ - i₂ < C.length), show i₂ + (i₁ - i₂) = i₁ by omega,
            Nat.mod_eq_of_lt hi₁]
        · have hlt' : i₁ < i₂ := by omega
          rw [Nat.mod_eq_of_lt (by omega : i₁ + C.length - i₂ < C.length),
            show i₂ + (i₁ + C.length - i₂) = i₁ + C.length by omega,
            Nat.add_mod_right, Nat.mod_eq_of_lt hi₁]
      by_contra hno; push Not at hno
      have hind : ∀ d : ℕ, d ≤ dist →
          C[(i₂ + d) % C.length]'(Nat.mod_lt _ (by omega)) ∈ Int₂ := by
        intro d
        induction d with
        | zero => intro _; simpa [Nat.mod_eq_of_lt hi₂] using (hCi₂ ▸ hx₂)
        | succ d ih =>
          intro hd
          have hprev := ih (by omega)
          have hstep := hC'.2.2 ((i₂ + d) % C.length) (Nat.mod_lt _ (by omega))
          have hmod : ((i₂ + d) % C.length + 1) % C.length = (i₂ + (d + 1)) % C.length := by
            rw [Nat.add_mod _ 1, Nat.mod_mod, ← Nat.add_mod, add_assoc]
          simp only [hmod] at hstep
          have hsub := hC_sub _ (List.getElem_mem (Nat.mod_lt (i₂ + (d + 1)) (by omega)))
          rcases hsub with hanc | (h1 | h2)
          · by_cases hlt : d + 1 < dist
            · exact (hno (d + 1) (by omega) hlt hanc).elim
            · have heq : d + 1 = dist := by omega
              simp only [heq, hdist_end] at hanc
              exact (Set.disjoint_left.mp hdisj_anc₁ hanc (hCi₁ ▸ hx₁)).elim
          · exact (hno_edge _ h1 _ hprev (radialGraph_le_augRadialGraph M hstep.symm)).elim
          · exact h2
      have hcontra := hind dist le_rfl
      simp only [hdist_end] at hcontra
      exact Set.disjoint_left.mp hdisj_int (hCi₁ ▸ hx₁) hcontra
    obtain ⟨d₂, hd₂0, hd₂lt, hb⟩ := hcross2
    refine ⟨(i₁ + d₁) % C.length, (i₂ + d₂) % C.length, Nat.mod_lt _ (by omega),
      Nat.mod_lt _ (by omega), ?_, ha, hb⟩
    have hne12 : i₁ ≠ i₂ := fun h ↦ Set.disjoint_left.mp hdisj_int (hCi₁ ▸ hx₁) (h ▸ hCi₂ ▸ hx₂)
    by_cases hlt : i₁ < i₂
    · have h1 : (i₂ + C.length - i₁) % C.length = i₂ - i₁ := by
        rw [show i₂ + C.length - i₁ = (i₂ - i₁) + C.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      have h2 : (i₁ + C.length - i₂) % C.length = i₁ + C.length - i₂ := Nat.mod_eq_of_lt (by omega)
      rw [h1] at hd₁lt; rw [h2] at hd₂lt
      rw [Nat.mod_eq_of_lt (by omega)]
      by_cases hwrap : i₂ + d₂ < C.length
      · rw [Nat.mod_eq_of_lt hwrap]; omega
      · rw [show i₂ + d₂ = (i₂ + d₂ - C.length) + C.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
    · have h1 : (i₂ + C.length - i₁) % C.length = i₂ + C.length - i₁ := Nat.mod_eq_of_lt (by omega)
      have h2 : (i₁ + C.length - i₂) % C.length = i₁ - i₂ := by
        rw [show i₁ + C.length - i₂ = (i₁ - i₂) + C.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]
      rw [h1] at hd₁lt; rw [h2] at hd₂lt
      rw [Nat.mod_eq_of_lt (by omega : i₂ + d₂ < C.length)]
      by_cases hwrap : i₁ + d₁ < C.length
      · rw [Nat.mod_eq_of_lt hwrap]; omega
      · rw [show i₁ + d₁ = (i₁ + d₁ - C.length) + C.length by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega
  have hnone_in_int : ∀ (k : ℕ) (hk : k < π.len), π.seq[k]'hk = none →
      ∃ I ∈ patternIntervals π, isInternalSlotOf π.len I k = true := by
    intro k hk hnone
    obtain ⟨a₀, b₀, ha₀, hb₀, hab₀, hCa₀, hCb₀⟩ := htwo_anc
    have hsome_ex : ∀ (x : ℕ) (hx : x < C.length), C[x]'hx ∈ Set.range anc →
        (π.seq[x]?.join).isSome := by
      intro x hx hxr
      rw [List.getElem?_eq_getElem (by rw [show π.seq.length = C.length from hπlen]; exact hx)]
      simp only [π, seq, List.getElem_map, Option.join_some]
      have hxr' : ∃ i : Fin t, anc i = C[x]'hx := hxr
      simp [hxr']
    have hsub_mod : ∀ (u w : ℕ), u < π.len → w < π.len →
        (u + π.len - (u + π.len - w) % π.len) % π.len = w := by
      intro u w hu hw
      by_cases hlt : w < u
      · rw [show u + π.len - w = (u - w) + π.len by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : u - w < π.len),
          show u + π.len - (u - w) = w + π.len by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hw]
      · by_cases heq : w = u
        · subst heq; simp [Nat.mod_eq_of_lt hu]
        · rw [Nat.mod_eq_of_lt (by omega : u + π.len - w < π.len),
            show u + π.len - (u + π.len - w) = w by omega, Nat.mod_eq_of_lt hw]
    have hadd_mod : ∀ (u w : ℕ), u < π.len → w < π.len →
        (u + (w + π.len - u) % π.len) % π.len = w := by
      intro u w hu hw
      by_cases hlt : u < w
      · rw [show w + π.len - u = (w - u) + π.len by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : w - u < π.len),
          show u + (w - u) = w by omega, Nat.mod_eq_of_lt hw]
      · by_cases heq : u = w
        · subst heq; simp [Nat.mod_eq_of_lt hu]
        · rw [Nat.mod_eq_of_lt (by omega : w + π.len - u < π.len),
            show u + (w + π.len - u) = w + π.len by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hw]
    have hex_bwd : ∃ d : ℕ, 0 < d ∧ d < π.len ∧ (π.seq[(k + π.len - d) % π.len]?.join).isSome := by
      by_cases hka : k = a₀
      · refine ⟨(k + π.len - b₀) % π.len, ?_, Nat.mod_lt _ (by omega), ?_⟩
        · by_cases hlt : b₀ < k
          · rw [show k + π.len - b₀ = (k - b₀) + π.len by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : k - b₀ < π.len)]; omega
          · rw [Nat.mod_eq_of_lt (by omega : k + π.len - b₀ < π.len)]; omega
        · rw [hsub_mod k b₀ hk (by omega)]; exact hsome_ex b₀ hb₀ hCb₀
      · refine ⟨(k + π.len - a₀) % π.len, ?_, Nat.mod_lt _ (by omega), ?_⟩
        · by_cases hlt : a₀ < k
          · rw [show k + π.len - a₀ = (k - a₀) + π.len by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : k - a₀ < π.len)]; omega
          · rw [Nat.mod_eq_of_lt (by omega : k + π.len - a₀ < π.len)]; omega
        · rw [hsub_mod k a₀ hk (by omega)]; exact hsome_ex a₀ ha₀ hCa₀
    let db := Nat.find hex_bwd
    obtain ⟨hdb0, hdblt, hdb_some⟩ := Nat.find_spec hex_bwd
    let p := (k + π.len - db) % π.len
    have hp_lt : p < π.len := Nat.mod_lt _ (by omega)
    have hp_add : (p + db) % π.len = k := by
      dsimp only [p]
      by_cases hle : db ≤ k
      · rw [show k + π.len - db = (k - db) + π.len by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega : k - db < π.len), show k - db + db = k by omega,
          Nat.mod_eq_of_lt hk]
      · rw [Nat.mod_eq_of_lt (by omega : k + π.len - db < π.len),
          show k + π.len - db + db = k + π.len by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hk]
    have hex_fwd : ∃ d : ℕ, 0 < d ∧ d < π.len ∧ (π.seq[(k + d) % π.len]?.join).isSome := by
      by_cases hka : k = a₀
      · refine ⟨(b₀ + π.len - k) % π.len, ?_, Nat.mod_lt _ (by omega), ?_⟩
        · by_cases hlt : k < b₀
          · rw [show b₀ + π.len - k = (b₀ - k) + π.len by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : b₀ - k < π.len)]; omega
          · rw [Nat.mod_eq_of_lt (by omega : b₀ + π.len - k < π.len)]; omega
        · rw [hadd_mod k b₀ hk (by omega)]; exact hsome_ex b₀ hb₀ hCb₀
      · refine ⟨(a₀ + π.len - k) % π.len, ?_, Nat.mod_lt _ (by omega), ?_⟩
        · by_cases hlt : k < a₀
          · rw [show a₀ + π.len - k = (a₀ - k) + π.len by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : a₀ - k < π.len)]; omega
          · rw [Nat.mod_eq_of_lt (by omega : a₀ + π.len - k < π.len)]; omega
        · rw [hadd_mod k a₀ hk (by omega)]; exact hsome_ex a₀ ha₀ hCa₀
    let df := Nat.find hex_fwd
    obtain ⟨hdf0, hdflt, hdf_some⟩ := Nat.find_spec hex_fwd
    have hsum_lt : db + df < π.len := by
      by_contra hge
      have huniq_some : ∀ x : ℕ, x < π.len → (π.seq[x]?.join).isSome → x = p := by
        intro x hx hxs
        by_contra hxp
        have hxk : x ≠ k := fun h ↦ by
          rw [h, List.getElem?_eq_getElem hk, hnone] at hxs; simp at hxs
        let d_b := (k + π.len - x) % π.len
        let d_f := (x + π.len - k) % π.len
        have hdb_pos : 0 < d_b := by
          dsimp only [d_b]
          by_cases hlt : x < k
          · rw [show k + π.len - x = (k - x) + π.len by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : k - x < π.len)]; omega
          · rw [Nat.mod_eq_of_lt (by omega : k + π.len - x < π.len)]; omega
        have hdf_pos : 0 < d_f := by
          dsimp only [d_f]
          by_cases hlt : k < x
          · rw [show x + π.len - k = (x - k) + π.len by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : x - k < π.len)]; omega
          · rw [Nat.mod_eq_of_lt (by omega : x + π.len - k < π.len)]; omega
        have hsum_d : d_b + d_f = π.len := by
          dsimp only [d_b, d_f]
          by_cases hlt : x < k
          · rw [show k + π.len - x = (k - x) + π.len by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : k - x < π.len),
              Nat.mod_eq_of_lt (by omega : x + π.len - k < π.len)]; omega
          · rw [Nat.mod_eq_of_lt (by omega : k + π.len - x < π.len),
              show x + π.len - k = (x - k) + π.len by omega, Nat.add_mod_right,
              Nat.mod_eq_of_lt (by omega : x - k < π.len)]; omega
        have hge_db : db ≤ d_b := by
          refine Nat.find_min' hex_bwd ⟨hdb_pos, Nat.mod_lt _ (by omega), ?_⟩
          rwa [hsub_mod k x hk hx]
        have hge_df : df ≤ d_f := by
          refine Nat.find_min' hex_fwd ⟨hdf_pos, Nat.mod_lt _ (by omega), ?_⟩
          rwa [hadd_mod k x hk hx]
        have hd_eq : db = d_b := by omega
        apply hxp
        dsimp only [p]; rw [hd_eq]; exact (hsub_mod k x hk hx).symm
      exact hab₀ ((huniq_some a₀ (by omega) (hsome_ex a₀ ha₀ hCa₀)).trans
        (huniq_some b₀ (by omega) (hsome_ex b₀ hb₀ hCb₀)).symm)
    refine ⟨(p, db + df), (mem_patternIntervals_iff π).mpr ((isPatternInterval_iff π _).mpr
      ⟨hp_lt, by omega, hsum_lt, hdb_some, ?_, fun s hsl hs0 ↦ ?_⟩),
      isInternalSlotOf_eq_true.mpr ⟨db, hdb0, by omega, hp_add⟩⟩
    · have hmod : (p + (db + df)) % π.len = (k + df) % π.len := by
        rw [← add_assoc, Nat.add_mod _ df, hp_add, Nat.mod_eq_of_lt hdflt]
      rwa [hmod]
    · by_cases hs_lt : s < db
      · have hnot := Nat.find_min hex_bwd (m := db - s) (by omega)
        have hmod : (p + s) % π.len = (k + π.len - (db - s)) % π.len :=
          mod_eq_of_add_mod_eq (by omega) (by
            rw [show p + s + (db - s) = p + db by omega, hp_add,
              show k + π.len - (db - s) + (db - s) = k + π.len by omega,
              Nat.add_mod_right, Nat.mod_eq_of_lt hk])
        rw [hmod]
        cases h : π.seq[(k + π.len - (db - s)) % π.len]?.join with
        | none => rfl
        | some i => exact (hnot ⟨by omega, by omega, by simp [h]⟩).elim
      · by_cases hs_eq : s = db
        · subst hs_eq; rw [hp_add, List.getElem?_eq_getElem hk, hnone]; rfl
        · have hnot := Nat.find_min hex_fwd (m := s - db) (by omega)
          have hmod : (p + s) % π.len = (k + (s - db)) % π.len := by
            rw [show p + s = (p + db) + (s - db) by omega, Nat.add_mod _ (s - db),
              hp_add, Nat.mod_eq_of_lt (by omega : s - db < π.len)]
          rw [hmod]
          cases h : π.seq[(k + (s - db)) % π.len]?.join with
          | none => rfl
          | some i => exact (hnot ⟨by omega, by omega, by simp [h]⟩).elim
  have _ : Finite (Face M) := finite_face M
  let Q_C : PartialSol (V ⊕ Face M) :=
    { slot := C.map some
      tripleCands := (List.range C.length).map fun k ↦
        match C[k]?, C[(k + 1) % C.length]?, C[(k + 2) % C.length]? with
        | some (.inl u), some (.inr f), some (.inl w) =>
          some (((Set.toFinite (StepCand M u f w)).toFinset.toList).map Sum.inr)
        | _, _, _ => none }
  have hQ_C_val : IsValidPartialSol M anc (Int₁ ∪ Int₂) π (patternIntervals π) Q_C := by
    refine ⟨by simp [Q_C, hπlen], by simp [Q_C, hπlen], ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have hget : Q_C.slot[k]?.join = some (C[k]'(by omega)) := by
        simp [Q_C, show k < C.length by omega]
      cases hseq : π.seq[k]'hk with
      | some i =>
        dsimp only
        have hseq' : (if h : ∃ j, anc j = C[k]'(by omega) then some h.choose else none) = some i :=
          by simpa [π, seq] using hseq
        split_ifs at hseq' with hex
        have : hex.choose = i := Option.some.inj hseq'
        rw [hget, ← this, hex.choose_spec]
      | none =>
        have hex := hnone_in_int k hk hseq
        rw [ite_eq_left hex]
        have hnot_anc : C[k]'(by omega) ∉ Set.range anc := by
          have hseq' : (if h : ∃ j, anc j = C[k]'(by omega) then some h.choose else none) = none :=
            by simpa [π, seq] using hseq
          split_ifs at hseq' with h1
          exact h1
        rcases hC_sub (C[k]'(by omega)) (List.getElem_mem (by omega)) with hanc | hint
        · exact (hnot_anc hanc).elim
        · exact ⟨C[k]'(by omega), hint, hget⟩
    · have hf : Q_C.slot.filterMap id = C := by
        dsimp only [Q_C]
        have haux : ∀ L : List (V ⊕ Face M), (L.map some).filterMap id = L := by
          intro L; induction L with | nil => rfl | cons a l _ => simp
        exact haux C
      rw [hf]; exact hC'.2.1
    · intro k hk x y hx hy
      have h1 : x = C[k]'(by omega) := Option.some.inj (by
        simpa [Q_C, List.getElem?_map, show k < C.length by omega] using hx.symm)
      have h2 : y = C[(k + 1) % C.length]'(Nat.mod_lt _ (by omega)) := Option.some.inj (by
        simpa [Q_C, List.getElem?_map, hπlen, Nat.mod_lt _ (by omega : 0 < C.length)] using hy.symm)
      rw [h1, h2]; exact hC'.2.2 k (by omega)
    · intro a b ha hb u w hua hwb hadj
      have hCa : C[a]'(by omega) = .inl u := Option.some.inj (by
        simpa [Q_C, List.getElem?_map, show a < C.length by omega] using hua)
      have hCb : C[b]'(by omega) = .inl w := Option.some.inj (by
        simpa [Q_C, List.getElem?_map, show b < C.length by omega] using hwb)
      have hfac := (isGChordlessCycle_iff.mp hC_ch).2 u w
        (mem_radialVerts.mpr (hCa ▸ List.getElem_mem _))
        (mem_radialVerts.mpr (hCb ▸ List.getElem_mem _)) hadj
      obtain ⟨i, hi, f, hincf, hcases⟩ :=
        (isCycleFacialEdge_iff (M := M) (C := C) (u := u) (w := w)).mp hfac
      have hnot_both : ∀ {x y : ℕ}, x < π.len → y < π.len →
          (x + 2) % π.len = y → (y + 2) % π.len = x → False := by
        intro x y hx hy hxy hyx
        rcases lt_or_ge (x + 2) π.len with hx2 | hx2 <;>
          rcases lt_or_ge (y + 2) π.len with hy2 | hy2
        · rw [Nat.mod_eq_of_lt hx2] at hxy; rw [Nat.mod_eq_of_lt hy2] at hyx; omega
        · rw [Nat.mod_eq_of_lt hx2] at hxy
          rw [Nat.mod_eq_sub_mod hy2, Nat.mod_eq_of_lt (by omega)] at hyx; omega
        · rw [Nat.mod_eq_sub_mod hx2, Nat.mod_eq_of_lt (by omega)] at hxy
          rw [Nat.mod_eq_of_lt hy2] at hyx; omega
        · rw [Nat.mod_eq_sub_mod hx2, Nat.mod_eq_of_lt (by omega)] at hxy
          rw [Nat.mod_eq_sub_mod hy2, Nat.mod_eq_of_lt (by omega)] at hyx; omega
      rcases hcases with ⟨hCi, hCi1, hCi2⟩ | ⟨hCi, hCi1, hCi2⟩
      · have hia : i = a := (List.Nodup.getElem_inj_iff hC'.2.1).mp (hCi.trans hCa.symm)
        have hi2b : (i + 2) % C.length = b :=
          (List.Nodup.getElem_inj_iff hC'.2.1).mp (hCi2.trans hCb.symm)
        subst i
        have hdist_ab : (a + 2) % π.len = b := by simpa [hπlen] using hi2b
        refine ⟨Or.inl hdist_ab, fun f' _ hf' ↦ ?_,
          fun f' hdist _ ↦ (hnot_both ha hb hdist_ab hdist).elim⟩
        have hCf' : C[(a + 1) % C.length]'(Nat.mod_lt _ (by omega)) = .inr f' :=
          Option.some.inj (by
            simpa [Q_C, List.getElem?_map, hπlen, Nat.mod_lt _ (by omega : 0 < C.length)] using hf')
        have : f = f' := Sum.inr.inj (hCi1.symm.trans hCf')
        exact this ▸ hincf
      · have hib : i = b := (List.Nodup.getElem_inj_iff hC'.2.1).mp (hCi.trans hCb.symm)
        have hi2a : (i + 2) % C.length = a :=
          (List.Nodup.getElem_inj_iff hC'.2.1).mp (hCi2.trans hCa.symm)
        subst i
        have hdist_ba : (b + 2) % π.len = a := by simpa [hπlen] using hi2a
        refine ⟨Or.inr hdist_ba, fun f' hdist _ ↦ (hnot_both ha hb hdist hdist_ba).elim,
          fun f' _ hf' ↦ ?_⟩
        have hCf' : C[(b + 1) % C.length]'(Nat.mod_lt _ (by omega)) = .inr f' :=
          Option.some.inj (by
            simpa [Q_C, List.getElem?_map, hπlen, Nat.mod_lt _ (by omega : 0 < C.length)] using hf')
        have : f = f' := Sum.inr.inj (hCi1.symm.trans hCf')
        exact this ▸ hincf
    · intro k hk
      have hk' : k < C.length := by omega
      have h0 : Q_C.slot[k]?.join = some (C[k]'hk') := by simp [Q_C, hk']
      have h1 : Q_C.slot[(k + 1) % π.len]?.join =
          some (C[(k + 1) % C.length]'(Nat.mod_lt _ (by omega))) := by
        simp [Q_C, hπlen, Nat.mod_lt _ (by omega : 0 < C.length)]
      have h2 : Q_C.slot[(k + 2) % π.len]?.join =
          some (C[(k + 2) % C.length]'(Nat.mod_lt _ (by omega))) := by
        simp [Q_C, hπlen, Nat.mod_lt _ (by omega : 0 < C.length)]
      rw [h0, h1, h2]
      simp only [Q_C, List.getElem?_map, List.getElem?_range hk', Option.map_some,
        Option.join_some, List.getElem?_eq_getElem hk',
        List.getElem?_eq_getElem (Nat.mod_lt (k + 1) (by omega : 0 < C.length)),
        List.getElem?_eq_getElem (Nat.mod_lt (k + 2) (by omega : 0 < C.length))]
      cases C[k]'hk' <;> cases C[(k + 1) % C.length]'(Nat.mod_lt _ (by omega)) <;>
        cases C[(k + 2) % C.length]'(Nat.mod_lt _ (by omega)) <;> simp
  obtain ⟨J₁, J₂, hpart, Q₁, Q₂, hQ₁v, hQ₂v, hmerge_eq⟩ :=
    split_valid_partialSol hno_edge (List.Sublist.refl _) hQ_C_val
  have hJ₁_ne : J₁ ≠ [] := by
    intro hemp
    obtain ⟨x₁, hx₁C, hx₁⟩ := huse1
    obtain ⟨k, hk, hCk⟩ := List.getElem_of_mem hx₁C
    have h1 : (mergePartialSol (planarLocalAncInfo M anc) Q₁ Q₂).slot[k]?.join = some x₁ := by
      rw [hmerge_eq]; simp [Q_C, hk, hCk]
    have hnot_anc : x₁ ∉ Set.range anc := fun h ↦ Set.disjoint_left.mp hdisj_anc₁ h hx₁
    have hseq_none : π.seq[k]'(by omega) = none := by
      simp only [π, seq, List.getElem_map]; rw [hCk]
      simp only [Set.mem_range, not_exists] at hnot_anc; simp [hnot_anc]
    have hp1 := hQ₁v.place k (by omega); rw [hseq_none, hemp] at hp1
    simp only [List.not_mem_nil, false_and, exists_false, ↓reduceIte] at hp1
    have hp2 := hQ₂v.place k (by omega); rw [hseq_none] at hp2
    have hms : (mergePartialSol (planarLocalAncInfo M anc) Q₁ Q₂).slot[k]?.join =
        Q₂.slot[k]?.join := by
      simp only [mergePartialSol_slot, hQ₁v.slot_length, List.getElem?_map,
        List.getElem?_range (show k < π.len by omega), Option.map_some, Option.join_some, hp1]
    rw [hms] at h1
    split_ifs at hp2 with hex2
    · obtain ⟨w, hw, hweq⟩ := hp2
      rw [h1] at hweq; exact Set.disjoint_left.mp hdisj_int hx₁ ((Option.some.inj hweq) ▸ hw)
    · rw [hp2] at h1; simp at h1
  have hJ₂_ne : J₂ ≠ [] := by
    intro hemp
    obtain ⟨x₂, hx₂C, hx₂⟩ := huse2
    obtain ⟨k, hk, hCk⟩ := List.getElem_of_mem hx₂C
    have h1 : (mergePartialSol (planarLocalAncInfo M anc) Q₁ Q₂).slot[k]?.join = some x₂ := by
      rw [hmerge_eq]; simp [Q_C, hk, hCk]
    have hnot_anc : x₂ ∉ Set.range anc := fun h ↦ Set.disjoint_left.mp hdisj_anc₂ h hx₂
    have hseq_none : π.seq[k]'(by omega) = none := by
      simp only [π, seq, List.getElem_map]; rw [hCk]
      simp only [Set.mem_range, not_exists] at hnot_anc; simp [hnot_anc]
    have hp2 := hQ₂v.place k (by omega); rw [hseq_none, hemp] at hp2
    simp only [List.not_mem_nil, false_and, exists_false, ↓reduceIte] at hp2
    have hp1 := hQ₁v.place k (by omega); rw [hseq_none] at hp1
    have hms : (mergePartialSol (planarLocalAncInfo M anc) Q₁ Q₂).slot[k]?.join =
        Q₁.slot[k]?.join := by
      simp only [mergePartialSol_slot, hQ₁v.slot_length, List.getElem?_map,
        List.getElem?_range (show k < π.len by omega), Option.map_some, Option.join_some]
      cases Q₁.slot[k]?.join <;> simp [hp2]
    rw [hms] at h1
    split_ifs at hp1 with hex1
    · obtain ⟨w, hw, hweq⟩ := hp1
      rw [h1] at hweq; exact Set.disjoint_left.mp hdisj_int ((Option.some.inj hweq) ▸ hw) hx₂
    · rw [hp1] at h1; simp at h1
  exact ⟨π, J₁, J₂, hπlen, hpart, hJ₁_ne, hJ₂_ne, Q₁, Q₂, hQ₁v, hQ₂v, hmerge_eq⟩

end DPPigeonhole

end Papers.arxiv_2607_13677
