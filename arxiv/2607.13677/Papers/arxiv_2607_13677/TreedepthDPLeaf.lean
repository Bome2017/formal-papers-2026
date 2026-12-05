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
# Treedepth Dynamic Programming: Leaf Base Case (`lem_dp_base`)

This module formalizes the leaf base case of the dynamic programming algorithm in Section 4.4 of
Yi-Jun Chang, Yi-Xuan Lee, and Meng-Tsung Tsai, *"Local Certification of Vertex and Edge
Connectivity"* (`arXiv:2607.13677`, `main.tex:1074-1099`):

- `isLeafPartialSol`, `mkLeafPartialSol`, `isLeafBadCycle`, and `CheckLeafDP` (polymorphic in the
  node-ID carrier `α`);
- `lem_dp_base`: existence, soundness, and completeness of leaf DP tables under `CheckLeafDP`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

section DPLeaf

variable {V : Type*} [Finite V] {G : SimpleGraph V}

private def leafAncIdx {t : ℕ} (π : CyclePattern t) (J : List (ℕ × ℕ)) (k : ℕ) :
    Option (Fin (t + 1)) :=
  match π.seq[k]?.join with
  | some i => some i.castSucc
  | none =>
    if J.any (fun I ↦ isInternalSlotOf π.len I k) then some (Fin.last t) else none

/-- Local check that a `PartialSol α` is valid at a leaf `v : α` with extended boundary
`infoV : LocalAncInfo α (t + 1)` (where `Fin.last t` denotes `v`). -/
def isLeafPartialSol {α : Type*} [DecidableEq α] {t : ℕ}
    (infoV : LocalAncInfo α (t + 1)) (v : α)
    (π : CyclePattern t) (J : List (ℕ × ℕ)) (Q : PartialSol α) : Bool :=
  let m := π.len
  decide (Q.slot.length = m) &&
  decide (Q.tripleCands.length = m) &&
  (List.range m).all (fun k ↦
    match leafAncIdx π J k with
    | some idx => Q.slot[k]?.join == some (if idx.1 < t then infoV.anc idx else v)
    | none => Q.slot[k]?.join == none) &&
  decide (Q.slot.filterMap id).Nodup &&
  (List.range m).all (fun k ↦
    match leafAncIdx π J k, leafAncIdx π J ((k + 1) % m) with
    | some i, some j => infoV.adjRad i j
    | _, _ => true) &&
  (List.range m).all (fun a ↦
    (List.range m).all (fun b ↦
      match leafAncIdx π J a, leafAncIdx π J b with
      | some ia, some ib =>
        if infoV.adjG ia ib then
          decide ((a + 2) % m = b ∨ (b + 2) % m = a) &&
          (if (a + 2) % m = b then
            match Q.slot[(a + 1) % m]?.join with
            | some f => decide (f ∈ infoV.edgeFaces ia ib)
            | none => true
          else true) &&
          (if (b + 2) % m = a then
            match Q.slot[(b + 1) % m]?.join with
            | some f => decide (f ∈ infoV.edgeFaces ia ib)
            | none => true
          else true)
        else true
      | _, _ => true)) &&
  (List.range m).all (fun k ↦
    match leafAncIdx π J k, leafAncIdx π J ((k + 1) % m), leafAncIdx π J ((k + 2) % m) with
    | some iu, some ifa, some iw =>
      let u := infoV.anc iu
      let f := infoV.anc ifa
      let w := infoV.anc iw
      if infoV.isVert u && !infoV.isVert f && infoV.isVert w then
        Q.tripleCands[k]?.join == some (infoV.stepCand iu iw f)
      else Q.tripleCands[k]?.join == none
    | _, _, _ => Q.tripleCands[k]?.join == none)

/-- Canonical `PartialSol` constructed at a leaf `v` for `(π, J)`: since `D(v) = {v}` is a
singleton, there is at most one possible `slot` assignment. -/
def mkLeafPartialSol {α : Type*} [DecidableEq α] {t : ℕ}
    (infoV : LocalAncInfo α (t + 1)) (π : CyclePattern t) (J : List (ℕ × ℕ)) : PartialSol α :=
  let m := π.len
  let slot := (List.range m).map fun k ↦ (leafAncIdx π J k).map infoV.anc
  let tripleCands := (List.range m).map fun k ↦
    match leafAncIdx π J k, leafAncIdx π J ((k + 1) % m), leafAncIdx π J ((k + 2) % m) with
    | some iu, some ifa, some iw =>
      let u := infoV.anc iu
      let f := infoV.anc ifa
      let w := infoV.anc iw
      if infoV.isVert u && !infoV.isVert f && infoV.isVert w then
        some (infoV.stepCand iu iw f)
      else none
    | _, _, _ => none
  ⟨slot, tripleCands⟩

private def leafBadCands {α : Type*} [DecidableEq α] {t : ℕ}
    (infoV : LocalAncInfo α (t + 1)) (idxs : List (Fin (t + 1))) : List (List α) :=
  let m := idxs.length
  (List.range m).filterMap fun k ↦
    match idxs[k]?, idxs[(k + 1) % m]?, idxs[(k + 2) % m]? with
    | some iu, some ifa, some iw =>
      if infoV.isVert (infoV.anc iu) && !infoV.isVert (infoV.anc ifa) &&
          infoV.isVert (infoV.anc iw) then
        some (infoV.stepCand iu iw (infoV.anc ifa))
      else none
    | _, _, _ => none

/-- Local leaf cycle-length predicate: checks whether `idxs : List (Fin (t + 1))` encodes a
`G`-chordless non-`G`-facial cycle of length `≤ 10` inside `A(v) ∪ {v}` using only `infoV`. -/
def isLeafBadCycle {α : Type*} [DecidableEq α] {t : ℕ} (infoV : LocalAncInfo α (t + 1))
    (idxs : List (Fin (t + 1))) : Bool :=
  let m := idxs.length
  decide (6 ≤ m ∧ m ≤ 10 ∧ m % 2 = 0) &&
  decide idxs.Nodup &&
  (List.range m).all (fun k ↦
    match idxs[k]?, idxs[(k + 1) % m]? with
    | some i, some j => infoV.adjRad i j
    | _, _ => false) &&
  (List.range m).all (fun a ↦
    (List.range m).all (fun b ↦
      match idxs[a]?, idxs[b]? with
      | some ia, some ib =>
        if infoV.adjG ia ib then
          decide ((a + 2) % m = b ∨ (b + 2) % m = a) &&
          (if (a + 2) % m = b then
            match idxs[(a + 1) % m]? with
            | some ifa => decide (infoV.anc ifa ∈ infoV.edgeFaces ia ib)
            | none => false
          else true) &&
          (if (b + 2) % m = a then
            match idxs[(b + 1) % m]? with
            | some ifa => decide (infoV.anc ifa ∈ infoV.edgeFaces ia ib)
            | none => false
          else true)
        else true
      | _, _ => false)) &&
  match leafBadCands infoV idxs with
  | [] => false
  | S₀ :: rest => !(S₀.any fun g ↦ rest.all fun S ↦ g ∈ S)

/-- Locally checkable specification of a leaf DP table `T` from `infoV : LocalAncInfo α (t + 1)`
(`main.tex:1074-1099`). -/
structure CheckLeafDP {α : Type*} [DecidableEq α] {t : ℕ}
    (infoV : LocalAncInfo α (t + 1)) (v : α) (T : DPTable α t) : Prop where
  /-- Valid-sublist entries match the unique leaf partial solution when valid. -/
  entries_good : ∀ sd : StateDesc t,
    sd.2.Sublist (patternIntervals sd.1) →
    let Q₀ := mkLeafPartialSol infoV sd.1 sd.2
    T.entries sd = if isLeafPartialSol infoV v sd.1 sd.2 Q₀ then [Q₀] else []
  /-- Non-sublist descriptors have empty entry lists. -/
  entries_bad : ∀ sd : StateDesc t, ¬ sd.2.Sublist (patternIntervals sd.1) →
    T.entries sd = []
  /-- Capped length bound `T.ell ≤ 10`. -/
  ell_le : T.ell ≤ 10
  /-- Witness for `T.ell < 10`. -/
  ell_wit : T.ell < 10 → ∃ idxs : List (Fin (t + 1)), isLeafBadCycle infoV idxs = true ∧
    idxs.length = T.ell
  /-- Minimality of `T.ell` over all local leaf bad cycles. -/
  ell_min : ∀ idxs : List (Fin (t + 1)), isLeafBadCycle infoV idxs = true → T.ell ≤ idxs.length

omit [Finite V] in
private lemma isLeafPartialSol_iff_valid {M : PlanarMap G} [DecidableEq (V ⊕ Face M)] {t : ℕ}
    {anc : Fin t → V ⊕ Face M} {v : V ⊕ Face M}
    {π : CyclePattern t} {J : List (ℕ × ℕ)} :
    let ancV : Fin (t + 1) → V ⊕ Face M := fun i ↦
      if hi : i.1 < t then anc ⟨i.1, hi⟩ else v
    let infoV := planarLocalAncInfo M ancV
    (isLeafPartialSol infoV v π J (mkLeafPartialSol infoV π J) = true ↔
      IsValidPartialSol M anc {v} π J (mkLeafPartialSol infoV π J)) ∧
    ∀ Q : PartialSol (V ⊕ Face M), IsValidPartialSol M anc {v} π J Q →
      Q.slot = (mkLeafPartialSol infoV π J).slot := by
  intro ancV infoV
  have hancV_cast : ∀ i : Fin t, ancV i.castSucc = anc i := fun i ↦ by simp [ancV, i.2]
  have hancV_last : ancV (Fin.last t) = v := by simp [ancV]
  let Q₀ := mkLeafPartialSol infoV π J
  have hQ₀_slot : ∀ (k : ℕ) (hk : k < π.len),
      Q₀.slot[k]?.join = (leafAncIdx π J k).map ancV := by
    intro k hk
    simp only [Q₀, mkLeafPartialSol, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.join_some, infoV, planarLocalAncInfo_anc]
  have hQ₀_cands : ∀ (k : ℕ) (hk : k < π.len),
      Q₀.tripleCands[k]?.join =
        match leafAncIdx π J k, leafAncIdx π J ((k + 1) % π.len),
            leafAncIdx π J ((k + 2) % π.len) with
        | some iu, some ifa, some iw =>
          if (ancV iu).isLeft && !(ancV ifa).isLeft && (ancV iw).isLeft then
            some (infoV.stepCand iu iw (ancV ifa))
          else none
        | _, _, _ => none := by
    intro k hk
    simp only [Q₀, mkLeafPartialSol, List.getElem?_map, List.getElem?_range hk,
      Option.map_some, Option.join_some, infoV, planarLocalAncInfo_anc,
      planarLocalAncInfo_isVert]
  have hslot_eq : ∀ Q : PartialSol (V ⊕ Face M), IsValidPartialSol M anc {v} π J Q →
      Q.slot = Q₀.slot := by
    intro Q ⟨hslen, _, hplace, _, _, _, _⟩
    refine List.ext_getElem (by simp [hslen, Q₀, mkLeafPartialSol]) fun k hk₁ hk₂ ↦ ?_
    have hk : k < π.len := by omega
    have h1 : Q.slot[k]?.join = Q.slot[k]'hk₁ := by rw [List.getElem?_eq_getElem hk₁]; rfl
    have h2 : Q₀.slot[k]?.join = Q₀.slot[k]'hk₂ := by rw [List.getElem?_eq_getElem hk₂]; rfl
    rw [← h1, ← h2, hQ₀_slot k hk]
    have hp := hplace k hk
    dsimp only [leafAncIdx]
    rw [List.getElem?_eq_getElem hk]; dsimp only [Option.join_some]
    cases hseq : π.seq[k]'hk with
    | some i =>
      rw [hseq] at hp; simpa [hancV_cast] using hp
    | none =>
      rw [hseq] at hp
      by_cases hex : ∃ I ∈ J, isInternalSlotOf π.len I k = true
      · have hany : J.any (fun I ↦ isInternalSlotOf π.len I k) = true := List.any_eq_true.mpr hex
        rw [ite_eq_left hex] at hp
        obtain ⟨w, hw, hweq⟩ := hp
        rw [Set.mem_singleton_iff.mp hw] at hweq
        simp [hany, hancV_last, hweq]
      · have hany : J.any (fun I ↦ isInternalSlotOf π.len I k) = false :=
          Bool.eq_false_iff.mpr fun h ↦ hex (List.any_eq_true.mp h)
        rw [ite_eq_right hex] at hp
        simp [hany, hp]
  refine ⟨?_, hslot_eq⟩
  have hQ₀_len : Q₀.slot.length = π.len := by simp [Q₀, mkLeafPartialSol]
  have hQ₀_clen : Q₀.tripleCands.length = π.len := by simp [Q₀, mkLeafPartialSol]
  have hplace_Q₀ : ∀ (k : ℕ) (hk : k < π.len),
      match π.seq[k]'hk with
      | some i => Q₀.slot[k]?.join = some (anc i)
      | none =>
        if ∃ I ∈ J, isInternalSlotOf π.len I k = true then
          ∃ w ∈ ({v} : Set (V ⊕ Face M)), Q₀.slot[k]?.join = some w
        else Q₀.slot[k]?.join = none := by
    intro k hk
    rw [hQ₀_slot k hk]; dsimp only [leafAncIdx]
    rw [List.getElem?_eq_getElem hk]; dsimp only [Option.join_some]
    cases hseq : π.seq[k]'hk with
    | some i => simp [hancV_cast]
    | none =>
      by_cases hex : ∃ I ∈ J, isInternalSlotOf π.len I k = true
      · have hany : J.any (fun I ↦ isInternalSlotOf π.len I k) = true := List.any_eq_true.mpr hex
        rw [ite_eq_left hex]; exact ⟨v, rfl, by simp [hany, hancV_last]⟩
      · have hany : J.any (fun I ↦ isInternalSlotOf π.len I k) = false :=
          Bool.eq_false_iff.mpr fun h ↦ hex (List.any_eq_true.mp h)
        rw [ite_eq_right hex]; simp [hany]
  have hcand_Q₀ : ∀ (k : ℕ) (hk : k < π.len),
      match Q₀.slot[k]?.join, Q₀.slot[(k + 1) % π.len]?.join, Q₀.slot[(k + 2) % π.len]?.join with
      | some (.inl u), some (.inr f), some (.inl w) =>
        ∃ S : List (V ⊕ Face M), Q₀.tripleCands[k]?.join = some S ∧
          (∀ x ∈ S, ∃ g : Face M, x = .inr g) ∧
          (∀ g : Face M, .inr g ∈ S ↔ g ∈ StepCand M u f w)
      | _, _, _ => Q₀.tripleCands[k]?.join = none := by
    intro k hk
    have hm := π.len_bounds
    rw [hQ₀_slot k hk, hQ₀_slot ((k + 1) % π.len) (Nat.mod_lt _ (by omega)),
      hQ₀_slot ((k + 2) % π.len) (Nat.mod_lt _ (by omega)), hQ₀_cands k hk]
    cases hi0 : leafAncIdx π J k with
    | none => rfl
    | some iu =>
      cases hi1 : leafAncIdx π J ((k + 1) % π.len) with
      | none => simp
      | some ifa =>
        cases hi2 : leafAncIdx π J ((k + 2) % π.len) with
        | none => simp
        | some iw =>
          simp only [Option.map_some]
          cases hu : ancV iu <;> cases hf : ancV ifa <;> cases hw : ancV iw <;> try (simp; done)
          rename_i u f w
          refine ⟨infoV.stepCand iu iw (.inr f), rfl,
            fun _ hx ↦ planarLocalAncInfo_stepCand_inr ancV iu iw f hx,
            fun g ↦ mem_planarLocalAncInfo_stepCand hu hw⟩
  have hslot_check : ∀ k < π.len,
      (match leafAncIdx π J k with
      | some idx => Q₀.slot[k]?.join == some (if idx.1 < t then infoV.anc idx else v)
      | none => Q₀.slot[k]?.join == none) = true := by
    intro k hk
    rw [hQ₀_slot k hk]
    cases hi : leafAncIdx π J k with
    | none => simp
    | some idx =>
      simp only [Option.map_some, beq_iff_eq, Option.some.injEq, infoV, planarLocalAncInfo_anc]
      dsimp only [ancV]
      split_ifs <;> rfl
  have hcand_check : ∀ k < π.len,
      (match leafAncIdx π J k, leafAncIdx π J ((k + 1) % π.len),
          leafAncIdx π J ((k + 2) % π.len) with
      | some iu, some ifa, some iw =>
        let u := infoV.anc iu; let f := infoV.anc ifa; let w := infoV.anc iw
        if infoV.isVert u && !infoV.isVert f && infoV.isVert w then
          Q₀.tripleCands[k]?.join == some (infoV.stepCand iu iw f)
        else Q₀.tripleCands[k]?.join == none
      | _, _, _ => Q₀.tripleCands[k]?.join == none) = true := by
    intro k hk
    rw [hQ₀_cands k hk]
    cases leafAncIdx π J k with
    | none => simp
    | some iu =>
      cases leafAncIdx π J ((k + 1) % π.len) with
      | none => simp
      | some ifa =>
        cases leafAncIdx π J ((k + 2) % π.len) with
        | none => simp
        | some iw =>
          dsimp only
          simp only [infoV, planarLocalAncInfo_anc, planarLocalAncInfo_isVert]
          cases ancV iu <;> cases ancV ifa <;> cases ancV iw <;> simp
  change isLeafPartialSol infoV v π J Q₀ = true ↔ IsValidPartialSol M anc {v} π J Q₀
  simp only [isLeafPartialSol, hQ₀_len, hQ₀_clen, decide_true, Bool.true_and, Bool.and_eq_true,
    List.all_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨_, hnodup⟩, hrad_b⟩, hchord_b⟩, _⟩
    refine ⟨hQ₀_len, hQ₀_clen, hplace_Q₀, hnodup, ?_, ?_, hcand_Q₀⟩
    · intro k hk x y hx hy
      have hm := π.len_bounds
      rw [hQ₀_slot k hk] at hx
      rw [hQ₀_slot ((k + 1) % π.len) (Nat.mod_lt _ (by omega))] at hy
      have hr := hrad_b k hk
      cases h1 : leafAncIdx π J k <;> rw [h1] at hx hr <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hx
      cases h2 : leafAncIdx π J ((k + 1) % π.len) <;> rw [h2] at hy hr <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hy
      subst hx; subst hy
      exact (planarLocalAncInfo_adjRad ancV _ _).mp hr
    · intro a b ha hb u w hua hwb hadj
      have hm := π.len_bounds
      rw [hQ₀_slot a ha] at hua; rw [hQ₀_slot b hb] at hwb
      have hc := hchord_b a ha b hb
      cases h1 : leafAncIdx π J a <;> rw [h1] at hua hc <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hua
      cases h2 : leafAncIdx π J b <;> rw [h2] at hwb hc <;>
        simp only [Option.map_none, Option.map_some, Option.some.injEq, reduceCtorEq] at hwb
      have hadjG : infoV.adjG _ _ = true :=
        (planarLocalAncInfo_adjG ancV _ _).mpr ⟨u, w, hua, hwb, hadj⟩
      simp only [hadjG, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
      refine ⟨hc.1.1, fun f hdist hf ↦ ?_, fun f hdist hf ↦ ?_⟩
      · have h1' := hc.1.2
        simp only [hdist, ↓reduceIte, hf, decide_eq_true_eq] at h1'
        exact ((mem_planarLocalAncInfo_edgeFaces hua hwb).mp h1').2
      · have h2' := hc.2
        simp only [hdist, ↓reduceIte, hf, decide_eq_true_eq] at h2'
        exact ((mem_planarLocalAncInfo_edgeFaces hua hwb).mp h2').2
  · rintro ⟨_, _, _, hnodup, hrad, hchord, _⟩
    refine ⟨⟨⟨⟨hslot_check, hnodup⟩, ?_⟩, ?_⟩,
      fun k hk ↦ by simpa only [Bool.and_eq_true] using hcand_check k hk⟩
    · intro k hk
      have hm := π.len_bounds
      cases h1 : leafAncIdx π J k <;> cases h2 : leafAncIdx π J ((k + 1) % π.len) <;> simp only
      rename_i i j
      have hx : Q₀.slot[k]?.join = some (ancV i) := by rw [hQ₀_slot k hk, h1]; rfl
      have hy : Q₀.slot[(k + 1) % π.len]?.join = some (ancV j) := by
        rw [hQ₀_slot ((k + 1) % π.len) (Nat.mod_lt _ (by omega)), h2]; rfl
      exact (planarLocalAncInfo_adjRad ancV i j).mpr (hrad k hk _ _ hx hy)
    · intro a ha b hb
      have hm := π.len_bounds
      cases h1 : leafAncIdx π J a <;> cases h2 : leafAncIdx π J b <;> simp only
      rename_i ia ib
      by_cases hg : infoV.adjG ia ib = true
      · simp only [hg, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        obtain ⟨u, w, hu, hw, hadj⟩ := (planarLocalAncInfo_adjG ancV ia ib).mp hg
        have hxa : Q₀.slot[a]?.join = some (.inl u) := by rw [hQ₀_slot a ha, h1]; simp [hu]
        have hxb : Q₀.slot[b]?.join = some (.inl w) := by rw [hQ₀_slot b hb, h2]; simp [hw]
        obtain ⟨hdist, hfac1, hfac2⟩ := hchord a b ha hb u w hxa hxb hadj
        refine ⟨⟨hdist, ?_⟩, ?_⟩
        · split_ifs with hab
          · cases hf : Q₀.slot[(a + 1) % π.len]?.join with
            | none => rfl
            | some x =>
              cases x with
              | inl z => exact (radialGraph_adj_inl_inl M u z (hrad a ha _ _ hxa hf)).elim
              | inr f =>
                exact decide_eq_true ((mem_planarLocalAncInfo_edgeFaces hu hw).mpr
                  ⟨hadj, hfac1 f hab hf⟩)
          · rfl
        · split_ifs with hba
          · cases hf : Q₀.slot[(b + 1) % π.len]?.join with
            | none => rfl
            | some x =>
              cases x with
              | inl z => exact (radialGraph_adj_inl_inl M w z (hrad b hb _ _ hxb hf)).elim
              | inr f =>
                exact decide_eq_true ((mem_planarLocalAncInfo_edgeFaces hu hw).mpr
                  ⟨hadj, hfac2 f hba hf⟩)
          · rfl
      · simp [hg]

private lemma isLeafBadCycle_iff (h3 : G.IsVertexConnected 3) {M : PlanarMap G}
    [DecidableEq (V ⊕ Face M)] {t : ℕ}
    {ancV : Fin (t + 1) → V ⊕ Face M} (hinj : Function.Injective ancV)
    {idxs : List (Fin (t + 1))} :
    let infoV := planarLocalAncInfo M ancV
    isLeafBadCycle infoV idxs = true ↔
      let C := idxs.map ancV
      6 ≤ C.length ∧ C.length ≤ 10 ∧ IsGChordlessCycle M C ∧ ¬ IsGFacialCycle M C := by
  intro infoV
  dsimp only
  let C := idxs.map ancV
  have hClen : C.length = idxs.length := List.length_map _
  constructor
  · intro h
    simp only [isLeafBadCycle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range] at h
    obtain ⟨⟨⟨⟨⟨h6, h10, hev⟩, hnodup⟩, hrad⟩, hchord⟩, hnf⟩ := h
    have hC_nodup : C.Nodup := hnodup.map hinj
    have hC_cyc : IsSimpleCycleList (radialGraph M) C := by
      rw [isSimpleCycleList_iff]
      refine ⟨by omega, hC_nodup, fun i hi ↦ ?_⟩
      have hr := hrad i (by omega)
      rw [List.getElem?_eq_getElem (by omega),
        List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))] at hr
      simpa [C, hClen] using (planarLocalAncInfo_adjRad ancV _ _).mp hr
    have hC_chord : IsGChordlessCycle M C := by
      rw [isGChordlessCycle_iff]
      refine ⟨hC_cyc, fun u w hu hw hadj ↦ ?_⟩
      obtain ⟨a, ha, hCa⟩ := List.getElem_of_mem (mem_radialVerts.mp hu)
      obtain ⟨b, hb, hCb⟩ := List.getElem_of_mem (mem_radialVerts.mp hw)
      have hc := hchord a (by omega) b (by omega)
      rw [List.getElem?_eq_getElem (by omega), List.getElem?_eq_getElem (by omega)] at hc
      have hua : ancV (idxs[a]'(by omega)) = .inl u := by simpa [C] using hCa
      have hwb : ancV (idxs[b]'(by omega)) = .inl w := by simpa [C] using hCb
      have hadjG : infoV.adjG (idxs[a]'(by omega)) (idxs[b]'(by omega)) = true :=
        (planarLocalAncInfo_adjG ancV _ _).mpr ⟨u, w, hua, hwb, hadj⟩
      simp only [hadjG, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq] at hc
      rw [isCycleFacialEdge_iff]
      rcases hc.1.1 with hdist | hdist
      · have hst := (isSimpleCycleList_iff.mp hC_cyc).2.2 a ha
        cases hf : C[(a + 1) % C.length]'(Nat.mod_lt _ (by omega)) with
        | inl z => exact (radialGraph_adj_inl_inl M u z (by rwa [hCa, hf] at hst)).elim
        | inr f =>
          have h1 := hc.1.2
          have hmod_lt : (a + 1) % idxs.length < idxs.length := Nat.mod_lt _ (by omega)
          simp only [hdist, ↓reduceIte, List.getElem?_eq_getElem hmod_lt,
            decide_eq_true_eq, infoV, planarLocalAncInfo_anc] at h1
          have hfa : ancV (idxs[(a + 1) % idxs.length]'hmod_lt) = .inr f := by
            simpa [C, hClen] using hf
          rw [hfa] at h1
          exact ⟨a, ha, f, ((mem_planarLocalAncInfo_edgeFaces hua hwb).mp h1).2,
            Or.inl ⟨hCa, hf, by simpa [hClen, hdist] using hCb⟩⟩
      · have hst := (isSimpleCycleList_iff.mp hC_cyc).2.2 b hb
        cases hf : C[(b + 1) % C.length]'(Nat.mod_lt _ (by omega)) with
        | inl z => exact (radialGraph_adj_inl_inl M w z (by rwa [hCb, hf] at hst)).elim
        | inr f =>
          have h2 := hc.2
          have hmod_lt : (b + 1) % idxs.length < idxs.length := Nat.mod_lt _ (by omega)
          simp only [hdist, ↓reduceIte, List.getElem?_eq_getElem hmod_lt,
            decide_eq_true_eq, infoV, planarLocalAncInfo_anc] at h2
          have hfa : ancV (idxs[(b + 1) % idxs.length]'hmod_lt) = .inr f := by
            simpa [C, hClen] using hf
          rw [hfa] at h2
          exact ⟨b, hb, f, ((mem_planarLocalAncInfo_edgeFaces hua hwb).mp h2).2,
            Or.inr ⟨hCb, hf, by simpa [hClen, hdist] using hCa⟩⟩
    have hC_nf : ¬ IsGFacialCycle M C := by
      rw [isGFacialCycle_iff_exists_mem_stepCand h3 M hC_cyc]
      rintro ⟨g, hg⟩
      cases hc : leafBadCands infoV idxs with
      | nil => rw [hc] at hnf; simp at hnf
      | cons S₀ rest =>
        rw [hc] at hnf; dsimp only at hnf
        rw [Bool.not_eq_true', Bool.eq_false_iff] at hnf
        simp only [ne_eq, List.any_eq_true, List.all_eq_true, decide_eq_true_eq, not_exists,
          not_and] at hnf
        have hall_g : ∀ S ∈ S₀ :: rest, (.inr g : V ⊕ Face M) ∈ S := by
          intro S hS
          rw [← hc, leafBadCands, List.mem_filterMap] at hS
          obtain ⟨k, hk, hfk⟩ := hS
          rw [List.mem_range] at hk
          rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)),
            List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))] at hfk
          dsimp only at hfk
          split_ifs at hfk with hcond
          have hSeq := Option.some.inj hfk; subst hSeq
          simp only [infoV, planarLocalAncInfo_anc, planarLocalAncInfo_isVert] at hcond
          cases hu : ancV (idxs[k]'hk) with
          | inr _ => simp [hu] at hcond
          | inl u =>
            cases hf : ancV (idxs[(k + 1) % idxs.length]'(Nat.mod_lt _ (by omega))) with
            | inl _ => simp [hu, hf] at hcond
            | inr f =>
              cases hw : ancV (idxs[(k + 2) % idxs.length]'(Nat.mod_lt _ (by omega))) with
              | inr _ => simp [hu, hf, hw] at hcond
              | inl w =>
                rw [planarLocalAncInfo_anc, hf]
                exact (mem_planarLocalAncInfo_stepCand hu hw).mpr
                  (hg k (by omega) u w f (by simpa [C] using hu)
                    (by simpa [C, hClen] using hf) (by simpa [C, hClen] using hw))
        exact hnf (.inr g) (hall_g S₀ List.mem_cons_self) fun S hS ↦
          hall_g S (List.mem_cons_of_mem _ hS)
    exact ⟨by dsimp only [C] at hClen; omega, by dsimp only [C] at hClen; omega, hC_chord, hC_nf⟩
  · rintro ⟨h6, h10, hC_chord, hC_nf⟩
    have hClen' : (idxs.map ancV).length = idxs.length := by simp
    have hC_cyc := (isGChordlessCycle_iff.mp hC_chord).1
    have hC_even := hC_cyc.even_length_radial.1
    have hnodup : idxs.Nodup := List.Nodup.of_map ancV (isSimpleCycleList_iff.mp hC_cyc).2.1
    simp only [isLeafBadCycle, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.mem_range]
    refine ⟨⟨⟨⟨⟨by omega, by omega, by rw [← hClen']; exact Nat.even_iff.mp hC_even⟩, hnodup⟩,
      fun k hk ↦ ?_⟩, fun a ha b hb ↦ ?_⟩, ?_⟩
    · rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))]
      have hst := (isSimpleCycleList_iff.mp hC_cyc).2.2 k (by omega)
      exact (planarLocalAncInfo_adjRad ancV _ _).mpr (by simpa [C, hClen] using hst)
    · rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
      by_cases hg : infoV.adjG (idxs[a]'ha) (idxs[b]'hb) = true
      · simp only [hg, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
        obtain ⟨u, w, hu, hw, hadj⟩ := (planarLocalAncInfo_adjG ancV _ _).mp hg
        have hCa : C[a]'(by omega) = .inl u := by simpa [C] using hu
        have hCb : C[b]'(by omega) = .inl w := by simpa [C] using hw
        have hfac := (isGChordlessCycle_iff.mp hC_chord).2 u w
          (mem_radialVerts.mpr (hCa ▸ List.getElem_mem _))
          (mem_radialVerts.mpr (hCb ▸ List.getElem_mem _)) hadj
        obtain ⟨i, hi, f, hincf, hcases⟩ :=
          (isCycleFacialEdge_iff (M := M) (C := C) (u := u) (w := w)).mp hfac
        have hCnodup := (isSimpleCycleList_iff.mp hC_cyc).2.1
        rcases hcases with ⟨hCi, hCi1, hCi2⟩ | ⟨hCi, hCi1, hCi2⟩
        · have hia : i = a := (List.Nodup.getElem_inj_iff hCnodup).mp (hCi.trans hCa.symm)
          have hi2b : (i + 2) % C.length = b :=
            (List.Nodup.getElem_inj_iff hCnodup).mp (hCi2.trans hCb.symm)
          subst i
          have hdist : (a + 2) % idxs.length = b := by simpa [hClen] using hi2b
          refine ⟨⟨Or.inl hdist, ?_⟩, ?_⟩
          · rw [ite_eq_left hdist, List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))]
            dsimp only
            have hfa : ancV (idxs[(a + 1) % idxs.length]'(Nat.mod_lt _ (by omega))) = .inr f :=
              by simpa [C, hClen] using hCi1
            rw [planarLocalAncInfo_anc, hfa]
            exact decide_eq_true ((mem_planarLocalAncInfo_edgeFaces hu hw).mpr ⟨hadj, hincf⟩)
          · split_ifs with hba
            · exfalso
              have hm6 : 6 ≤ idxs.length := by omega
              rcases lt_or_ge (a + 2) idxs.length with ha2 | ha2 <;>
                rcases lt_or_ge (b + 2) idxs.length with hb2 | hb2
              · rw [Nat.mod_eq_of_lt ha2] at hdist; rw [Nat.mod_eq_of_lt hb2] at hba; omega
              · rw [Nat.mod_eq_of_lt ha2] at hdist
                rw [Nat.mod_eq_sub_mod hb2, Nat.mod_eq_of_lt (by omega)] at hba; omega
              · rw [Nat.mod_eq_sub_mod ha2, Nat.mod_eq_of_lt (by omega)] at hdist
                rw [Nat.mod_eq_of_lt hb2] at hba; omega
              · rw [Nat.mod_eq_sub_mod ha2, Nat.mod_eq_of_lt (by omega)] at hdist
                rw [Nat.mod_eq_sub_mod hb2, Nat.mod_eq_of_lt (by omega)] at hba; omega
            · rfl
        · have hib : i = b := (List.Nodup.getElem_inj_iff hCnodup).mp (hCi.trans hCb.symm)
          have hi2a : (i + 2) % C.length = a :=
            (List.Nodup.getElem_inj_iff hCnodup).mp (hCi2.trans hCa.symm)
          subst i
          have hdist : (b + 2) % idxs.length = a := by simpa [hClen] using hi2a
          refine ⟨⟨Or.inr hdist, ?_⟩, ?_⟩
          · split_ifs with hab
            · exfalso
              have hm6 : 6 ≤ idxs.length := by omega
              rcases lt_or_ge (a + 2) idxs.length with ha2 | ha2 <;>
                rcases lt_or_ge (b + 2) idxs.length with hb2 | hb2
              · rw [Nat.mod_eq_of_lt ha2] at hab; rw [Nat.mod_eq_of_lt hb2] at hdist; omega
              · rw [Nat.mod_eq_of_lt ha2] at hab
                rw [Nat.mod_eq_sub_mod hb2, Nat.mod_eq_of_lt (by omega)] at hdist; omega
              · rw [Nat.mod_eq_sub_mod ha2, Nat.mod_eq_of_lt (by omega)] at hab
                rw [Nat.mod_eq_of_lt hb2] at hdist; omega
              · rw [Nat.mod_eq_sub_mod ha2, Nat.mod_eq_of_lt (by omega)] at hab
                rw [Nat.mod_eq_sub_mod hb2, Nat.mod_eq_of_lt (by omega)] at hdist; omega
            · rfl
          · rw [ite_eq_left hdist, List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))]
            dsimp only
            have hfa : ancV (idxs[(b + 1) % idxs.length]'(Nat.mod_lt _ (by omega))) = .inr f :=
              by simpa [C, hClen] using hCi1
            rw [planarLocalAncInfo_anc, hfa]
            exact decide_eq_true ((mem_planarLocalAncInfo_edgeFaces hu hw).mpr
              ⟨hadj, hincf⟩)
      · simp [hg]
    · have hno_g : ¬ ∃ g : Face M, ∀ (i : ℕ) (hi : i < C.length) (u w : V) (f : Face M),
          C[i]'hi = .inl u →
          C[(i + 1) % C.length]'(Nat.mod_lt _ (by omega)) = .inr f →
          C[(i + 2) % C.length]'(Nat.mod_lt _ (by omega)) = .inl w →
          g ∈ StepCand M u f w := fun h ↦
        hC_nf ((isGFacialCycle_iff_exists_mem_stepCand h3 M hC_cyc).mpr h)
      have hcands_ne : leafBadCands infoV idxs ≠ [] := by
        have hst0 := (isSimpleCycleList_iff.mp hC_cyc).2.2 0 (by omega)
        have hex : ∃ k : ℕ, ∃ hk : k < idxs.length, ∃ u : V, C[k]'(by omega) = .inl u := by
          cases h0 : C[0]'(by omega) with
          | inl u => exact ⟨0, by omega, u, h0⟩
          | inr f =>
            cases h1 : C[1]'(by omega) with
            | inl u => exact ⟨1, by omega, u, h1⟩
            | inr f' =>
              have hmod : (0 + 1) % C.length = 1 := Nat.mod_eq_of_lt (by omega)
              have h1' : C[(0 + 1) % C.length]'(Nat.mod_lt _ (by omega)) = .inr f' := by
                simpa [hmod] using h1
              rw [h0, h1'] at hst0
              exact (radialGraph_adj_inr_inr M f f' hst0).elim
        obtain ⟨k, hk, u, hCk⟩ := hex
        have hst1 := (isSimpleCycleList_iff.mp hC_cyc).2.2 k (by omega)
        have hst2 := (isSimpleCycleList_iff.mp hC_cyc).2.2 ((k + 1) % C.length)
          (Nat.mod_lt _ (by omega))
        have hmod2 : ((k + 1) % C.length + 1) % C.length = (k + 2) % C.length := by
          rw [Nat.add_mod _ 1, Nat.mod_mod, ← Nat.add_mod]
        cases hf : C[(k + 1) % C.length]'(Nat.mod_lt _ (by omega)) with
        | inl z => exact (radialGraph_adj_inl_inl M u z (by rwa [hCk, hf] at hst1)).elim
        | inr f =>
          cases hw : C[(k + 2) % C.length]'(Nat.mod_lt _ (by omega)) with
          | inr f' =>
            have hw' : C[((k + 1) % C.length + 1) % C.length]'(Nat.mod_lt _ (by omega)) =
                .inr f' := by simpa [hmod2] using hw
            rw [hf, hw'] at hst2
            exact (radialGraph_adj_inr_inr M f f' hst2).elim
          | inl w =>
            intro hnil
            have hmem : infoV.stepCand (idxs[k]'hk)
                (idxs[(k + 2) % idxs.length]'(Nat.mod_lt _ (by omega))) (.inr f) ∈
                leafBadCands infoV idxs := by
              rw [leafBadCands, List.mem_filterMap]
              refine ⟨k, List.mem_range.mpr hk, ?_⟩
              rw [List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)),
                List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))]
              have hu' : ancV (idxs[k]'hk) = .inl u := by simpa [C] using hCk
              have hf' : ancV (idxs[(k + 1) % idxs.length]'(Nat.mod_lt _ (by omega))) = .inr f :=
                by simpa [C, hClen] using hf
              have hw' : ancV (idxs[(k + 2) % idxs.length]'(Nat.mod_lt _ (by omega))) = .inl w :=
                by simpa [C, hClen] using hw
              simp [infoV, planarLocalAncInfo_anc, planarLocalAncInfo_isVert, hu', hf', hw']
            rw [hnil] at hmem; simp at hmem
      cases hc : leafBadCands infoV idxs with
      | nil => exact (hcands_ne hc).elim
      | cons S₀ rest =>
        dsimp only
        rw [Bool.not_eq_true', Bool.eq_false_iff]
        simp only [ne_eq, List.any_eq_true, List.all_eq_true, decide_eq_true_eq, not_exists,
          not_and]
        intro x hxS₀ hrest
        have hS₀_mem : S₀ ∈ leafBadCands infoV idxs := by rw [hc]; exact List.mem_cons_self
        obtain ⟨k₀, hk₀, hfk₀⟩ := List.mem_filterMap.mp hS₀_mem
        rw [List.mem_range] at hk₀
        rw [List.getElem?_eq_getElem hk₀, List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)),
          List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))] at hfk₀
        dsimp only at hfk₀
        split_ifs at hfk₀ with hcond
        · have hSeq := Option.some.inj hfk₀; subst hSeq
          simp only [infoV, planarLocalAncInfo_anc, planarLocalAncInfo_isVert] at hcond
          have hx_inr : ∃ g : Face M, x = .inr g := by
            cases hf : ancV (idxs[(k₀ + 1) % idxs.length]'(Nat.mod_lt _ (by omega))) with
            | inl _ => simp [hf] at hcond
            | inr f =>
              rw [planarLocalAncInfo_anc, hf] at hxS₀
              exact planarLocalAncInfo_stepCand_inr ancV _ _ f hxS₀
          obtain ⟨g, rfl⟩ := hx_inr
          apply hno_g ⟨g, fun i hi u w f h0 h1 h2 ↦ ?_⟩
          have hu' : ancV (idxs[i]'(by omega)) = .inl u := by simpa [C] using h0
          have hf' : ancV (idxs[(i + 1) % idxs.length]'(Nat.mod_lt _ (by omega))) = .inr f := by
            simpa [C, hClen] using h1
          have hw' : ancV (idxs[(i + 2) % idxs.length]'(Nat.mod_lt _ (by omega))) = .inl w := by
            simpa [C, hClen] using h2
          have hmem : infoV.stepCand (idxs[i]'(by omega))
              (idxs[(i + 2) % idxs.length]'(Nat.mod_lt _ (by omega))) (.inr f) ∈
              leafBadCands infoV idxs := by
            rw [leafBadCands, List.mem_filterMap]
            refine ⟨i, List.mem_range.mpr (by omega), ?_⟩
            rw [List.getElem?_eq_getElem (by omega),
              List.getElem?_eq_getElem (Nat.mod_lt _ (by omega)),
              List.getElem?_eq_getElem (Nat.mod_lt _ (by omega))]
            simp [infoV, planarLocalAncInfo_anc, planarLocalAncInfo_isVert, hu', hf', hw']
          rw [hc] at hmem
          have hg_in : (.inr g : V ⊕ Face M) ∈ infoV.stepCand (idxs[i]'(by omega))
              (idxs[(i + 2) % idxs.length]'(Nat.mod_lt _ (by omega))) (.inr f) := by
            rcases List.mem_cons.mp hmem with heq | hr
            · rw [heq]; exact hxS₀
            · exact hrest _ hr
          exact (mem_planarLocalAncInfo_stepCand hu' hw').mp hg_in

/-- **Lemma (`lem-dp-base`, `main.tex:1074-1099`)**:
at any leaf `v` of `S` (so `D(v) = {v}`), there exists a DP table `T` satisfying `CheckLeafDP`,
and every DP table `T` satisfying `CheckLeafDP` satisfies `IsValidDPTable M (S.ancAt v) {v} T`. -/
theorem lem_dp_base (h3 : G.IsVertexConnected 3) {M : PlanarMap G} [DecidableEq (V ⊕ Face M)]
    {H_verts : Set (V ⊕ Face M)}
    {h : ℕ} (S : SpanningTD ((augRadialGraph M).induce H_verts) h) (v : H_verts) :
    let anc : Fin (S.td.level v) → V ⊕ Face M := fun i ↦ (S.ancAt v i).1
    let ancV : Fin ((S.td.level v : ℕ) + 1) → V ⊕ Face M := fun i ↦ (S.ancAtChild v i).1
    let infoV := planarLocalAncInfo M ancV
    (∃ T : DPTable (V ⊕ Face M) (S.td.level v), CheckLeafDP infoV v.1 T) ∧
    (∀ T : DPTable (V ⊕ Face M) (S.td.level v),
      CheckLeafDP infoV v.1 T → IsValidDPTable M anc {v.1} T) := by
  intro anc ancV infoV
  have hancV_inj : Function.Injective ancV := fun i j h ↦ S.ancAtChild_injective v (Subtype.ext h)
  have hancV_eq : ancV = fun i ↦
      if hi : i.1 < (S.td.level v : ℕ) then anc ⟨i.1, hi⟩ else v.1 := by
    funext i
    dsimp only [ancV, anc]
    rw [SpanningTD.ancAtChild_eq]
    split_ifs <;> rfl
  have hrange_eq : Set.range ancV = Set.range anc ∪ {v.1} := by
    ext x; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩
      rw [hancV_eq]; dsimp only; split_ifs with hi
      · exact Or.inl ⟨⟨i.1, hi⟩, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨i, rfl⟩ | rfl)
      · exact ⟨⟨i.1, Nat.lt_succ_of_lt i.2⟩, by rw [hancV_eq]; simp [i.2]⟩
      · exact ⟨⟨S.td.level v, Nat.lt_succ_self _⟩, by rw [hancV_eq]; simp⟩
  constructor
  · classical
    let badLens : Set ℕ :=
      {m : ℕ | ∃ idxs : List (Fin ((S.td.level v : ℕ) + 1)),
        isLeafBadCycle infoV idxs = true ∧ idxs.length = m}
    let ell : ℕ := if hne : badLens.Nonempty then min 10 (sInf badLens) else 10
    let entries : StateDesc (S.td.level v) → List (PartialSol (V ⊕ Face M)) := fun sd ↦
      if sd.2.Sublist (patternIntervals sd.1) then
        let Q₀ := mkLeafPartialSol infoV sd.1 sd.2
        if isLeafPartialSol infoV v.1 sd.1 sd.2 Q₀ then [Q₀] else []
      else []
    refine ⟨⟨entries, ell⟩, ⟨fun sd hsub ↦ ?_, fun sd hnot ↦ ?_, ?_, ?_, ?_⟩⟩
    · simp [entries, hsub]
    · simp [entries, hnot]
    · dsimp only [ell]; split_ifs <;> simp
    · intro hlt
      dsimp only [ell] at hlt ⊢
      split_ifs at hlt ⊢ with hne
      · have hmin_lt : sInf badLens < 10 := by omega
        have heq : min 10 (sInf badLens) = sInf badLens := min_eq_right (le_of_lt hmin_lt)
        rw [heq]
        exact Nat.sInf_mem hne
      · omega
    · intro idxs hbad
      have hmem : idxs.length ∈ badLens := ⟨idxs, hbad, rfl⟩
      have hne : badLens.Nonempty := ⟨idxs.length, hmem⟩
      dsimp only [ell]; rw [dite_eq_left_of_eq_true (eq_true hne)]
      exact le_trans (min_le_right _ _) (Nat.sInf_le hmem)
  · rintro T ⟨hgood, hbad, hell10, hell_wit, hell_min⟩
    refine ⟨fun sd ↦ ?_, fun π J hsub ↦ ?_, hell10, ?_, ?_⟩
    · by_cases hok : sd.2.Sublist (patternIntervals sd.1)
      · rw [hgood sd hok]
        split_ifs with hv_ok
        · refine ⟨by rw [dpTau_eq]; simp, by simp, fun Q hQ ↦ ⟨hok, ?_⟩⟩
          rw [List.mem_singleton.mp hQ]
          have hiff := (isLeafPartialSol_iff_valid (M := M) (anc := anc) (v := v.1)
            (π := sd.1) (J := sd.2)).1
          rw [← hancV_eq] at hiff
          exact hiff.mp hv_ok
        · exact ⟨by simp, by simp, fun _ h ↦ by simp at h⟩
      · rw [hbad sd hok]; exact ⟨by simp, by simp, fun _ h ↦ by simp at h⟩
    · right
      intro Q hQ
      have hspec := isLeafPartialSol_iff_valid (M := M) (anc := anc) (v := v.1) (π := π) (J := J)
      rw [← hancV_eq] at hspec
      have hslot := hspec.2 Q hQ
      have hQ₀_valid : IsValidPartialSol M anc {v.1} π J (mkLeafPartialSol infoV π J) := by
        obtain ⟨hslen, _, hplace, hnodup, hrad, hchord, _⟩ := hQ
        have hclen : (mkLeafPartialSol infoV π J).tripleCands.length = π.len := by
          simp [mkLeafPartialSol]
        refine ⟨by simp [mkLeafPartialSol], hclen, fun k hk ↦ by simpa [hslot] using hplace k hk,
          hslot ▸ hnodup,
          fun k hk x y hx hy ↦ hrad k hk x y (hslot.symm ▸ hx) (hslot.symm ▸ hy),
          fun a b ha hb u w hua hwb hadj ↦ by
            simpa [hslot] using hchord a b ha hb u w (hslot.symm ▸ hua) (hslot.symm ▸ hwb) hadj,
          fun k hk ↦ ?_⟩
        have hm := π.len_bounds
        let Q₀ := mkLeafPartialSol infoV π J
        have hget : ∀ j (hj : j < π.len), Q₀.slot[j]?.join = (leafAncIdx π J j).map ancV :=
          fun j hj ↦ by
            simp only [Q₀, mkLeafPartialSol, List.getElem?_map, List.getElem?_range hj,
              Option.map_some, Option.join_some, infoV, planarLocalAncInfo_anc]
        have hcget : Q₀.tripleCands[k]?.join =
            match leafAncIdx π J k, leafAncIdx π J ((k + 1) % π.len),
                leafAncIdx π J ((k + 2) % π.len) with
            | some iu, some ifa, some iw =>
              if (ancV iu).isLeft && !(ancV ifa).isLeft && (ancV iw).isLeft then
                some (infoV.stepCand iu iw (ancV ifa))
              else none
            | _, _, _ => none := by
          simp only [Q₀, mkLeafPartialSol, List.getElem?_map, List.getElem?_range hk,
            Option.map_some, Option.join_some, infoV, planarLocalAncInfo_anc,
            planarLocalAncInfo_isVert]
          cases leafAncIdx π J k <;> try rfl
          cases leafAncIdx π J ((k + 1) % π.len) <;> try rfl
          cases leafAncIdx π J ((k + 2) % π.len) <;> rfl
        change match Q₀.slot[k]?.join, Q₀.slot[(k + 1) % π.len]?.join,
            Q₀.slot[(k + 2) % π.len]?.join with
          | some (.inl u), some (.inr f), some (.inl w) =>
            ∃ S, Q₀.tripleCands[k]?.join = some S ∧ (∀ x ∈ S, ∃ g, x = .inr g) ∧
              ∀ g, .inr g ∈ S ↔ g ∈ StepCand M u f w
          | _, _, _ => Q₀.tripleCands[k]?.join = none
        rw [hget k hk, hget ((k + 1) % π.len) (Nat.mod_lt _ (by omega)),
          hget ((k + 2) % π.len) (Nat.mod_lt _ (by omega)), hcget]
        cases leafAncIdx π J k with
        | none => rfl
        | some iu =>
          cases leafAncIdx π J ((k + 1) % π.len) with
          | none => simp
          | some ifa =>
            cases leafAncIdx π J ((k + 2) % π.len) with
            | none => simp
            | some iw =>
              simp only [Option.map_some]
              cases hu : ancV iu <;> cases hf : ancV ifa <;> cases hw : ancV iw <;> try (simp; done)
              rename_i u f w
              exact ⟨infoV.stepCand iu iw (.inr f), rfl,
                fun _ hx ↦ planarLocalAncInfo_stepCand_inr ancV iu iw f hx,
                fun g ↦ mem_planarLocalAncInfo_stepCand hu hw⟩
      have hbool : isLeafPartialSol infoV v.1 π J (mkLeafPartialSol infoV π J) = true :=
        hspec.1.mpr hQ₀_valid
      refine ⟨mkLeafPartialSol infoV π J, ?_, hslot.symm⟩
      rw [hgood (π, J) hsub, ite_eq_left hbool]
      exact List.mem_singleton_self _
    · intro hlt
      obtain ⟨idxs, hbad_c, hlen⟩ := hell_wit hlt
      obtain ⟨_, _, hch, hnf⟩ := (isLeafBadCycle_iff h3 hancV_inj).mp hbad_c
      refine ⟨idxs.map ancV, fun x hx ↦ ?_, hch, hnf, by simp [hlen]⟩
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
      rw [← hrange_eq]; exact ⟨i, rfl⟩
    · intro C hCsub hCch hCnf
      by_cases h10 : 10 ≤ C.length
      · rw [min_eq_left h10]; exact hell10
      · have h6 := six_le_length_of_isGChordlessCycle_not_isGFacialCycle hCch hCnf
        have hex_idx : ∀ x ∈ C, ∃ i : Fin ((S.td.level v : ℕ) + 1), ancV i = x := fun x hx ↦ by
          have hmem := hCsub x hx
          rw [← hrange_eq] at hmem
          exact hmem
        let idxs : List (Fin ((S.td.level v : ℕ) + 1)) :=
          C.attach.map fun x ↦ (hex_idx x.1 x.2).choose
        have hmap : idxs.map ancV = C := by
          refine List.ext_getElem (by simp [idxs]) fun k hk₁ hk₂ ↦ ?_
          simp only [idxs, List.getElem_map, List.getElem_attach]
          exact (hex_idx (C[k]'hk₂) (List.getElem_mem hk₂)).choose_spec
        have hbad_c : isLeafBadCycle infoV idxs = true :=
          (isLeafBadCycle_iff h3 hancV_inj).mpr ⟨by rw [hmap]; omega, by rw [hmap]; omega,
            hmap ▸ hCch, hmap ▸ hCnf⟩
        have hle := hell_min idxs hbad_c
        have hlen_eq : idxs.length = C.length := by
          simpa [List.length_map] using congrArg List.length hmap
        rw [min_eq_right (by omega), ← hlen_eq]
        exact hle

omit [Finite V] in
private lemma getElem?_map_option_join {α β : Type*} (f : α → β) (L : List (Option α)) (k : ℕ) :
    (L.map (Option.map f))[k]?.join = (L[k]?.join).map f := by
  rw [List.getElem?_map]
  cases L[k]? with
  | none => rfl
  | some o => cases o <;> rfl

omit [Finite V] in
private lemma filterMap_id_map_option {α β : Type*} (f : α → β) (L : List (Option α)) :
    (L.map (Option.map f)).filterMap id = (L.filterMap id).map f := by
  induction L with
  | nil => rfl
  | cons o tl ih =>
    cases o with
    | none => exact ih
    | some x => exact congrArg (f x :: ·) ih

omit [Finite V] in
private lemma stepCand_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β] {t : ℕ}
    {f : α → β} (hf : Function.Injective f)
    {info₁ : LocalAncInfo α t} {info₂ : LocalAncInfo β t}
    (hG : info₂.adjG = info₁.adjG)
    (hfaces : ∀ i j, info₂.edgeFaces i j = (info₁.edgeFaces i j).map f)
    (i j : Fin t) (x : α) :
    info₂.stepCand i j (f x) = (info₁.stepCand i j x).map f := by
  rw [LocalAncInfo.stepCand_eq, LocalAncInfo.stepCand_eq, hG, hfaces i j]
  have hmem : (f x ∈ (info₁.edgeFaces i j).map f) ↔ x ∈ info₁.edgeFaces i j :=
    List.mem_map_of_injective hf
  simp only [hmem]
  split_ifs <;> rfl

omit [Finite V] in
/-- `mkLeafPartialSol` commutes with injective relabeling of `LocalAncInfo`. -/
theorem mkLeafPartialSol_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β] {t : ℕ}
    {f : α → β} (hf : Function.Injective f)
    {info₁ : LocalAncInfo α (t + 1)} {info₂ : LocalAncInfo β (t + 1)}
    (hanc : ∀ i, info₂.anc i = f (info₁.anc i))
    (hvert : ∀ x, info₂.isVert (f x) = info₁.isVert x)
    (hG : info₂.adjG = info₁.adjG)
    (hfaces : ∀ i j, info₂.edgeFaces i j = (info₁.edgeFaces i j).map f)
    (π : CyclePattern t) (J : List (ℕ × ℕ)) :
    mkLeafPartialSol info₂ π J = (mkLeafPartialSol info₁ π J).map f := by
  apply PartialSol.ext
  · simp only [mkLeafPartialSol, PartialSol.map_slot, List.map_map]
    refine List.map_congr_left fun k _ ↦ ?_
    dsimp only [Function.comp_def]
    cases leafAncIdx π J k <;> simp [hanc]
  · simp only [mkLeafPartialSol, PartialSol.map_tripleCands, List.map_map]
    refine List.map_congr_left fun k _ ↦ ?_
    dsimp only [Function.comp_def]
    cases leafAncIdx π J k with
    | none => rfl
    | some iu =>
      cases leafAncIdx π J ((k + 1) % π.len) with
      | none => rfl
      | some ifa =>
        cases leafAncIdx π J ((k + 2) % π.len) with
        | none => rfl
        | some iw =>
          simp only [hanc, hvert, stepCand_of_injective hf hG hfaces]
          split_ifs <;> rfl

omit [Finite V] in
/-- `isLeafPartialSol` is invariant under injective relabeling of `LocalAncInfo` and
`PartialSol`. -/
theorem isLeafPartialSol_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β] {t : ℕ}
    {f : α → β} (hf : Function.Injective f)
    {info₁ : LocalAncInfo α (t + 1)} {info₂ : LocalAncInfo β (t + 1)}
    (hanc : ∀ i, info₂.anc i = f (info₁.anc i))
    (hvert : ∀ x, info₂.isVert (f x) = info₁.isVert x)
    (hrad : info₂.adjRad = info₁.adjRad)
    (hG : info₂.adjG = info₁.adjG)
    (hfaces : ∀ i j, info₂.edgeFaces i j = (info₁.edgeFaces i j).map f)
    (v : α) (π : CyclePattern t) (J : List (ℕ × ℕ)) (Q : PartialSol α) :
    isLeafPartialSol info₂ (f v) π J (Q.map f) = isLeafPartialSol info₁ v π J Q := by
  have hbeq_opt : ∀ (o : Option α) (x : α),
      (o.map f == some (f x)) = (o == some x) := fun o x ↦ by
    cases o with
    | none => rfl
    | some y => simp [hf.eq_iff]
  have hbeq_list : ∀ (o : Option (List α)) (L : List α),
      (o.map (List.map f) == some (L.map f)) = (o == some L) := fun o L ↦ by
    cases o with
    | none => rfl
    | some S => simp [(List.map_injective_iff.mpr hf).eq_iff]
  have hbeq_none1 : ∀ (o : Option α), (o.map f == none) = (o == none) := fun o ↦ by
    cases o <;> rfl
  have hbeq_none2 : ∀ (o : Option (List α)), (o.map (List.map f) == none) = (o == none) :=
    fun o ↦ by cases o <;> rfl
  unfold isLeafPartialSol
  simp only [PartialSol.map_slot, PartialSol.map_tripleCands, List.length_map,
    filterMap_id_map_option, List.nodup_map_iff hf, getElem?_map_option_join, hrad, hG]
  congr 1
  · congr 1
    · congr 1
      · congr 1
        · congr 1
          · congr 1; funext k
            cases leafAncIdx π J k with
            | none => exact hbeq_none1 _
            | some idx =>
              dsimp only
              have hite : (if idx.1 < t then info₂.anc idx else f v) =
                  f (if idx.1 < t then info₁.anc idx else v) := by split_ifs <;> simp [hanc]
              rw [hite, hbeq_opt]
    · congr 1; funext a; congr 1; funext b
      cases leafAncIdx π J a with
      | none => rfl
      | some ia =>
        cases leafAncIdx π J b with
        | none => rfl
        | some ib =>
          simp only [hfaces]
          split_ifs <;>
            (cases Q.slot[(a + 1) % π.len]?.join <;> cases Q.slot[(b + 1) % π.len]?.join <;>
              simp [List.mem_map_of_injective hf])
  · congr 1; funext k
    cases leafAncIdx π J k with
    | none => exact hbeq_none2 _
    | some iu =>
      cases leafAncIdx π J ((k + 1) % π.len) with
      | none => exact hbeq_none2 _
      | some ifa =>
        cases leafAncIdx π J ((k + 2) % π.len) with
        | none => exact hbeq_none2 _
        | some iw =>
          simp only [hanc, hvert, stepCand_of_injective hf hG hfaces]
          split_ifs
          · exact hbeq_list _ _
          · exact hbeq_none2 _

omit [Finite V] in
private lemma map_filterMap_eq {γ δ ε : Type*} (h : δ → ε) (g : γ → Option δ) (L : List γ) :
    (L.filterMap g).map h = L.filterMap (fun x ↦ (g x).map h) := by
  induction L with
  | nil => rfl
  | cons x tl ih =>
    cases hg : g x <;> simp [hg, ih]

omit [Finite V] in
/-- `isLeafBadCycle` is invariant under injective relabeling of `LocalAncInfo`. -/
theorem isLeafBadCycle_of_injective {α β : Type*} [DecidableEq α] [DecidableEq β] {t : ℕ}
    {f : α → β} (hf : Function.Injective f)
    {info₁ : LocalAncInfo α (t + 1)} {info₂ : LocalAncInfo β (t + 1)}
    (hanc : ∀ i, info₂.anc i = f (info₁.anc i))
    (hvert : ∀ x, info₂.isVert (f x) = info₁.isVert x)
    (hrad : info₂.adjRad = info₁.adjRad)
    (hG : info₂.adjG = info₁.adjG)
    (hfaces : ∀ i j, info₂.edgeFaces i j = (info₁.edgeFaces i j).map f)
    (idxs : List (Fin (t + 1))) :
    isLeafBadCycle info₂ idxs = isLeafBadCycle info₁ idxs := by
  have hcands : leafBadCands info₂ idxs = (leafBadCands info₁ idxs).map (List.map f) := by
    unfold leafBadCands
    dsimp only
    rw [map_filterMap_eq]
    congr 1; funext k
    cases idxs[k]? with
    | none => rfl
    | some iu =>
      cases idxs[(k + 1) % idxs.length]? with
      | none => rfl
      | some ifa =>
        cases idxs[(k + 2) % idxs.length]? with
        | none => rfl
        | some iw =>
          simp only [hanc, hvert, stepCand_of_injective hf hG hfaces]
          split_ifs <;> rfl
  have hmatch : ∀ L : List (List α),
      (match L.map (List.map f) with
       | [] => false
       | S₀ :: rest => !(S₀.any fun g ↦ rest.all fun S ↦ g ∈ S)) =
      (match L with
       | [] => false
       | S₀ :: rest => !(S₀.any fun g ↦ rest.all fun S ↦ g ∈ S)) := by
    intro L
    cases L with
    | nil => rfl
    | cons S₀ rest =>
      simp only [List.map_cons]
      congr 1
      rw [List.any_map]
      congr 1; funext g
      dsimp only [Function.comp_def]
      rw [List.all_map]
      congr 1; funext S
      simp [List.mem_map_of_injective hf]
  unfold isLeafBadCycle
  dsimp only
  rw [hcands, hmatch, hrad, hG]
  congr 1; congr 1
  congr 1; funext a; congr 1; funext b
  cases idxs[a]? with
  | none => rfl
  | some ia =>
    cases idxs[b]? with
    | none => rfl
    | some ib =>
      simp only [hanc, hfaces]
      split_ifs <;>
        (cases idxs[(a + 1) % idxs.length]? <;> cases idxs[(b + 1) % idxs.length]? <;>
          simp [List.mem_map_of_injective hf])

/-- Structural size and value bounds for `mkLeafPartialSol`: slot and triple-candidate lengths equal
`π.len`, every slot value lies in `Set.range infoV.anc`, and every candidate list is either
`infoV.edgeFaces iu iw` or a singleton `[infoV.anc ifa]`. -/
theorem mkLeafPartialSol_bounds {α : Type*} [DecidableEq α] {t : ℕ}
    (infoV : LocalAncInfo α (t + 1)) (π : CyclePattern t) (J : List (ℕ × ℕ)) :
    let Q := mkLeafPartialSol infoV π J
    Q.slot.length = π.len ∧
    Q.tripleCands.length = π.len ∧
    (∀ x ∈ Q.slot.filterMap id, ∃ i : Fin (t + 1), x = infoV.anc i) ∧
    (∀ S ∈ Q.tripleCands.filterMap id,
      (∃ i j : Fin (t + 1), S = infoV.edgeFaces i j) ∨ (∃ i : Fin (t + 1), S = [infoV.anc i])) := by
  refine ⟨by simp [mkLeafPartialSol], by simp [mkLeafPartialSol], fun x hx ↦ ?_, fun S hS ↦ ?_⟩
  · obtain ⟨o, ho, hoid⟩ := List.mem_filterMap.mp hx
    cases o with
    | none => simp at hoid
    | some y =>
      have hy : y = x := Option.some.inj hoid; subst hy
      simp only [mkLeafPartialSol, List.mem_map] at ho
      obtain ⟨pos, _, hpos⟩ := ho
      cases hli : leafAncIdx π J pos with
      | none => simp [hli] at hpos
      | some i =>
        simp only [hli, Option.map_some, Option.some.injEq] at hpos
        exact ⟨i, hpos.symm⟩
  · obtain ⟨o, ho, hoid⟩ := List.mem_filterMap.mp hS
    cases o with
    | none => simp at hoid
    | some S' =>
      have hSS : S' = S := Option.some.inj hoid; subst hSS
      simp only [mkLeafPartialSol, List.mem_map] at ho
      obtain ⟨pos, _, hpos⟩ := ho
      cases h1 : leafAncIdx π J pos with
      | none => simp [h1] at hpos
      | some iu =>
        cases h2 : leafAncIdx π J ((pos + 1) % π.len) with
        | none => simp [h1, h2] at hpos
        | some ifa =>
          cases h3 : leafAncIdx π J ((pos + 2) % π.len) with
          | none => simp [h1, h2, h3] at hpos
          | some iw =>
            simp only [h1, h2, h3] at hpos
            split_ifs at hpos with hvf
            have hSeq : infoV.stepCand iu iw (infoV.anc ifa) = S' := Option.some.inj hpos
            rw [← hSeq, LocalAncInfo.stepCand_eq]
            split_ifs
            · exact Or.inl ⟨iu, iw, rfl⟩
            · exact Or.inr ⟨ifa, rfl⟩

end DPLeaf

end Papers.arxiv_2607_13677
