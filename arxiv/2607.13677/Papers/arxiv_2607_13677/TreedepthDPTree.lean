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

public import Papers.arxiv_2607_13677.TreedepthDP
public import Papers.arxiv_2607_13677.TreedepthDPLeaf
public import Papers.arxiv_2607_13677.FourCycleDP

/-!
# Bottom-Up Tree Induction and ID Transport for Treedepth DP

This module connects the single-step DP transition lemmas (`lem_dp_base`, `lem_merge_children`,
`lem_merge_parent`, and the `FourCycleDP` transitions) across an entire spanning-tree treedepth
decomposition `S : SpanningTD ((augRadialGraph M).induce H_verts) h` over any injective node-ID
encoding `nodeId : V ⊕ Face M → α` (in particular, `ℕ` identifiers carried in local certificates):

1. **Injective ID transport and pullback**: `mergePartialSol_map`, `isNonFacialComplete_map`,
   `checkLeafDP_map`/`checkLeafDP_pullback`, `checkMergeChildrenDP_map`/`_pullback`, and
   `checkMergeParentDP_map`/`_pullback`.
2. **10-color `G`-chordless non-`G`-facial cycle DP forest**: `VerifiedDPForest`,
   `exists_verifiedDPForest` (completeness), and `verifiedDPForest_sound` (soundness at `S.root`).
3. **4-color bad `4`-cycle DP forest**: `VerifiedFourCycleForest`,
   `exists_verifiedFourCycleForest`, and `verifiedFourCycleForest_sound`.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

section TreeDP

/-! ### 1. Boundary-Size Casts and Injective ID Transport -/

/-- Cast a `DPTable α t₁` across a boundary-size equality `t₁ = t₂`. -/
def DPTable.cast {α : Type*} {t₁ t₂ : ℕ} (h : t₁ = t₂) (T : DPTable α t₁) : DPTable α t₂ :=
  h ▸ T

/-- Casting a `DPTable` along `rfl` is the identity. -/
@[simp] theorem DPTable.cast_rfl {α : Type*} {t : ℕ} (T : DPTable α t) :
    T.cast rfl = T := by
  rfl

/-- `DPTable.cast` preserves `ell`. -/
@[simp] theorem DPTable.cast_ell {α : Type*} {t₁ t₂ : ℕ} (h : t₁ = t₂) (T : DPTable α t₁) :
    (T.cast h).ell = T.ell := by
  cases h; rfl

/-- `DPTable.cast` commutes with `DPTable.map`. -/
theorem DPTable.cast_map {α β : Type*} {t₁ t₂ : ℕ} (h : t₁ = t₂) (f : α → β)
    (T : DPTable α t₁) : (T.map f).cast h = (T.cast h).map f := by
  cases h; rfl

/-- Cast a `FourCycleTable t₁` across a boundary-size equality `t₁ = t₂`. -/
def FourCycleTable.cast {t₁ t₂ : ℕ} (h : t₁ = t₂) (T : FourCycleTable t₁) :
    FourCycleTable t₂ :=
  h ▸ T

/-- Casting a `FourCycleTable` along `rfl` is the identity. -/
@[simp] theorem FourCycleTable.cast_rfl {t : ℕ} (T : FourCycleTable t) :
    T.cast rfl = T := by
  rfl

/-- `FourCycleTable.cast` preserves `hasBad4`. -/
@[simp] theorem FourCycleTable.cast_hasBad4 {t₁ t₂ : ℕ} (h : t₁ = t₂) (T : FourCycleTable t₁) :
    (T.cast h).hasBad4 = T.hasBad4 := by
  cases h; rfl

/-- `IsValidDPTable` transports along a boundary-size equality `t₁ = t₂` when the boundary maps
agree pointwise under `Fin.cast`. -/
theorem isValidDPTable_cast {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {t₁ t₂ : ℕ} (h : t₁ = t₂) {anc₁ : Fin t₁ → V ⊕ Face M} {anc₂ : Fin t₂ → V ⊕ Face M}
    (hanc : ∀ i : Fin t₁, anc₂ (Fin.cast h i) = anc₁ i)
    {IntSet : Set (V ⊕ Face M)} {T : DPTable (V ⊕ Face M) t₁}
    (hT : IsValidDPTable M anc₁ IntSet T) :
    IsValidDPTable M anc₂ IntSet (T.cast h) := by
  subst h
  have heq : anc₂ = anc₁ := funext fun i ↦ hanc i
  subst heq
  exact hT

/-- `IsValidFourCycleTable` transports along a boundary-size equality `t₁ = t₂` when the boundary
maps agree pointwise under `Fin.cast`. -/
theorem isValidFourCycleTable_cast {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {t₁ t₂ : ℕ} (h : t₁ = t₂) {anc₁ : Fin t₁ → V ⊕ Face M} {anc₂ : Fin t₂ → V ⊕ Face M}
    (hanc : ∀ i : Fin t₁, anc₂ (Fin.cast h i) = anc₁ i)
    {IntSet : Set (V ⊕ Face M)} {T : FourCycleTable t₁}
    (hT : IsValidFourCycleTable M anc₁ IntSet T) :
    IsValidFourCycleTable M anc₂ IntSet (T.cast h) := by
  subst h
  have heq : anc₂ = anc₁ := funext fun i ↦ hanc i
  subst heq
  exact hT

/-- Every child `c` of `v` in a `SpanningTD` has level `(S.td.level v : ℕ) + 1`. -/
theorem SpanningTD.level_child_eq {W : Type*} {H : SimpleGraph W} {h : ℕ}
    (S : SpanningTD H h) {c v : W} (hp : S.td.parent c = some v) :
    (S.td.level c : ℕ) = (S.td.level v : ℕ) + 1 := by
  have hne : c ≠ S.root := fun hr ↦ by rw [hr, S.parent_root] at hp; simp at hp
  obtain ⟨p, hp', _, hlev⟩ := S.parent_of_ne_root c hne
  have hpv : p = v := Option.some.inj (hp'.symm.trans hp)
  rw [← hpv, hlev]

private lemma getElem?_map_option_join' {α β : Type*} (f : α → β) (L : List (Option α)) (k : ℕ) :
    (L.map (Option.map f))[k]?.join = (L[k]?.join).map f := by
  rw [List.getElem?_map]
  cases L[k]? with
  | none => rfl
  | some o => cases o <;> rfl

private lemma filterMap_id_map_option' {α β : Type*} (f : α → β) (L : List (Option α)) :
    (L.map (Option.map f)).filterMap id = (L.filterMap id).map f := by
  induction L with
  | nil => rfl
  | cons o tl ih =>
    cases o with
    | none => exact ih
    | some x => exact congrArg (f x :: ·) ih

/-- `mergePartialSol` commutes with `PartialSol.map` and `LocalAncInfo.map`. -/
theorem mergePartialSol_map {α β : Type*} {t : ℕ}
    {f : α → β} {isVertβ : β → Bool} {info : LocalAncInfo α t}
    (hvert : ∀ x, isVertβ (f x) = info.isVert x) (Q₁ Q₂ : PartialSol α) :
    mergePartialSol (info.map f isVertβ) (Q₁.map f) (Q₂.map f) =
      (mergePartialSol info Q₁ Q₂).map f := by
  have hslot : (mergePartialSol (info.map f isVertβ) (Q₁.map f) (Q₂.map f)).slot =
      ((mergePartialSol info Q₁ Q₂).map f).slot := by
    simp only [mergePartialSol_slot, PartialSol.map_slot, List.length_map, List.map_map]
    refine List.map_congr_left fun k _ ↦ ?_
    dsimp only [Function.comp_def]
    rw [getElem?_map_option_join', getElem?_map_option_join']
    cases Q₁.slot[k]?.join <;> cases Q₂.slot[k]?.join <;> rfl
  apply PartialSol.ext hslot
  simp only [mergePartialSol_tripleCands, PartialSol.map_tripleCands, PartialSol.map_slot,
    List.length_map, List.map_map]
  rw [hslot]
  simp only [PartialSol.map_slot]
  refine List.map_congr_left fun k _ ↦ ?_
  dsimp only [Function.comp_def]
  rw [getElem?_map_option_join', getElem?_map_option_join',
    getElem?_map_option_join', getElem?_map_option_join', getElem?_map_option_join']
  cases Q₁.tripleCands[k]?.join with
  | some S => rfl
  | none =>
    cases Q₂.tripleCands[k]?.join with
    | some S => rfl
    | none =>
      cases (mergePartialSol info Q₁ Q₂).slot[k]?.join with
      | none => rfl
      | some u =>
        cases (mergePartialSol info Q₁ Q₂).slot[(k + 1) % Q₁.slot.length]?.join with
        | none => rfl
        | some f₀ =>
          cases (mergePartialSol info Q₁ Q₂).slot[(k + 2) % Q₁.slot.length]?.join with
          | none => rfl
          | some w =>
            simp only [Option.map_some, LocalAncInfo.map_isVert, hvert]
            split_ifs <;> rfl

/-- `isNonFacialComplete` is invariant under injective `PartialSol.map`. -/
theorem isNonFacialComplete_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {f : α → β} (hf : Function.Injective f) (Q : PartialSol α) :
    isNonFacialComplete (Q.map f) = isNonFacialComplete Q := by
  rw [isNonFacialComplete_eq, isNonFacialComplete_eq, PartialSol.map_tripleCands,
    filterMap_id_map_option']
  cases Q.tripleCands.filterMap id with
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

private lemma dpTable_ext {α : Type*} {t : ℕ} {T₁ T₂ : DPTable α t}
    (he : ∀ sd, T₁.entries sd = T₂.entries sd) (hl : T₁.ell = T₂.ell) : T₁ = T₂ := by
  cases T₁; cases T₂; congr 1; exact funext he

/-- Forward transport of `CheckLeafDP` along an injective node-ID map `f`. -/
theorem checkLeafDP_map {α β : Type*} [DecidableEq α] [DecidableEq β] {t : ℕ}
    {f : α → β} (hf : Function.Injective f) {isVertβ : β → Bool}
    {infoV : LocalAncInfo α (t + 1)} (hvert : ∀ x, isVertβ (f x) = infoV.isVert x)
    {v : α} {T : DPTable α t} (hT : CheckLeafDP infoV v T) :
    CheckLeafDP (infoV.map f isVertβ) (f v) (T.map f) := by
  have hrad : (infoV.map f isVertβ).adjRad = infoV.adjRad :=
    funext fun i ↦ funext fun j ↦ LocalAncInfo.map_adjRad f isVertβ infoV i j
  have hG : (infoV.map f isVertβ).adjG = infoV.adjG :=
    funext fun i ↦ funext fun j ↦ LocalAncInfo.map_adjG f isVertβ infoV i j
  have hvert' : ∀ x, (infoV.map f isVertβ).isVert (f x) = infoV.isVert x := fun x ↦
    (LocalAncInfo.map_isVert f isVertβ infoV (f x)).trans (hvert x)
  have hmk : ∀ π J, mkLeafPartialSol (infoV.map f isVertβ) π J =
      (mkLeafPartialSol infoV π J).map f := fun π J ↦
    mkLeafPartialSol_of_injective hf (LocalAncInfo.map_anc f isVertβ infoV) hvert' hG
      (LocalAncInfo.map_edgeFaces f isVertβ infoV) π J
  have his : ∀ π J Q, isLeafPartialSol (infoV.map f isVertβ) (f v) π J (Q.map f) =
      isLeafPartialSol infoV v π J Q := fun π J Q ↦
    isLeafPartialSol_of_injective hf (LocalAncInfo.map_anc f isVertβ infoV) hvert' hrad hG
      (LocalAncInfo.map_edgeFaces f isVertβ infoV) v π J Q
  have hbad : ∀ idxs, isLeafBadCycle (infoV.map f isVertβ) idxs = isLeafBadCycle infoV idxs :=
    fun idxs ↦ isLeafBadCycle_of_injective hf (LocalAncInfo.map_anc f isVertβ infoV) hvert' hrad hG
      (LocalAncInfo.map_edgeFaces f isVertβ infoV) idxs
  refine ⟨fun sd hsub ↦ ?_, fun sd hnot ↦ ?_, by simpa using hT.ell_le, fun hlt ↦ ?_,
    fun idxs hb ↦ ?_⟩
  · simp only [DPTable.map_entries, hT.entries_good sd hsub, hmk, his]
    split_ifs <;> rfl
  · simp [DPTable.map_entries, hT.entries_bad sd hnot]
  · rw [DPTable.map_ell] at hlt ⊢
    obtain ⟨idxs, hb, hlen⟩ := hT.ell_wit hlt
    exact ⟨idxs, by rwa [hbad], hlen⟩
  · rw [DPTable.map_ell]; exact hT.ell_min idxs (by rwa [← hbad])

/-- Pullback of `CheckLeafDP` along an injective node-ID map `f`. -/
theorem checkLeafDP_pullback {α β : Type*} [DecidableEq α] [DecidableEq β] {t : ℕ}
    {f : α → β} (hf : Function.Injective f) {isVertβ : β → Bool}
    {infoV : LocalAncInfo α (t + 1)} (hvert : ∀ x, isVertβ (f x) = infoV.isVert x)
    {v : α} {Tβ : DPTable β t} (hT : CheckLeafDP (infoV.map f isVertβ) (f v) Tβ) :
    ∃ Tα : DPTable α t, Tβ = Tα.map f ∧ CheckLeafDP infoV v Tα := by
  classical
  have hrad : (infoV.map f isVertβ).adjRad = infoV.adjRad :=
    funext fun i ↦ funext fun j ↦ LocalAncInfo.map_adjRad f isVertβ infoV i j
  have hG : (infoV.map f isVertβ).adjG = infoV.adjG :=
    funext fun i ↦ funext fun j ↦ LocalAncInfo.map_adjG f isVertβ infoV i j
  have hvert' : ∀ x, (infoV.map f isVertβ).isVert (f x) = infoV.isVert x := fun x ↦
    (LocalAncInfo.map_isVert f isVertβ infoV (f x)).trans (hvert x)
  have hmk : ∀ π J, mkLeafPartialSol (infoV.map f isVertβ) π J =
      (mkLeafPartialSol infoV π J).map f := fun π J ↦
    mkLeafPartialSol_of_injective hf (LocalAncInfo.map_anc f isVertβ infoV) hvert' hG
      (LocalAncInfo.map_edgeFaces f isVertβ infoV) π J
  have his : ∀ π J Q, isLeafPartialSol (infoV.map f isVertβ) (f v) π J (Q.map f) =
      isLeafPartialSol infoV v π J Q := fun π J Q ↦
    isLeafPartialSol_of_injective hf (LocalAncInfo.map_anc f isVertβ infoV) hvert' hrad hG
      (LocalAncInfo.map_edgeFaces f isVertβ infoV) v π J Q
  have hbad : ∀ idxs, isLeafBadCycle (infoV.map f isVertβ) idxs = isLeafBadCycle infoV idxs :=
    fun idxs ↦ isLeafBadCycle_of_injective hf (LocalAncInfo.map_anc f isVertβ infoV) hvert' hrad hG
      (LocalAncInfo.map_edgeFaces f isVertβ infoV) idxs
  let entries : StateDesc t → List (PartialSol α) := fun sd ↦
    if sd.2.Sublist (patternIntervals sd.1) then
      let Q₀ := mkLeafPartialSol infoV sd.1 sd.2
      if isLeafPartialSol infoV v sd.1 sd.2 Q₀ then [Q₀] else []
    else []
  let Tα : DPTable α t := ⟨entries, Tβ.ell⟩
  refine ⟨Tα, ?_, ⟨fun sd hsub ↦ by simp [Tα, entries, hsub],
    fun sd hnot ↦ by simp [Tα, entries, hnot], hT.ell_le, fun hlt ↦ ?_, fun idxs hb ↦ ?_⟩⟩
  · refine dpTable_ext (fun sd ↦ ?_) (by simp [Tα])
    rw [DPTable.map_entries]
    by_cases hsub : sd.2.Sublist (patternIntervals sd.1)
    · have h1 := hT.entries_good sd hsub
      dsimp only at h1
      rw [h1, hmk, his]
      simp only [Tα, entries, hsub, ↓reduceIte]
      split_ifs <;> rfl
    · have h1 := hT.entries_bad sd hsub
      simp [h1, Tα, entries, hsub]
  · obtain ⟨idxs, hb, hlen⟩ := hT.ell_wit hlt
    exact ⟨idxs, by rwa [← hbad], hlen⟩
  · exact hT.ell_min idxs (by rwa [hbad])

/-- Forward transport of `CheckMergeChildrenDP` along an injective node-ID map `f`. -/
theorem checkMergeChildrenDP_map {α β : Type*} [DecidableEq α] [DecidableEq β] {t : ℕ}
    {f : α → β} (hf : Function.Injective f) {isVertβ : β → Bool}
    {info : LocalAncInfo α t} (hvert : ∀ x, isVertβ (f x) = info.isVert x)
    {T₁ T₂ T : DPTable α t} (hT : CheckMergeChildrenDP info T₁ T₂ T) :
    CheckMergeChildrenDP (info.map f isVertβ) (T₁.map f) (T₂.map f) (T.map f) := by
  have hslot_inj : Function.Injective (List.map (Option.map f)) :=
    List.map_injective_iff.mpr (Option.map_injective hf)
  refine ⟨fun sd ↦ ?_, fun π J J₁ J₂ hsub hpart ↦ ?_,
    by simpa using hT.ell_le_left, by simpa using hT.ell_le_right, by simpa using hT.ell_le_ten,
    fun π J₁ J₂ hpart Q₁β hQ₁β Q₂β hQ₂β hcomp hnf ↦ ?_, fun hlt ↦ ?_⟩
  · obtain ⟨hlen, hnd, hmem⟩ := hT.entries_valid sd
    refine ⟨by simpa using hlen, ?_, fun Qβ hQβ ↦ ?_⟩
    · have hmap : ((T.map f).entries sd).map PartialSol.slot =
          ((T.entries sd).map PartialSol.slot).map (List.map (Option.map f)) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]
      exact hnd.map hslot_inj
    · rw [DPTable.map_entries] at hQβ
      obtain ⟨Qα, hQα, rfl⟩ := List.mem_map.mp hQβ
      obtain ⟨hsub, J₁, J₂, hpart, Q₁, hQ₁, Q₂, hQ₂, rfl⟩ := hmem Qα hQα
      exact ⟨hsub, J₁, J₂, hpart,
        Q₁.map f, by rw [DPTable.map_entries]; exact List.mem_map_of_mem hQ₁,
        Q₂.map f, by rw [DPTable.map_entries]; exact List.mem_map_of_mem hQ₂,
        (mergePartialSol_map hvert Q₁ Q₂).symm⟩
  · rcases hT.entries_cov π J J₁ J₂ hsub hpart with hfull | hcov
    · exact Or.inl (by simpa using hfull)
    · right
      intro Q₁β hQ₁β Q₂β hQ₂β
      rw [DPTable.map_entries] at hQ₁β hQ₂β
      obtain ⟨Q₁, hQ₁, rfl⟩ := List.mem_map.mp hQ₁β
      obtain ⟨Q₂, hQ₂, rfl⟩ := List.mem_map.mp hQ₂β
      obtain ⟨Q, hQ, hsl⟩ := hcov Q₁ hQ₁ Q₂ hQ₂
      refine ⟨Q.map f, by rw [DPTable.map_entries]; exact List.mem_map_of_mem hQ, ?_⟩
      rw [mergePartialSol_map hvert, PartialSol.map_slot, PartialSol.map_slot, hsl]
  · rw [DPTable.map_entries] at hQ₁β hQ₂β
    obtain ⟨Q₁, hQ₁, rfl⟩ := List.mem_map.mp hQ₁β
    obtain ⟨Q₂, hQ₂, rfl⟩ := List.mem_map.mp hQ₂β
    have hmeq := mergePartialSol_map hvert Q₁ Q₂
    rw [hmeq] at hcomp hnf
    have hcomp' : ∀ k < π.len, ((mergePartialSol info Q₁ Q₂).slot[k]?.join).isSome := fun k hk ↦ by
      have hk' := hcomp k hk
      rw [PartialSol.map_slot, getElem?_map_option_join'] at hk'
      simpa using hk'
    have hnf' : isNonFacialComplete (mergePartialSol info Q₁ Q₂) = true := by
      rwa [isNonFacialComplete_map hf] at hnf
    rw [DPTable.map_ell]
    exact hT.ell_complete π J₁ J₂ hpart Q₁ hQ₁ Q₂ hQ₂ hcomp' hnf'
  · rw [DPTable.map_ell, DPTable.map_ell, DPTable.map_ell] at hlt
    obtain ⟨π, J₁, J₂, hpart, Q₁, hQ₁, Q₂, hQ₂, hcomp, hnf, hlen⟩ := hT.ell_sound hlt
    refine ⟨π, J₁, J₂, hpart, Q₁.map f, by rw [DPTable.map_entries]; exact List.mem_map_of_mem hQ₁,
      Q₂.map f, by rw [DPTable.map_entries]; exact List.mem_map_of_mem hQ₂, ?_, ?_,
      by rw [DPTable.map_ell]; exact hlen⟩
    · intro k hk
      rw [mergePartialSol_map hvert, PartialSol.map_slot, getElem?_map_option_join']
      simpa using hcomp k hk
    · rw [mergePartialSol_map hvert, isNonFacialComplete_map hf]; exact hnf

/-- Pullback of `CheckMergeChildrenDP` along an injective node-ID map `f`. -/
theorem checkMergeChildrenDP_pullback {α β : Type*} [DecidableEq α] [DecidableEq β] {t : ℕ}
    {f : α → β} (hf : Function.Injective f) {isVertβ : β → Bool}
    {info : LocalAncInfo α t} (hvert : ∀ x, isVertβ (f x) = info.isVert x)
    {T₁ T₂ : DPTable α t} {Tβ : DPTable β t}
    (hT : CheckMergeChildrenDP (info.map f isVertβ) (T₁.map f) (T₂.map f) Tβ) :
    ∃ Tα : DPTable α t, Tβ = Tα.map f ∧ CheckMergeChildrenDP info T₁ T₂ Tα := by
  classical
  have hpre : ∀ (sd : StateDesc t) (Qβ : PartialSol β), Qβ ∈ Tβ.entries sd →
      ∃ Qα : PartialSol α, Qα.map f = Qβ := by
    intro sd Qβ hQβ
    obtain ⟨_, J₁, J₂, _, Q₁β, hQ₁β, Q₂β, hQ₂β, rfl⟩ := (hT.entries_valid sd).2.2 Qβ hQβ
    rw [DPTable.map_entries] at hQ₁β hQ₂β
    obtain ⟨Q₁, _, rfl⟩ := List.mem_map.mp hQ₁β
    obtain ⟨Q₂, _, rfl⟩ := List.mem_map.mp hQ₂β
    exact ⟨mergePartialSol info Q₁ Q₂, (mergePartialSol_map hvert Q₁ Q₂).symm⟩
  let entries : StateDesc t → List (PartialSol α) := fun sd ↦
    (Tβ.entries sd).attach.map fun ⟨Qβ, hQβ⟩ ↦ (hpre sd Qβ hQβ).choose
  let Tα : DPTable α t := ⟨entries, Tβ.ell⟩
  have hmap_ent : ∀ sd, (Tα.entries sd).map (PartialSol.map f) = Tβ.entries sd := fun sd ↦ by
    dsimp only [Tα, entries]
    rw [List.map_map]
    have hcongr : (Tβ.entries sd).attach.map
        (PartialSol.map f ∘ fun x : {Q // Q ∈ Tβ.entries sd} ↦ (hpre sd x.1 x.2).choose) =
        (Tβ.entries sd).attach.map (fun x : {Q // Q ∈ Tβ.entries sd} ↦ x.1) :=
      List.map_congr_left fun x _ ↦ (hpre sd x.1 x.2).choose_spec
    rw [hcongr]
    simp
  have hTeq : Tβ = Tα.map f := dpTable_ext (fun sd ↦ by rw [DPTable.map_entries, hmap_ent])
    (by simp [Tα])
  have hslot_inj : Function.Injective (List.map (Option.map f)) :=
    List.map_injective_iff.mpr (Option.map_injective hf)
  refine ⟨Tα, hTeq, ⟨fun sd ↦ ?_, fun π J J₁ J₂ hsub hpart ↦ ?_,
    by simpa [Tα] using hT.ell_le_left, by simpa [Tα] using hT.ell_le_right,
    by simpa [Tα] using hT.ell_le_ten,
    fun π J₁ J₂ hpart Q₁ hQ₁ Q₂ hQ₂ hcomp hnf ↦ ?_, fun hlt ↦ ?_⟩⟩
  · obtain ⟨hlen, hnd, hmem⟩ := hT.entries_valid sd
    rw [← hmap_ent sd] at hlen hnd hmem
    refine ⟨by simpa using hlen, ?_, fun Qα hQα ↦ ?_⟩
    · have hnd' : ((Tα.entries sd).map PartialSol.slot).map (List.map (Option.map f)) =
          ((Tα.entries sd).map (PartialSol.map f)).map PartialSol.slot := by
        simp [List.map_map, Function.comp_def]
      rw [← hnd'] at hnd
      exact (List.nodup_map_iff hslot_inj).mp hnd
    · obtain ⟨hsub, J₁, J₂, hpart, Q₁β, hQ₁β, Q₂β, hQ₂β, hQeq⟩ :=
        hmem (Qα.map f) (List.mem_map_of_mem hQα)
      rw [DPTable.map_entries] at hQ₁β hQ₂β
      obtain ⟨Q₁, hQ₁, rfl⟩ := List.mem_map.mp hQ₁β
      obtain ⟨Q₂, hQ₂, rfl⟩ := List.mem_map.mp hQ₂β
      rw [mergePartialSol_map hvert] at hQeq
      exact ⟨hsub, J₁, J₂, hpart, Q₁, hQ₁, Q₂, hQ₂, PartialSol.map_injective hf hQeq⟩
  · rcases hT.entries_cov π J J₁ J₂ hsub hpart with hfull | hcov
    · rw [← hmap_ent (π, J), List.length_map] at hfull; exact Or.inl hfull
    · right
      intro Q₁ hQ₁ Q₂ hQ₂
      obtain ⟨Qβ, hQβ, hsl⟩ := hcov (Q₁.map f)
        (by rw [DPTable.map_entries]; exact List.mem_map_of_mem hQ₁)
        (Q₂.map f) (by rw [DPTable.map_entries]; exact List.mem_map_of_mem hQ₂)
      rw [← hmap_ent (π, J)] at hQβ
      obtain ⟨Qα, hQα, rfl⟩ := List.mem_map.mp hQβ
      rw [mergePartialSol_map hvert, PartialSol.map_slot, PartialSol.map_slot] at hsl
      exact ⟨Qα, hQα, hslot_inj hsl⟩
  · have hcomp' : ∀ k < π.len,
        ((mergePartialSol (info.map f isVertβ) (Q₁.map f) (Q₂.map f)).slot[k]?.join).isSome :=
      fun k hk ↦ by
        rw [mergePartialSol_map hvert, PartialSol.map_slot, getElem?_map_option_join']
        simpa using hcomp k hk
    have hnf' : isNonFacialComplete
        (mergePartialSol (info.map f isVertβ) (Q₁.map f) (Q₂.map f)) = true := by
      rw [mergePartialSol_map hvert, isNonFacialComplete_map hf]; exact hnf
    exact hT.ell_complete π J₁ J₂ hpart (Q₁.map f)
      (by rw [DPTable.map_entries]; exact List.mem_map_of_mem hQ₁)
      (Q₂.map f) (by rw [DPTable.map_entries]; exact List.mem_map_of_mem hQ₂) hcomp' hnf'
  · have hlt' : Tβ.ell < min (T₁.map f).ell (T₂.map f).ell := by simpa [Tα] using hlt
    obtain ⟨π, J₁, J₂, hpart, Q₁β, hQ₁β, Q₂β, hQ₂β, hcomp, hnf, hlen⟩ := hT.ell_sound hlt'
    rw [DPTable.map_entries] at hQ₁β hQ₂β
    obtain ⟨Q₁, hQ₁, rfl⟩ := List.mem_map.mp hQ₁β
    obtain ⟨Q₂, hQ₂, rfl⟩ := List.mem_map.mp hQ₂β
    rw [mergePartialSol_map hvert] at hcomp hnf
    refine ⟨π, J₁, J₂, hpart, Q₁, hQ₁, Q₂, hQ₂, fun k hk ↦ ?_, ?_, hlen⟩
    · have hk' := hcomp k hk
      rw [PartialSol.map_slot, getElem?_map_option_join'] at hk'
      simpa using hk'
    · rwa [isNonFacialComplete_map hf] at hnf

/-- Forward transport of `CheckMergeParentDP` along an injective node-ID map `f`. -/
theorem checkMergeParentDP_map {α β : Type*} [DecidableEq α] [DecidableEq β] {t : ℕ}
    {f : α → β} (hf : Function.Injective f)
    {T_ch : DPTable α (t + 1)} {T : DPTable α t} (hT : CheckMergeParentDP T_ch T) :
    CheckMergeParentDP (T_ch.map f) (T.map f) := by
  have hslot_inj : Function.Injective (List.map (Option.map f)) :=
    List.map_injective_iff.mpr (Option.map_injective hf)
  refine ⟨fun sd ↦ ?_, fun π J hsub ↦ ?_, by simpa using hT.ell_eq⟩
  · obtain ⟨hlen, hnd, hmem⟩ := hT.entries_valid sd
    refine ⟨by simpa using hlen, ?_, fun Qβ hQβ ↦ ?_⟩
    · have hmap : ((T.map f).entries sd).map PartialSol.slot =
          ((T.entries sd).map PartialSol.slot).map (List.map (Option.map f)) := by
        simp [List.map_map, Function.comp_def]
      rw [hmap]; exact hnd.map hslot_inj
    · rw [DPTable.map_entries] at hQβ
      obtain ⟨Qα, hQα, rfl⟩ := List.mem_map.mp hQβ
      obtain ⟨hsub, sdc, hsdc, hQsdc⟩ := hmem Qα hQα
      exact ⟨hsub, sdc, hsdc, by rw [DPTable.map_entries]; exact List.mem_map_of_mem hQsdc⟩
  · rcases hT.entries_cov π J hsub with hfull | hcov
    · exact Or.inl (by simpa using hfull)
    · right
      intro sdc hsdc Qβ hQβ
      rw [DPTable.map_entries] at hQβ
      obtain ⟨Qα, hQα, rfl⟩ := List.mem_map.mp hQβ
      obtain ⟨Q', hQ', hsl⟩ := hcov sdc hsdc Qα hQα
      exact ⟨Q'.map f, by rw [DPTable.map_entries]; exact List.mem_map_of_mem hQ', by simp [hsl]⟩

/-- Pullback of `CheckMergeParentDP` along an injective node-ID map `f`. -/
theorem checkMergeParentDP_pullback {α β : Type*} [DecidableEq α] [DecidableEq β] {t : ℕ}
    {f : α → β} (hf : Function.Injective f)
    {T_ch : DPTable α (t + 1)} {Tβ : DPTable β t}
    (hT : CheckMergeParentDP (T_ch.map f) Tβ) :
    ∃ Tα : DPTable α t, Tβ = Tα.map f ∧ CheckMergeParentDP T_ch Tα := by
  classical
  have hpre : ∀ (sd : StateDesc t) (Qβ : PartialSol β), Qβ ∈ Tβ.entries sd →
      ∃ Qα : PartialSol α, Qα.map f = Qβ := by
    intro sd Qβ hQβ
    obtain ⟨_, sdc, _, hQsdc⟩ := (hT.entries_valid sd).2.2 Qβ hQβ
    rw [DPTable.map_entries] at hQsdc
    obtain ⟨Qα, _, rfl⟩ := List.mem_map.mp hQsdc
    exact ⟨Qα, rfl⟩
  let entries : StateDesc t → List (PartialSol α) := fun sd ↦
    (Tβ.entries sd).attach.map fun ⟨Qβ, hQβ⟩ ↦ (hpre sd Qβ hQβ).choose
  let Tα : DPTable α t := ⟨entries, Tβ.ell⟩
  have hmap_ent : ∀ sd, (Tα.entries sd).map (PartialSol.map f) = Tβ.entries sd := fun sd ↦ by
    dsimp only [Tα, entries]
    rw [List.map_map]
    have hcongr : (Tβ.entries sd).attach.map
        (PartialSol.map f ∘ fun x : {Q // Q ∈ Tβ.entries sd} ↦ (hpre sd x.1 x.2).choose) =
        (Tβ.entries sd).attach.map (fun x : {Q // Q ∈ Tβ.entries sd} ↦ x.1) :=
      List.map_congr_left fun x _ ↦ (hpre sd x.1 x.2).choose_spec
    rw [hcongr]
    simp
  have hTeq : Tβ = Tα.map f := dpTable_ext (fun sd ↦ by rw [DPTable.map_entries, hmap_ent])
    (by simp [Tα])
  have hslot_inj : Function.Injective (List.map (Option.map f)) :=
    List.map_injective_iff.mpr (Option.map_injective hf)
  refine ⟨Tα, hTeq, ⟨fun sd ↦ ?_, fun π J hsub ↦ ?_, by simpa [Tα] using hT.ell_eq⟩⟩
  · obtain ⟨hlen, hnd, hmem⟩ := hT.entries_valid sd
    rw [← hmap_ent sd] at hlen hnd hmem
    refine ⟨by simpa using hlen, ?_, fun Qα hQα ↦ ?_⟩
    · have hnd' : ((Tα.entries sd).map PartialSol.slot).map (List.map (Option.map f)) =
          ((Tα.entries sd).map (PartialSol.map f)).map PartialSol.slot := by
        simp [List.map_map, Function.comp_def]
      rw [← hnd'] at hnd
      exact (List.nodup_map_iff hslot_inj).mp hnd
    · obtain ⟨hsub, sdc, hsdc, hQsdc⟩ := hmem (Qα.map f) (List.mem_map_of_mem hQα)
      rw [DPTable.map_entries] at hQsdc
      obtain ⟨Q₀, hQ₀, hQeq⟩ := List.mem_map.mp hQsdc
      rw [PartialSol.map_injective hf hQeq] at hQ₀
      exact ⟨hsub, sdc, hsdc, hQ₀⟩
  · rcases hT.entries_cov π J hsub with hfull | hcov
    · rw [← hmap_ent (π, J), List.length_map] at hfull; exact Or.inl hfull
    · right
      intro sdc hsdc Qα hQα
      obtain ⟨Qβ, hQβ, hsl⟩ := hcov sdc hsdc (Qα.map f)
        (by rw [DPTable.map_entries]; exact List.mem_map_of_mem hQα)
      rw [← hmap_ent (π, J)] at hQβ
      obtain ⟨Q', hQ', rfl⟩ := List.mem_map.mp hQβ
      rw [PartialSol.map_slot, PartialSol.map_slot] at hsl
      exact ⟨Q', hQ', hslot_inj hsl⟩

/-! ### 2. Spanning-Tree Geometry Helpers for Subtree Unions -/

private lemma descSet_eq_singleton_of_children_nil {W : Type*} {H : SimpleGraph W} {h : ℕ}
    {S : SpanningTD H h} {children : W → List W}
    (hch_mem : ∀ v u, u ∈ children v ↔ S.td.parent u = some v)
    {v : W} (hnil : children v = []) :
    S.descSet v = {v} := by
  ext w
  rw [S.mem_descSet_iff_eq_or_child, Set.mem_singleton_iff]
  constructor
  · rintro (rfl | ⟨u, hu, _⟩)
    · rfl
    · have := (hch_mem v u).mpr hu; rw [hnil] at this; simp at this
  · rintro rfl; exact Or.inl rfl

private lemma descSet_eq_insert_biUnion_children {W : Type*} {H : SimpleGraph W} {h : ℕ}
    {S : SpanningTD H h} {children : W → List W}
    (hch_mem : ∀ v u, u ∈ children v ↔ S.td.parent u = some v) (v : W) :
    S.descSet v = insert v (⋃ u ∈ children v, S.descSet u) := by
  ext w
  rw [S.mem_descSet_iff_eq_or_child, Set.mem_insert_iff, Set.mem_iUnion₂]
  simp only [hch_mem, exists_prop]

private lemma image_val_disjoint_anc_desc {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {H_verts : Set (V ⊕ Face M)} {h : ℕ}
    (S : SpanningTD ((augRadialGraph M).induce H_verts) h) (v : H_verts) :
    Disjoint (Set.range (fun i : Fin (S.td.level v) ↦ (S.ancAt v i).1))
      (Subtype.val '' S.descSet v) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨w, hw, heq⟩
  have h1 : S.ancAt v i = w := Subtype.ext heq.symm
  exact Set.disjoint_left.mp (S.disjoint_ancSet_descSet v) (S.ancAt_spec v i).1 (h1 ▸ hw)

private lemma image_val_disjoint_ancChild_desc {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {H_verts : Set (V ⊕ Face M)} {h : ℕ}
    (S : SpanningTD ((augRadialGraph M).induce H_verts) h) {v c : H_verts}
    (hp : S.td.parent c = some v) :
    Disjoint (Set.range (fun i : Fin ((S.td.level v : ℕ) + 1) ↦ (S.ancAtChild v i).1))
      (Subtype.val '' S.descSet c) := by
  rw [Set.disjoint_left]
  rintro _ ⟨i, rfl⟩ ⟨w, hw, heq⟩
  have h1 : S.ancAtChild v i = w := Subtype.ext heq.symm
  have hmem : S.ancAtChild v i ∈ S.ancSet c := by
    rw [S.ancSet_child hp, ← S.range_ancAtChild v]
    exact ⟨i, rfl⟩
  exact Set.disjoint_left.mp (S.disjoint_ancSet_descSet c) hmem (h1 ▸ hw)

private lemma not_mem_anc_self {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {H_verts : Set (V ⊕ Face M)} {h : ℕ}
    (S : SpanningTD ((augRadialGraph M).induce H_verts) h) (v : H_verts) :
    v.1 ∉ Set.range (fun i : Fin (S.td.level v) ↦ (S.ancAt v i).1) := by
  rintro ⟨i, hi⟩
  have heq : S.ancAt v i = v := Subtype.ext hi
  have h1 : S.ancAt v i ∈ S.ancSet v := (S.ancAt_spec v i).1
  have h2 : S.ancAt v i ∈ S.descSet v := by rw [heq]; exact S.mem_descSet_self v
  exact Set.disjoint_left.mp (S.disjoint_ancSet_descSet v) h1 h2

private lemma not_mem_child_desc {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {H_verts : Set (V ⊕ Face M)} {h : ℕ}
    (S : SpanningTD ((augRadialGraph M).induce H_verts) h) {v c : H_verts}
    (hp : S.td.parent c = some v) :
    v.1 ∉ Subtype.val '' S.descSet c := by
  rintro ⟨w, hw, heq⟩
  have h1 : w = v := Subtype.ext heq
  subst w
  have hmem : v ∈ S.ancSet c := by rw [S.ancSet_child hp]; exact Set.mem_insert v _
  exact Set.disjoint_left.mp (S.disjoint_ancSet_descSet c) hmem hw

private def prefixDescSet {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {H_verts : Set (V ⊕ Face M)} {h : ℕ}
    (S : SpanningTD ((augRadialGraph M).induce H_verts) h)
    (ch : List H_verts) (k : ℕ) : Set (V ⊕ Face M) :=
  ⋃ (r : Fin ch.length) (_ : r.1 ≤ k), Subtype.val '' S.descSet (ch[r.1]'r.2)

private lemma prefixDescSet_zero {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {H_verts : Set (V ⊕ Face M)} {h : ℕ}
    (S : SpanningTD ((augRadialGraph M).induce H_verts) h)
    {ch : List H_verts} (hpos : 0 < ch.length) :
    prefixDescSet S ch 0 = Subtype.val '' S.descSet (ch[0]'hpos) := by
  ext x
  simp only [prefixDescSet, Set.mem_iUnion, Nat.le_zero]
  constructor
  · rintro ⟨r, hr, hx⟩
    have : r = ⟨0, hpos⟩ := Fin.ext hr
    simpa [this] using hx
  · intro hx; exact ⟨⟨0, hpos⟩, rfl, hx⟩

private lemma prefixDescSet_succ {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {H_verts : Set (V ⊕ Face M)} {h : ℕ}
    (S : SpanningTD ((augRadialGraph M).induce H_verts) h)
    {ch : List H_verts} {j : ℕ} (hj : j + 1 < ch.length) :
    prefixDescSet S ch (j + 1) =
      prefixDescSet S ch j ∪ Subtype.val '' S.descSet (ch[j + 1]'hj) := by
  ext x
  simp only [prefixDescSet, Set.mem_union, Set.mem_iUnion]
  constructor
  · rintro ⟨r, hr, hx⟩
    by_cases hle : r.1 ≤ j
    · exact Or.inl ⟨r, hle, hx⟩
    · have heq : r.1 = j + 1 := by omega
      right; simpa [heq] using hx
  · rintro (⟨r, hr, hx⟩ | hx)
    · exact ⟨r, by omega, hx⟩
    · exact ⟨⟨j + 1, hj⟩, le_rfl, hx⟩

private lemma prefixDescSet_last {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {H_verts : Set (V ⊕ Face M)} {h : ℕ}
    (S : SpanningTD ((augRadialGraph M).induce H_verts) h)
    {ch : List H_verts} (hpos : 0 < ch.length) :
    prefixDescSet S ch (ch.length - 1) = ⋃ u ∈ ch, Subtype.val '' S.descSet u := by
  ext x
  simp only [prefixDescSet, Set.mem_iUnion]
  constructor
  · rintro ⟨r, _, hx⟩; exact ⟨ch[r.1]'r.2, List.getElem_mem r.2, hx⟩
  · rintro ⟨u, hu, hx⟩
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hu
    exact ⟨⟨r, hr⟩, by omega, hx⟩

private lemma prefixDescSet_disjoint_ancChild {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {H_verts : Set (V ⊕ Face M)} {h : ℕ}
    (S : SpanningTD ((augRadialGraph M).induce H_verts) h)
    {v : H_verts} {ch : List H_verts} (hpar : ∀ u ∈ ch, S.td.parent u = some v) (k : ℕ) :
    Disjoint (Set.range (fun i : Fin ((S.td.level v : ℕ) + 1) ↦ (S.ancAtChild v i).1))
      (prefixDescSet S ch k) := by
  rw [Set.disjoint_left]
  rintro x hx ⟨_, ⟨r, rfl⟩, ⟨_, ⟨_, rfl⟩, hxr⟩⟩
  exact Set.disjoint_left.mp
    (image_val_disjoint_ancChild_desc S (hpar _ (List.getElem_mem r.2))) hx hxr

private lemma prefixDescSet_disjoint_next {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {H_verts : Set (V ⊕ Face M)} {h : ℕ}
    (S : SpanningTD ((augRadialGraph M).induce H_verts) h)
    {v : H_verts} {ch : List H_verts} (hnd : ch.Nodup)
    (hpar : ∀ u ∈ ch, S.td.parent u = some v) {j : ℕ} (hj : j + 1 < ch.length) :
    Disjoint (prefixDescSet S ch j) (Subtype.val '' S.descSet (ch[j + 1]'hj)) ∧
    ∀ x ∈ prefixDescSet S ch j, ∀ y ∈ Subtype.val '' S.descSet (ch[j + 1]'hj),
      ¬ (augRadialGraph M).Adj x y := by
  constructor
  · rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨r, rfl⟩, ⟨_, ⟨hr, rfl⟩, ⟨w₁, hw₁, rfl⟩⟩⟩ ⟨w₂, hw₂, heq⟩
    have hw : w₁ = w₂ := Subtype.ext heq.symm
    have hne : ch[r.1]'r.2 ≠ ch[j + 1]'hj := by
      intro h; have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    exact Set.disjoint_left.mp
      (S.disjoint_descSet_of_children (hpar _ (List.getElem_mem r.2))
        (hpar _ (List.getElem_mem hj)) hne) hw₁ (hw ▸ hw₂)
  · rintro _ ⟨_, ⟨r, rfl⟩, ⟨_, ⟨hr, rfl⟩, ⟨w₁, hw₁, rfl⟩⟩⟩ _ ⟨w₂, hw₂, rfl⟩ hadj
    have hne : ch[r.1]'r.2 ≠ ch[j + 1]'hj := by
      intro h; have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
    exact S.not_adj_of_distinct_children (hpar _ (List.getElem_mem r.2))
      (hpar _ (List.getElem_mem hj)) hne hw₁ hw₂ hadj

/-! ### 3. 10-Color Treedepth DP Forest (`VerifiedDPForest`) -/

/-- A locally verified treedepth DP forest over node-ID carrier `α` on a spanning-tree treedepth
decomposition `S` with per-node child orderings `children`. -/
structure VerifiedDPForest {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {H_verts : Set (V ⊕ Face M)} {h : ℕ}
    (S : SpanningTD ((augRadialGraph M).induce H_verts) h)
    {α : Type*} [DecidableEq α]
    (nodeId : V ⊕ Face M → α) (isVertα : α → Bool)
    (children : H_verts → List H_verts) where
  /-- DP table stored at each node `v ∈ H_verts`. -/
  tab : ∀ v : H_verts, DPTable α (S.td.level v)
  /-- Prefix child-merge tables along `children v` (at boundary size `level v + 1`). -/
  pref : ∀ v : H_verts, Fin (children v).length → DPTable α ((S.td.level v : ℕ) + 1)
  /-- Leaf base-case check whenever `v` has no children. -/
  leaf_check : ∀ v : H_verts, children v = [] →
    CheckLeafDP ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild v i).1)).map nodeId isVertα)
      (nodeId v.1) (tab v)
  /-- First prefix table equals the first child's table (cast to `level v + 1`). -/
  pref_zero : ∀ (v : H_verts) (hpos : 0 < (children v).length),
    ∀ hlev : (S.td.level ((children v)[0]'hpos) : ℕ) = (S.td.level v : ℕ) + 1,
      pref v ⟨0, hpos⟩ = (tab ((children v)[0]'hpos)).cast hlev
  /-- Each subsequent prefix table merges the previous prefix with the next child. -/
  pref_succ : ∀ (v : H_verts) (j : ℕ) (hj : j + 1 < (children v).length),
    ∀ hlev : (S.td.level ((children v)[j + 1]'hj) : ℕ) = (S.td.level v : ℕ) + 1,
      CheckMergeChildrenDP
        ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild v i).1)).map nodeId isVertα)
        (pref v ⟨j, by omega⟩) ((tab ((children v)[j + 1]'hj)).cast hlev) (pref v ⟨j + 1, hj⟩)
  /-- Internal-node parent promotion from the final child prefix table to `tab v`. -/
  parent_check : ∀ (v : H_verts) (hpos : 0 < (children v).length),
    CheckMergeParentDP (pref v ⟨(children v).length - 1, Nat.sub_lt hpos (by omega)⟩) (tab v)

/-- **Completeness of `VerifiedDPForest`**: for any `3`-connected planar map `M`, spanning-tree
treedepth decomposition `S` of `R(G)[H_verts]`, injective `nodeId : V ⊕ Face M → α`, and valid
child orderings `children`, there exists a `VerifiedDPForest`. -/
theorem exists_verifiedDPForest {V : Type*} [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {M : PlanarMap G}
    {H_verts : Set (V ⊕ Face M)} {h : ℕ}
    (S : SpanningTD ((augRadialGraph M).induce H_verts) h)
    {α : Type*} [DecidableEq α]
    (nodeId : V ⊕ Face M → α) (hnode_inj : Function.Injective nodeId)
    (isVertα : α → Bool) (hvert : ∀ x, isVertα (nodeId x) = x.isLeft)
    (children : H_verts → List H_verts)
    (hch_nd : ∀ v, (children v).Nodup)
    (hch_mem : ∀ v u, u ∈ children v ↔ S.td.parent u = some v) :
    Nonempty (VerifiedDPForest S nodeId isVertα children) := by
  classical
  -- Step 1: Build raw `(V ⊕ Face M)`-labeled tables bottom-up by induction on `k ≥ h - level v`.
  have hbuild : ∀ k : ℕ,
      ∃ (tab : ∀ v : H_verts, DPTable (V ⊕ Face M) (S.td.level v))
        (pref : ∀ v : H_verts, Fin (children v).length →
          DPTable (V ⊕ Face M) ((S.td.level v : ℕ) + 1)),
        ∀ v : H_verts, h - (S.td.level v : ℕ) < k →
          IsValidDPTable M (fun i ↦ (S.ancAt v i).1) (Subtype.val '' S.descSet v) (tab v) ∧
          (children v = [] →
            CheckLeafDP (planarLocalAncInfo M (fun i ↦ (S.ancAtChild v i).1)) v.1 (tab v)) ∧
          (∀ (hpos : 0 < (children v).length)
              (hlev : (S.td.level ((children v)[0]'hpos) : ℕ) = (S.td.level v : ℕ) + 1),
            pref v ⟨0, hpos⟩ = (tab ((children v)[0]'hpos)).cast hlev) ∧
          (∀ (j : ℕ) (hj : j + 1 < (children v).length)
              (hlev : (S.td.level ((children v)[j + 1]'hj) : ℕ) = (S.td.level v : ℕ) + 1),
            CheckMergeChildrenDP (planarLocalAncInfo M (fun i ↦ (S.ancAtChild v i).1))
              (pref v ⟨j, by omega⟩) ((tab ((children v)[j + 1]'hj)).cast hlev)
              (pref v ⟨j + 1, hj⟩)) ∧
          (∀ hpos : 0 < (children v).length,
            CheckMergeParentDP (pref v ⟨(children v).length - 1, Nat.sub_lt hpos (by omega)⟩)
              (tab v)) := by
    intro k
    induction k with
    | zero =>
      exact ⟨fun _ ↦ ⟨fun _ ↦ [], 10⟩, fun _ _ ↦ ⟨fun _ ↦ [], 10⟩, fun _ hlt ↦ by omega⟩
    | succ k ih =>
      obtain ⟨tab0, pref0, h0⟩ := ih
      have hnode : ∀ v : H_verts, h - (S.td.level v : ℕ) = k →
          ∃ (Tv : DPTable (V ⊕ Face M) (S.td.level v))
            (Pv : Fin (children v).length → DPTable (V ⊕ Face M) ((S.td.level v : ℕ) + 1)),
            IsValidDPTable M (fun i ↦ (S.ancAt v i).1) (Subtype.val '' S.descSet v) Tv ∧
            (children v = [] →
              CheckLeafDP (planarLocalAncInfo M (fun i ↦ (S.ancAtChild v i).1)) v.1 Tv) ∧
            (∀ (hpos : 0 < (children v).length)
                (hlev : (S.td.level ((children v)[0]'hpos) : ℕ) = (S.td.level v : ℕ) + 1),
              Pv ⟨0, hpos⟩ = (tab0 ((children v)[0]'hpos)).cast hlev) ∧
            (∀ (j : ℕ) (hj : j + 1 < (children v).length)
                (hlev : (S.td.level ((children v)[j + 1]'hj) : ℕ) = (S.td.level v : ℕ) + 1),
              CheckMergeChildrenDP (planarLocalAncInfo M (fun i ↦ (S.ancAtChild v i).1))
                (Pv ⟨j, by omega⟩) ((tab0 ((children v)[j + 1]'hj)).cast hlev)
                (Pv ⟨j + 1, hj⟩)) ∧
            (∀ hpos : 0 < (children v).length,
              CheckMergeParentDP (Pv ⟨(children v).length - 1, Nat.sub_lt hpos (by omega)⟩)
                Tv) := by
        intro v hvk
        by_cases hnil : children v = []
        · obtain ⟨⟨Tv, hchk⟩, hsound⟩ := lem_dp_base h3 S v
          have hdesc : Subtype.val '' S.descSet v = {v.1} := by
            rw [descSet_eq_singleton_of_children_nil hch_mem hnil, Set.image_singleton]
          refine ⟨Tv, fun j ↦ (by rw [hnil] at j; exact Fin.elim0 j), hdesc ▸ hsound Tv hchk,
            fun _ ↦ hchk, fun hpos ↦ by simp [hnil] at hpos,
            fun _ hj ↦ by simp [hnil] at hj, fun hpos ↦ by simp [hnil] at hpos⟩
        · have hpos : 0 < (children v).length := List.length_pos_iff.mpr hnil
          have hpar : ∀ u ∈ children v, S.td.parent u = some v := fun u hu ↦ (hch_mem v u).mp hu
          have hchild_valid : ∀ (j : ℕ) (hj : j < (children v).length)
              (hlev : (S.td.level ((children v)[j]'hj) : ℕ) = (S.td.level v : ℕ) + 1),
              IsValidDPTable M (fun i ↦ (S.ancAtChild v i).1)
                (Subtype.val '' S.descSet ((children v)[j]'hj))
                ((tab0 ((children v)[j]'hj)).cast hlev) := by
            intro j hj hlev
            have hc_lt : h - (S.td.level ((children v)[j]'hj) : ℕ) < k := by
              have := (S.td.level ((children v)[j]'hj)).2; omega
            have hvc := (h0 _ hc_lt).1
            refine isValidDPTable_cast hlev (fun i ↦ ?_) hvc
            have hch_eq := S.ancAt_child_eq (hpar _ (List.getElem_mem hj)) i
            have h1 : S.ancAtChild v (Fin.cast hlev i) = S.ancAt ((children v)[j]'hj) i := by
              rw [hch_eq, SpanningTD.ancAtChild_eq]; rfl
            exact congrArg Subtype.val h1
          -- Build prefix tables by inner induction on `m < (children v).length`.
          have hpref_ex : ∀ (m : ℕ) (hm : m < (children v).length),
              ∃ (Pm : Fin (m + 1) → DPTable (V ⊕ Face M) ((S.td.level v : ℕ) + 1)),
                (∀ hlev : (S.td.level ((children v)[0]'hpos) : ℕ) = (S.td.level v : ℕ) + 1,
                  Pm ⟨0, Nat.zero_lt_succ m⟩ = (tab0 ((children v)[0]'hpos)).cast hlev) ∧
                (∀ (j : ℕ) (hj : j + 1 ≤ m)
                    (hlev : (S.td.level ((children v)[j + 1]'(by omega)) : ℕ) =
                      (S.td.level v : ℕ) + 1),
                  CheckMergeChildrenDP (planarLocalAncInfo M (fun i ↦ (S.ancAtChild v i).1))
                    (Pm ⟨j, by omega⟩) ((tab0 ((children v)[j + 1]'(by omega))).cast hlev)
                    (Pm ⟨j + 1, by omega⟩)) ∧
                IsValidDPTable M (fun i ↦ (S.ancAtChild v i).1) (prefixDescSet S (children v) m)
                  (Pm ⟨m, Nat.lt_succ_self m⟩) := by
            intro m
            induction m with
            | zero =>
              intro _
              have hlev0 := S.level_child_eq (hpar _ (List.getElem_mem hpos))
              refine ⟨fun _ ↦ (tab0 ((children v)[0]'hpos)).cast hlev0,
                fun _ ↦ rfl, fun _ hj ↦ by omega, ?_⟩
              rw [prefixDescSet_zero S hpos]
              exact hchild_valid 0 hpos hlev0
            | succ m ihm =>
              intro hm
              obtain ⟨Pm, hz, hs, hv_m⟩ := ihm (by omega)
              have hlev_next := S.level_child_eq (hpar _ (List.getElem_mem hm))
              have hv_next := hchild_valid (m + 1) hm hlev_next
              have hdisj := prefixDescSet_disjoint_next S (hch_nd v) hpar hm
              obtain ⟨⟨Tnew, hchk_new⟩, hsound_new⟩ := lem_merge_children h3
                (prefixDescSet_disjoint_ancChild S hpar m)
                (image_val_disjoint_ancChild_desc S (hpar _ (List.getElem_mem hm)))
                hdisj.1 hdisj.2 hv_m hv_next
              let Pm1 : Fin (m + 2) → DPTable (V ⊕ Face M) ((S.td.level v : ℕ) + 1) := fun r ↦
                if hr : r.1 < m + 1 then Pm ⟨r.1, hr⟩ else Tnew
              refine ⟨Pm1, fun hlev ↦ ?_, fun j hj hlev ↦ ?_, ?_⟩
              · simpa [Pm1] using hz hlev
              · by_cases hjm : j + 1 ≤ m
                · simpa [Pm1, show j ≤ m by omega, show j < m by omega] using hs j hjm hlev
                · have hjeq : j = m := by omega
                  subst j
                  simpa [Pm1, show m < m + 1 by omega] using hchk_new
              · rw [prefixDescSet_succ S hm]
                simpa [Pm1] using hsound_new Tnew hchk_new
          obtain ⟨Plast, hz, hs, hv_last⟩ := hpref_ex ((children v).length - 1)
            (Nat.sub_lt hpos (by omega))
          have hlen_eq : (children v).length - 1 + 1 = (children v).length := by omega
          let Pv : Fin (children v).length → DPTable (V ⊕ Face M) ((S.td.level v : ℕ) + 1) :=
            fun r ↦ Plast ⟨r.1, by omega⟩
          have hv_ch : IsValidDPTable M
              (fun i : Fin ((S.td.level v : ℕ) + 1) ↦
                if hi : i.1 < (S.td.level v : ℕ) then (S.ancAt v ⟨i.1, hi⟩).1 else v.1)
              (prefixDescSet S (children v) ((children v).length - 1))
              (Pv ⟨(children v).length - 1, Nat.sub_lt hpos (by omega)⟩) := by
            have hanc_eq : (fun i : Fin ((S.td.level v : ℕ) + 1) ↦ (S.ancAtChild v i).1) =
                (fun i : Fin ((S.td.level v : ℕ) + 1) ↦
                  if hi : i.1 < (S.td.level v : ℕ) then (S.ancAt v ⟨i.1, hi⟩).1 else v.1) := by
              funext i; rw [SpanningTD.ancAtChild_eq]; split_ifs <;> rfl
            rw [← hanc_eq]
            exact hv_last
          have hv_not_pref : v.1 ∉ prefixDescSet S (children v) ((children v).length - 1) := by
            rw [prefixDescSet_last S hpos, Set.mem_iUnion₂]
            rintro ⟨u, hu, hvu⟩
            exact not_mem_child_desc S (hpar u hu) hvu
          obtain ⟨⟨Tv, hchk_p⟩, hsound_p⟩ := lem_merge_parent (not_mem_anc_self S v)
            hv_not_pref hv_ch
          have hdesc_eq : insert v.1 (prefixDescSet S (children v) ((children v).length - 1)) =
              Subtype.val '' S.descSet v := by
            rw [prefixDescSet_last S hpos, descSet_eq_insert_biUnion_children hch_mem v,
              Set.image_insert_eq, Set.image_iUnion₂]
          refine ⟨Tv, Pv, hdesc_eq ▸ hsound_p Tv hchk_p, fun hn ↦ (hnil hn).elim,
            fun _ hlev ↦ hz hlev, fun j hj hlev ↦ hs j (by omega) hlev, fun _ ↦ hchk_p⟩
      let tab1 : ∀ v : H_verts, DPTable (V ⊕ Face M) (S.td.level v) := fun v ↦
        if hv : h - (S.td.level v : ℕ) = k then (hnode v hv).choose else tab0 v
      let pref1 : ∀ v : H_verts, Fin (children v).length →
          DPTable (V ⊕ Face M) ((S.td.level v : ℕ) + 1) := fun v ↦
        if hv : h - (S.td.level v : ℕ) = k then (hnode v hv).choose_spec.choose else pref0 v
      have htab1_lt : ∀ w : H_verts, h - (S.td.level w : ℕ) < k → tab1 w = tab0 w :=
        fun w hw ↦ by dsimp only [tab1]; rw [dite_eq_right (by omega)]
      refine ⟨tab1, pref1, fun v hv ↦ ?_⟩
      by_cases hvk : h - (S.td.level v : ℕ) = k
      · have hsp := (hnode v hvk).choose_spec.choose_spec
        have htv : tab1 v = (hnode v hvk).choose := by dsimp only [tab1]; rw [dite_eq_left hvk]
        have hpv : pref1 v = (hnode v hvk).choose_spec.choose := by
          dsimp only [pref1]; rw [dite_eq_left hvk]
        rw [htv, hpv]
        refine ⟨hsp.1, hsp.2.1, fun hpos hlev ↦ ?_, fun j hj hlev ↦ ?_, hsp.2.2.2.2⟩
        · have hc_lt : h - (S.td.level ((children v)[0]'hpos) : ℕ) < k := by
            have := (S.td.level ((children v)[0]'hpos)).2; omega
          rw [htab1_lt _ hc_lt]; exact hsp.2.2.1 hpos hlev
        · have hc_lt : h - (S.td.level ((children v)[j + 1]'hj) : ℕ) < k := by
            have := (S.td.level ((children v)[j + 1]'hj)).2; omega
          rw [htab1_lt _ hc_lt]; exact hsp.2.2.2.1 j hj hlev
      · have hv_lt : h - (S.td.level v : ℕ) < k := by omega
        have hsp := h0 v hv_lt
        have htv : tab1 v = tab0 v := by dsimp only [tab1]; rw [dite_eq_right hvk]
        have hpv : pref1 v = pref0 v := by dsimp only [pref1]; rw [dite_eq_right hvk]
        rw [htv, hpv]
        refine ⟨hsp.1, hsp.2.1, fun hpos hlev ↦ ?_, fun j hj hlev ↦ ?_, hsp.2.2.2.2⟩
        · have hc_lt : h - (S.td.level ((children v)[0]'hpos) : ℕ) < k := by
            have := (S.td.level ((children v)[0]'hpos)).2; omega
          rw [htab1_lt _ hc_lt]; exact hsp.2.2.1 hpos hlev
        · have hc_lt : h - (S.td.level ((children v)[j + 1]'hj) : ℕ) < k := by
            have := (S.td.level ((children v)[j + 1]'hj)).2; omega
          rw [htab1_lt _ hc_lt]; exact hsp.2.2.2.1 j hj hlev
  obtain ⟨tab, pref, hall⟩ := hbuild (h + 1)
  have hlt_all : ∀ v : H_verts, h - (S.td.level v : ℕ) < h + 1 := fun v ↦ by omega
  refine ⟨⟨fun v ↦ (tab v).map nodeId, fun v j ↦ (pref v j).map nodeId, fun v hnil ↦ ?_,
    fun v hpos hlev ↦ ?_, fun v j hj hlev ↦ ?_, fun v hpos ↦ ?_⟩⟩
  · exact checkLeafDP_map hnode_inj (fun x ↦ by simpa [planarLocalAncInfo_isVert] using hvert x)
      ((hall v (hlt_all v)).2.1 hnil)
  · rw [(hall v (hlt_all v)).2.2.1 hpos hlev, DPTable.cast_map]
  · rw [DPTable.cast_map]
    exact checkMergeChildrenDP_map hnode_inj
      (fun x ↦ by simpa [planarLocalAncInfo_isVert] using hvert x)
      ((hall v (hlt_all v)).2.2.2.1 j hj hlev)
  · exact checkMergeParentDP_map hnode_inj ((hall v (hlt_all v)).2.2.2.2 hpos)

/-- **Soundness of `VerifiedDPForest`**: for ANY `F : VerifiedDPForest S nodeId isVertα children`
over an injective node-ID encoding `nodeId`, the root value `(F.tab S.root).ell` equals `10` capped
minimum length of a `G`-chordless non-`G`-facial cycle inside `H_verts`. -/
theorem verifiedDPForest_sound {V : Type*} [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) {M : PlanarMap G}
    {H_verts : Set (V ⊕ Face M)} {h : ℕ}
    (S : SpanningTD ((augRadialGraph M).induce H_verts) h)
    {α : Type*} [DecidableEq α]
    {nodeId : V ⊕ Face M → α} (hnode_inj : Function.Injective nodeId)
    {isVertα : α → Bool} (hvert : ∀ x, isVertα (nodeId x) = x.isLeft)
    {children : H_verts → List H_verts}
    (hch_nd : ∀ v, (children v).Nodup)
    (hch_mem : ∀ v u, u ∈ children v ↔ S.td.parent u = some v)
    (F : VerifiedDPForest S nodeId isVertα children) :
    (F.tab S.root).ell ≤ 10 ∧
    ((F.tab S.root).ell < 10 →
      ∃ C : List (V ⊕ Face M), (∀ x ∈ C, x ∈ H_verts) ∧
        IsGChordlessCycle M C ∧ ¬ IsGFacialCycle M C ∧ C.length = (F.tab S.root).ell) ∧
    (∀ C : List (V ⊕ Face M), (∀ x ∈ C, x ∈ H_verts) →
      IsGChordlessCycle M C → ¬ IsGFacialCycle M C →
      (F.tab S.root).ell ≤ min 10 C.length) := by
  classical
  have hind : ∀ k : ℕ, ∀ v : H_verts, h - (S.td.level v : ℕ) < k →
      ∃ Tα : DPTable (V ⊕ Face M) (S.td.level v),
        F.tab v = Tα.map nodeId ∧
        IsValidDPTable M (fun i ↦ (S.ancAt v i).1) (Subtype.val '' S.descSet v) Tα := by
    intro k
    induction k with
    | zero => intro _ hlt; omega
    | succ k ih =>
      intro v hv
      by_cases hnil : children v = []
      · obtain ⟨Tα, hmap, hchk⟩ := checkLeafDP_pullback hnode_inj
          (fun x ↦ by simpa [planarLocalAncInfo_isVert] using hvert x) (F.leaf_check v hnil)
        have hdesc : Subtype.val '' S.descSet v = {v.1} := by
          rw [descSet_eq_singleton_of_children_nil hch_mem hnil, Set.image_singleton]
        exact ⟨Tα, hmap, hdesc ▸ (lem_dp_base h3 S v).2 Tα hchk⟩
      · have hpos : 0 < (children v).length := List.length_pos_iff.mpr hnil
        have hpar : ∀ u ∈ children v, S.td.parent u = some v := fun u hu ↦ (hch_mem v u).mp hu
        have hchild_pull : ∀ (j : ℕ) (hj : j < (children v).length)
            (hlev : (S.td.level ((children v)[j]'hj) : ℕ) = (S.td.level v : ℕ) + 1),
            ∃ Tc : DPTable (V ⊕ Face M) ((S.td.level v : ℕ) + 1),
              (F.tab ((children v)[j]'hj)).cast hlev = Tc.map nodeId ∧
              IsValidDPTable M (fun i ↦ (S.ancAtChild v i).1)
                (Subtype.val '' S.descSet ((children v)[j]'hj)) Tc := by
          intro j hj hlev
          have hc_lt : h - (S.td.level ((children v)[j]'hj) : ℕ) < k := by
            have := (S.td.level ((children v)[j]'hj)).2; omega
          obtain ⟨Tc0, hmap0, hval0⟩ := ih ((children v)[j]'hj) hc_lt
          refine ⟨Tc0.cast hlev, by rw [hmap0, DPTable.cast_map],
            isValidDPTable_cast hlev (fun i ↦ ?_) hval0⟩
          have hch_eq := S.ancAt_child_eq (hpar _ (List.getElem_mem hj)) i
          have h1 : S.ancAtChild v (Fin.cast hlev i) = S.ancAt ((children v)[j]'hj) i := by
            rw [hch_eq, SpanningTD.ancAtChild_eq]; rfl
          exact congrArg Subtype.val h1
        have hpref_pull : ∀ (m : ℕ) (hm : m < (children v).length),
            ∃ Pm : DPTable (V ⊕ Face M) ((S.td.level v : ℕ) + 1),
              F.pref v ⟨m, hm⟩ = Pm.map nodeId ∧
              IsValidDPTable M (fun i ↦ (S.ancAtChild v i).1)
                (prefixDescSet S (children v) m) Pm := by
          intro m
          induction m with
          | zero =>
            intro hm
            have hlev0 := S.level_child_eq (hpar _ (List.getElem_mem hm))
            obtain ⟨Tc, hmapc, hvalc⟩ := hchild_pull 0 hm hlev0
            refine ⟨Tc, (F.pref_zero v hm hlev0).trans hmapc, ?_⟩
            rwa [prefixDescSet_zero S hm]
          | succ m ihm =>
            intro hm
            obtain ⟨Pm, hmapm, hvalm⟩ := ihm (by omega)
            have hlev_next := S.level_child_eq (hpar _ (List.getElem_mem hm))
            obtain ⟨Tc, hmapc, hvalc⟩ := hchild_pull (m + 1) hm hlev_next
            have hchkβ := F.pref_succ v m hm hlev_next
            rw [hmapm, hmapc] at hchkβ
            obtain ⟨Pnext, hmapn, hchkn⟩ := checkMergeChildrenDP_pullback hnode_inj
              (fun x ↦ by simpa [planarLocalAncInfo_isVert] using hvert x) hchkβ
            have hdisj := prefixDescSet_disjoint_next S (hch_nd v) hpar hm
            refine ⟨Pnext, hmapn, ?_⟩
            rw [prefixDescSet_succ S hm]
            exact (lem_merge_children h3
              (prefixDescSet_disjoint_ancChild S hpar m)
              (image_val_disjoint_ancChild_desc S (hpar _ (List.getElem_mem hm)))
              hdisj.1 hdisj.2 hvalm hvalc).2 Pnext hchkn
        obtain ⟨Plast, hmapl, hvall⟩ := hpref_pull ((children v).length - 1)
          (Nat.sub_lt hpos (by omega))
        have hchk_p := F.parent_check v hpos
        rw [hmapl] at hchk_p
        obtain ⟨Tα, hmapα, hchkα⟩ := checkMergeParentDP_pullback hnode_inj hchk_p
        have hv_ch : IsValidDPTable M
            (fun i : Fin ((S.td.level v : ℕ) + 1) ↦
              if hi : i.1 < (S.td.level v : ℕ) then (S.ancAt v ⟨i.1, hi⟩).1 else v.1)
            (prefixDescSet S (children v) ((children v).length - 1)) Plast := by
          have hanc_eq : (fun i : Fin ((S.td.level v : ℕ) + 1) ↦ (S.ancAtChild v i).1) =
              (fun i : Fin ((S.td.level v : ℕ) + 1) ↦
                if hi : i.1 < (S.td.level v : ℕ) then (S.ancAt v ⟨i.1, hi⟩).1 else v.1) := by
            funext i; rw [SpanningTD.ancAtChild_eq]; split_ifs <;> rfl
          rwa [← hanc_eq]
        have hv_not_pref : v.1 ∉ prefixDescSet S (children v) ((children v).length - 1) := by
          rw [prefixDescSet_last S hpos, Set.mem_iUnion₂]
          rintro ⟨u, hu, hvu⟩
          exact not_mem_child_desc S (hpar u hu) hvu
        have hdesc_eq : insert v.1 (prefixDescSet S (children v) ((children v).length - 1)) =
            Subtype.val '' S.descSet v := by
          rw [prefixDescSet_last S hpos, descSet_eq_insert_biUnion_children hch_mem v,
            Set.image_insert_eq, Set.image_iUnion₂]
        exact ⟨Tα, hmapα, hdesc_eq ▸ (lem_merge_parent (not_mem_anc_self S v)
          hv_not_pref hv_ch).2 Tα hchkα⟩
  obtain ⟨Troot, hmap_r, hval_r⟩ := hind (h + 1) S.root (by omega)
  have hell_eq : (F.tab S.root).ell = Troot.ell := by rw [hmap_r, DPTable.map_ell]
  have hdom : Set.range (fun i : Fin (S.td.level S.root) ↦ (S.ancAt S.root i).1) ∪
      Subtype.val '' S.descSet S.root = H_verts := by
    ext x
    simp only [Set.mem_union, Set.mem_range, S.descSet_root, Set.mem_image, Set.mem_univ,
      true_and]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨y, rfl⟩)
      · exact (S.ancAt S.root i).2
      · exact y.2
    · intro hx; exact Or.inr ⟨⟨x, hx⟩, rfl⟩
  rw [hell_eq]
  refine ⟨hval_r.ell_le, fun hlt ↦ ?_, fun C hCsub hCch hCnf ↦ ?_⟩
  · obtain ⟨C, hCsub, hCch, hCnf, hClen⟩ := hval_r.ell_sound hlt
    exact ⟨C, fun x hx ↦ hdom ▸ hCsub x hx, hCch, hCnf, hClen⟩
  · exact hval_r.ell_complete C (fun x hx ↦ hdom.symm ▸ hCsub x hx) hCch hCnf

/-! ### 4. 4-Color Bad `4`-Cycle DP Forest (`VerifiedFourCycleForest`) -/

/-- A locally verified `4`-cycle DP forest over node-ID carrier `α` on a spanning-tree treedepth
decomposition `S` with per-node child orderings `children`. -/
structure VerifiedFourCycleForest {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {H_verts : Set (V ⊕ Face M)} {h : ℕ}
    (S : SpanningTD ((augRadialGraph M).induce H_verts) h)
    {α : Type*} [DecidableEq α]
    (nodeId : V ⊕ Face M → α) (isVertα : α → Bool)
    (children : H_verts → List H_verts) where
  /-- Constant-size `FourCycleTable` stored at each node `v ∈ H_verts`. -/
  tab : ∀ v : H_verts, FourCycleTable (S.td.level v)
  /-- Prefix child-merge tables along `children v` (at boundary size `level v + 1`). -/
  pref : ∀ v : H_verts, Fin (children v).length → FourCycleTable ((S.td.level v : ℕ) + 1)
  /-- Leaf base-case equation whenever `v` has no children. -/
  leaf_check : ∀ v : H_verts, children v = [] →
    tab v = mkLeafFourCycleTable
      ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild v i).1)).map nodeId isVertα)
  /-- First prefix table equals the first child's table (cast to `level v + 1`). -/
  pref_zero : ∀ (v : H_verts) (hpos : 0 < (children v).length),
    ∀ hlev : (S.td.level ((children v)[0]'hpos) : ℕ) = (S.td.level v : ℕ) + 1,
      pref v ⟨0, hpos⟩ = (tab ((children v)[0]'hpos)).cast hlev
  /-- Each subsequent prefix table merges the previous prefix with the next child. -/
  pref_succ : ∀ (v : H_verts) (j : ℕ) (hj : j + 1 < (children v).length),
    ∀ hlev : (S.td.level ((children v)[j + 1]'hj) : ℕ) = (S.td.level v : ℕ) + 1,
      pref v ⟨j + 1, hj⟩ =
        mergeChildrenFourCycleTable (pref v ⟨j, by omega⟩)
          ((tab ((children v)[j + 1]'hj)).cast hlev)
  /-- Internal-node parent promotion from the final child prefix table to `tab v`. -/
  parent_check : ∀ (v : H_verts) (hpos : 0 < (children v).length),
    tab v = mergeParentFourCycleTable
      ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild v i).1)).map nodeId isVertα)
      (pref v ⟨(children v).length - 1, Nat.sub_lt hpos (by omega)⟩)

/-- **Completeness of `VerifiedFourCycleForest`**: every `SpanningTD` admits a
`VerifiedFourCycleForest`. -/
theorem exists_verifiedFourCycleForest {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {H_verts : Set (V ⊕ Face M)} {h : ℕ}
    (S : SpanningTD ((augRadialGraph M).induce H_verts) h)
    {α : Type*} [DecidableEq α]
    (nodeId : V ⊕ Face M → α) (isVertα : α → Bool)
    (children : H_verts → List H_verts) :
    Nonempty (VerifiedFourCycleForest S nodeId isVertα children) := by
  classical
  have hbuild : ∀ k : ℕ,
      ∃ (tab : ∀ v : H_verts, FourCycleTable (S.td.level v))
        (pref : ∀ v : H_verts, Fin (children v).length →
          FourCycleTable ((S.td.level v : ℕ) + 1)),
        ∀ v : H_verts, h - (S.td.level v : ℕ) < k →
          (children v = [] →
            tab v = mkLeafFourCycleTable
              ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild v i).1)).map nodeId isVertα)) ∧
          (∀ (hpos : 0 < (children v).length)
              (hlev : (S.td.level ((children v)[0]'hpos) : ℕ) = (S.td.level v : ℕ) + 1),
            pref v ⟨0, hpos⟩ = (tab ((children v)[0]'hpos)).cast hlev) ∧
          (∀ (j : ℕ) (hj : j + 1 < (children v).length)
              (hlev : (S.td.level ((children v)[j + 1]'hj) : ℕ) = (S.td.level v : ℕ) + 1),
            pref v ⟨j + 1, hj⟩ =
              mergeChildrenFourCycleTable (pref v ⟨j, by omega⟩)
                ((tab ((children v)[j + 1]'hj)).cast hlev)) ∧
          (∀ hpos : 0 < (children v).length,
            tab v = mergeParentFourCycleTable
              ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild v i).1)).map nodeId isVertα)
              (pref v ⟨(children v).length - 1, Nat.sub_lt hpos (by omega)⟩)) := by
    intro k
    induction k with
    | zero =>
      exact ⟨fun _ ↦ ⟨false, fun _ _ ↦ false, fun _ _ ↦ false, fun _ _ ↦ false⟩,
        fun _ _ ↦ ⟨false, fun _ _ ↦ false, fun _ _ ↦ false, fun _ _ ↦ false⟩,
        fun _ hlt ↦ by omega⟩
    | succ k ih =>
      obtain ⟨tab0, pref0, h0⟩ := ih
      have hnode : ∀ v : H_verts, h - (S.td.level v : ℕ) = k →
          ∃ (Tv : FourCycleTable (S.td.level v))
            (Pv : Fin (children v).length → FourCycleTable ((S.td.level v : ℕ) + 1)),
            (children v = [] →
              Tv = mkLeafFourCycleTable
                ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild v i).1)).map nodeId isVertα)) ∧
            (∀ (hpos : 0 < (children v).length)
                (hlev : (S.td.level ((children v)[0]'hpos) : ℕ) = (S.td.level v : ℕ) + 1),
              Pv ⟨0, hpos⟩ = (tab0 ((children v)[0]'hpos)).cast hlev) ∧
            (∀ (j : ℕ) (hj : j + 1 < (children v).length)
                (hlev : (S.td.level ((children v)[j + 1]'hj) : ℕ) = (S.td.level v : ℕ) + 1),
              Pv ⟨j + 1, hj⟩ =
                mergeChildrenFourCycleTable (Pv ⟨j, by omega⟩)
                  ((tab0 ((children v)[j + 1]'hj)).cast hlev)) ∧
            (∀ hpos : 0 < (children v).length,
              Tv = mergeParentFourCycleTable
                ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild v i).1)).map nodeId isVertα)
                (Pv ⟨(children v).length - 1, Nat.sub_lt hpos (by omega)⟩)) := by
        intro v _
        by_cases hnil : children v = []
        · exact ⟨mkLeafFourCycleTable
            ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild v i).1)).map nodeId isVertα),
            fun j ↦ (by rw [hnil] at j; exact Fin.elim0 j),
            fun _ ↦ rfl, fun hpos ↦ by simp [hnil] at hpos,
            fun _ hj ↦ by simp [hnil] at hj, fun hpos ↦ by simp [hnil] at hpos⟩
        · have hpos : 0 < (children v).length := List.length_pos_iff.mpr hnil
          have hpref_ex : ∀ (m : ℕ) (hm : m < (children v).length),
              ∃ Pv : Fin (m + 1) → FourCycleTable ((S.td.level v : ℕ) + 1),
                (∀ hlev : (S.td.level ((children v)[0]'hpos) : ℕ) = (S.td.level v : ℕ) + 1,
                  Pv ⟨0, Nat.zero_lt_succ m⟩ = (tab0 ((children v)[0]'hpos)).cast hlev) ∧
                (∀ (j : ℕ) (hj : j + 1 ≤ m)
                    (hlev : (S.td.level ((children v)[j + 1]'(by omega)) : ℕ) =
                      (S.td.level v : ℕ) + 1),
                  Pv ⟨j + 1, by omega⟩ =
                    mergeChildrenFourCycleTable (Pv ⟨j, by omega⟩)
                      ((tab0 ((children v)[j + 1]'(by omega))).cast hlev)) := by
            intro m
            induction m with
            | zero =>
              intro _
              by_cases hlev0 : (S.td.level ((children v)[0]'hpos) : ℕ) = (S.td.level v : ℕ) + 1
              · exact ⟨fun _ ↦ (tab0 ((children v)[0]'hpos)).cast hlev0,
                  fun _ ↦ rfl, fun _ hj ↦ by omega⟩
              · exact ⟨fun _ ↦ ⟨false, fun _ _ ↦ false, fun _ _ ↦ false, fun _ _ ↦ false⟩,
                  fun h ↦ (hlev0 h).elim, fun _ hj ↦ by omega⟩
            | succ m ihm =>
              intro hm
              obtain ⟨Pm, hz, hs⟩ := ihm (by omega)
              let Tnext : FourCycleTable ((S.td.level v : ℕ) + 1) :=
                if hlev : (S.td.level ((children v)[m + 1]'hm) : ℕ) = (S.td.level v : ℕ) + 1 then
                  mergeChildrenFourCycleTable (Pm ⟨m, Nat.lt_succ_self m⟩)
                    ((tab0 ((children v)[m + 1]'hm)).cast hlev)
                else Pm ⟨m, Nat.lt_succ_self m⟩
              let Pm1 : Fin (m + 2) → FourCycleTable ((S.td.level v : ℕ) + 1) := fun r ↦
                if hr : r.1 < m + 1 then Pm ⟨r.1, hr⟩ else Tnext
              refine ⟨Pm1, fun hlev ↦ by simpa [Pm1] using hz hlev, fun j hj hlev ↦ ?_⟩
              by_cases hjm : j + 1 ≤ m
              · simpa [Pm1, show j ≤ m by omega, show j < m by omega] using hs j hjm hlev
              · have hjeq : j = m := by omega
                subst j
                simp [Pm1, Tnext, hlev]
          obtain ⟨Plast, hz, hs⟩ := hpref_ex ((children v).length - 1) (Nat.sub_lt hpos (by omega))
          let Pv : Fin (children v).length → FourCycleTable ((S.td.level v : ℕ) + 1) :=
            fun r ↦ Plast ⟨r.1, by omega⟩
          exact ⟨mergeParentFourCycleTable
            ((planarLocalAncInfo M (fun i ↦ (S.ancAtChild v i).1)).map nodeId isVertα)
            (Pv ⟨(children v).length - 1, Nat.sub_lt hpos (by omega)⟩),
            Pv, fun hn ↦ (hnil hn).elim, fun _ hlev ↦ hz hlev,
            fun j hj hlev ↦ hs j (by omega) hlev, fun _ ↦ rfl⟩
      let tab1 : ∀ v : H_verts, FourCycleTable (S.td.level v) := fun v ↦
        if hv : h - (S.td.level v : ℕ) = k then (hnode v hv).choose else tab0 v
      let pref1 : ∀ v : H_verts, Fin (children v).length →
          FourCycleTable ((S.td.level v : ℕ) + 1) := fun v ↦
        if hv : h - (S.td.level v : ℕ) = k then (hnode v hv).choose_spec.choose else pref0 v
      have htab1_lt : ∀ w : H_verts, h - (S.td.level w : ℕ) < k → tab1 w = tab0 w :=
        fun w hw ↦ by dsimp only [tab1]; rw [dite_eq_right (by omega)]
      refine ⟨tab1, pref1, fun v hv ↦ ?_⟩
      by_cases hvk : h - (S.td.level v : ℕ) = k
      · have hsp := (hnode v hvk).choose_spec.choose_spec
        have htv : tab1 v = (hnode v hvk).choose := by dsimp only [tab1]; rw [dite_eq_left hvk]
        have hpv : pref1 v = (hnode v hvk).choose_spec.choose := by
          dsimp only [pref1]; rw [dite_eq_left hvk]
        rw [htv, hpv]
        refine ⟨hsp.1, fun hpos hlev ↦ ?_, fun j hj hlev ↦ ?_, hsp.2.2.2⟩
        · have hc_lt : h - (S.td.level ((children v)[0]'hpos) : ℕ) < k := by
            have := (S.td.level ((children v)[0]'hpos)).2; omega
          rw [htab1_lt _ hc_lt]; exact hsp.2.1 hpos hlev
        · have hc_lt : h - (S.td.level ((children v)[j + 1]'hj) : ℕ) < k := by
            have := (S.td.level ((children v)[j + 1]'hj)).2; omega
          rw [htab1_lt _ hc_lt]; exact hsp.2.2.1 j hj hlev
      · have hv_lt : h - (S.td.level v : ℕ) < k := by omega
        have hsp := h0 v hv_lt
        have htv : tab1 v = tab0 v := by dsimp only [tab1]; rw [dite_eq_right hvk]
        have hpv : pref1 v = pref0 v := by dsimp only [pref1]; rw [dite_eq_right hvk]
        rw [htv, hpv]
        refine ⟨hsp.1, fun hpos hlev ↦ ?_, fun j hj hlev ↦ ?_, hsp.2.2.2⟩
        · have hc_lt : h - (S.td.level ((children v)[0]'hpos) : ℕ) < k := by
            have := (S.td.level ((children v)[0]'hpos)).2; omega
          rw [htab1_lt _ hc_lt]; exact hsp.2.1 hpos hlev
        · have hc_lt : h - (S.td.level ((children v)[j + 1]'hj) : ℕ) < k := by
            have := (S.td.level ((children v)[j + 1]'hj)).2; omega
          rw [htab1_lt _ hc_lt]; exact hsp.2.2.1 j hj hlev
  obtain ⟨tab, pref, hall⟩ := hbuild (h + 1)
  have hlt_all : ∀ v : H_verts, h - (S.td.level v : ℕ) < h + 1 := fun v ↦ by omega
  exact ⟨⟨tab, pref, fun v ↦ (hall v (hlt_all v)).1, fun v ↦ (hall v (hlt_all v)).2.1,
    fun v ↦ (hall v (hlt_all v)).2.2.1, fun v ↦ (hall v (hlt_all v)).2.2.2⟩⟩

/-- **Soundness of `VerifiedFourCycleForest`**: `(F.tab S.root).hasBad4 = true` if and only if
`H_verts` contains a bad `4`-cycle `(a, f, b, g)`. -/
theorem verifiedFourCycleForest_sound {V : Type*} {G : SimpleGraph V} {M : PlanarMap G}
    {H_verts : Set (V ⊕ Face M)} {h : ℕ}
    (S : SpanningTD ((augRadialGraph M).induce H_verts) h)
    {α : Type*} [DecidableEq α]
    {nodeId : V ⊕ Face M → α} (hnode_inj : Function.Injective nodeId)
    {isVertα : α → Bool} (hvert : ∀ x, isVertα (nodeId x) = x.isLeft)
    {children : H_verts → List H_verts}
    (hch_nd : ∀ v, (children v).Nodup)
    (hch_mem : ∀ v u, u ∈ children v ↔ S.td.parent u = some v)
    (F : VerifiedFourCycleForest S nodeId isVertα children) :
    (F.tab S.root).hasBad4 = true ↔
      ∃ (a b : V) (f g : Face M), IsBadFourCycle M a b f g ∧
        .inl a ∈ H_verts ∧ .inl b ∈ H_verts ∧ .inr f ∈ H_verts ∧ .inr g ∈ H_verts := by
  classical
  have hind : ∀ k : ℕ, ∀ v : H_verts, h - (S.td.level v : ℕ) < k →
      IsValidFourCycleTable M (fun i ↦ (S.ancAt v i).1) (Subtype.val '' S.descSet v)
        (F.tab v) := by
    intro k
    induction k with
    | zero => intro _ hlt; omega
    | succ k ih =>
      intro v hv
      have hanc_eq : (fun i : Fin ((S.td.level v : ℕ) + 1) ↦ (S.ancAtChild v i).1) =
          (fun i : Fin ((S.td.level v : ℕ) + 1) ↦
            if hi : i.1 < (S.td.level v : ℕ) then (S.ancAt v ⟨i.1, hi⟩).1 else v.1) := by
        funext i; rw [SpanningTD.ancAtChild_eq]; split_ifs <;> rfl
      by_cases hnil : children v = []
      · have hdesc : Subtype.val '' S.descSet v = {v.1} := by
          rw [descSet_eq_singleton_of_children_nil hch_mem hnil, Set.image_singleton]
        rw [F.leaf_check v hnil, mkLeafFourCycleTable_map hnode_inj
          (fun x ↦ by simpa [planarLocalAncInfo_isVert] using hvert x), hdesc, hanc_eq]
        have hinj : Function.Injective (fun i : Fin ((S.td.level v : ℕ) + 1) ↦
            if hi : i.1 < (S.td.level v : ℕ) then (S.ancAt v ⟨i.1, hi⟩).1 else v.1) := by
          rw [← hanc_eq]
          exact fun i j hij ↦ S.ancAtChild_injective v (Subtype.ext hij)
        exact isValidFourCycleTable_mkLeaf hinj
      · have hpos : 0 < (children v).length := List.length_pos_iff.mpr hnil
        have hpar : ∀ u ∈ children v, S.td.parent u = some v := fun u hu ↦ (hch_mem v u).mp hu
        have hchild_val : ∀ (j : ℕ) (hj : j < (children v).length)
            (hlev : (S.td.level ((children v)[j]'hj) : ℕ) = (S.td.level v : ℕ) + 1),
            IsValidFourCycleTable M (fun i ↦ (S.ancAtChild v i).1)
              (Subtype.val '' S.descSet ((children v)[j]'hj))
              ((F.tab ((children v)[j]'hj)).cast hlev) := by
          intro j hj hlev
          have hc_lt : h - (S.td.level ((children v)[j]'hj) : ℕ) < k := by
            have := (S.td.level ((children v)[j]'hj)).2; omega
          refine isValidFourCycleTable_cast hlev (fun i ↦ ?_) (ih _ hc_lt)
          have hch_eq := S.ancAt_child_eq (hpar _ (List.getElem_mem hj)) i
          have h1 : S.ancAtChild v (Fin.cast hlev i) = S.ancAt ((children v)[j]'hj) i := by
            rw [hch_eq, SpanningTD.ancAtChild_eq]; rfl
          exact congrArg Subtype.val h1
        have hpref_val : ∀ (m : ℕ) (hm : m < (children v).length),
            IsValidFourCycleTable M (fun i ↦ (S.ancAtChild v i).1)
              (prefixDescSet S (children v) m) (F.pref v ⟨m, hm⟩) := by
          intro m
          induction m with
          | zero =>
            intro hm
            have hlev0 := S.level_child_eq (hpar _ (List.getElem_mem hm))
            rw [F.pref_zero v hm hlev0, prefixDescSet_zero S hm]
            exact hchild_val 0 hm hlev0
          | succ m ihm =>
            intro hm
            have hlev_next := S.level_child_eq (hpar _ (List.getElem_mem hm))
            have hdisj := prefixDescSet_disjoint_next S (hch_nd v) hpar hm
            rw [F.pref_succ v m hm hlev_next, prefixDescSet_succ S hm]
            exact isValidFourCycleTable_mergeChildren
              (fun i j hij ↦ S.ancAtChild_injective v (Subtype.ext hij))
              hdisj.1 hdisj.2 (ihm (by omega)) (hchild_val (m + 1) hm hlev_next)
        have hv_last := hpref_val ((children v).length - 1) (Nat.sub_lt hpos (by omega))
        rw [hanc_eq] at hv_last
        have hdesc_eq : insert v.1 (prefixDescSet S (children v) ((children v).length - 1)) =
            Subtype.val '' S.descSet v := by
          rw [prefixDescSet_last S hpos, descSet_eq_insert_biUnion_children hch_mem v,
            Set.image_insert_eq, Set.image_iUnion₂]
        rw [F.parent_check v hpos, mergeParentFourCycleTable_map hnode_inj
          (fun x ↦ by simpa [planarLocalAncInfo_isVert] using hvert x), hanc_eq, ← hdesc_eq]
        exact isValidFourCycleTable_mergeParent hv_last
  have hval := hind (h + 1) S.root (by omega)
  have hdom : Set.range (fun i : Fin (S.td.level S.root) ↦ (S.ancAt S.root i).1) ∪
      Subtype.val '' S.descSet S.root = H_verts := by
    ext x
    simp only [Set.mem_union, Set.mem_range, S.descSet_root, Set.mem_image, Set.mem_univ,
      true_and]
    constructor
    · rintro (⟨i, rfl⟩ | ⟨y, rfl⟩)
      · exact (S.ancAt S.root i).2
      · exact y.2
    · intro hx; exact Or.inr ⟨⟨x, hx⟩, rfl⟩
  simpa [hdom] using hval.hasBad4_iff

end TreeDP

end Papers.arxiv_2607_13677
