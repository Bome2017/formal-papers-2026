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
# Treedepth 4-Cycle Dynamic Programming for `3`-Vertex-Connectivity

This module formalizes a constant-size (`1 + 3 t²`-bit) treedepth DP that detects whether an
induced subgraph `H` of the augmented radial graph `R(G)` contains a bad `4`-cycle `(a, f, b, g)` —
i.e., two distinct vertices `a ≠ b` and two distinct faces `f ≠ g` with `a, b ∈ ∂f ∩ ∂g` that do
not share a common edge `s(a, b)` incident to both `f` and `g`.

By `isVertexConnected_three_iff_no_bad_fourCycle` (`RadialFaces.lean`), certifying the absence of
bad `4`-cycles across every `4`-color component of a `p = 4` low-treedepth coloring of `R(G)`
certifies `G.IsVertexConnected 3` unconditionally under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2607_13677

open SimpleGraph

section FourCycleDP

variable {V : Type*} {G : SimpleGraph V}

/-- Predicate that `(a, f, b, g)` is a bad `4`-cycle in `M` witnessing failure of
`3`-vertex-connectivity (`isVertexConnected_three_iff_no_bad_fourCycle`). -/
def IsBadFourCycle (M : PlanarMap G) (a b : V) (f g : Face M) : Prop :=
  a ≠ b ∧ f ≠ g ∧
  VertexIncidentFace M a f ∧ VertexIncidentFace M b f ∧
  VertexIncidentFace M a g ∧ VertexIncidentFace M b g ∧
  ¬ (EdgeIncidentFace M s(a, b) f ∧ EdgeIncidentFace M s(a, b) g)

/-- Semantic characterization of `IsBadFourCycle`. -/
theorem isBadFourCycle_iff {M : PlanarMap G} {a b : V} {f g : Face M} :
    IsBadFourCycle M a b f g ↔
      a ≠ b ∧ f ≠ g ∧
      VertexIncidentFace M a f ∧ VertexIncidentFace M b f ∧
      VertexIncidentFace M a g ∧ VertexIncidentFace M b g ∧
      ¬ (EdgeIncidentFace M s(a, b) f ∧ EdgeIncidentFace M s(a, b) g) :=
  Iff.rfl

/-- Constant-size (`1 + 3 t²` bits) DP table at boundary size `t` tracking bad `4`-cycles. -/
@[ext]
structure FourCycleTable (t : ℕ) where
  /-- Whether `range anc ∪ IntSet` contains a bad `4`-cycle. -/
  hasBad4 : Bool
  /-- For boundary vertices `anc i, anc j`, whether `IntSet` contains a face incident to both. -/
  vertPairFace : Fin t → Fin t → Bool
  /-- For boundary vertices `anc i, anc j`, whether `IntSet` contains a face incident to both
  that is NOT incident to an edge `s(anc i, anc j)`. -/
  vertPairNonEdgeFace : Fin t → Fin t → Bool
  /-- For boundary faces `anc i, anc j`, whether `IntSet` contains a vertex incident to both. -/
  facePairVert : Fin t → Fin t → Bool
deriving DecidableEq

/-- Semantic invariant of `FourCycleTable t` on boundary `anc : Fin t → V ⊕ Face M` and internal
region `IntSet : Set (V ⊕ Face M)`. -/
def IsValidFourCycleTable (M : PlanarMap G) {t : ℕ} (anc : Fin t → V ⊕ Face M)
    (IntSet : Set (V ⊕ Face M)) (T : FourCycleTable t) : Prop :=
  (T.hasBad4 = true ↔
    ∃ (a b : V) (f g : Face M), IsBadFourCycle M a b f g ∧
      .inl a ∈ Set.range anc ∪ IntSet ∧ .inl b ∈ Set.range anc ∪ IntSet ∧
      .inr f ∈ Set.range anc ∪ IntSet ∧ .inr g ∈ Set.range anc ∪ IntSet) ∧
  (∀ i j : Fin t, T.vertPairFace i j = true ↔
    ∃ (a b : V) (f : Face M), anc i = .inl a ∧ anc j = .inl b ∧ .inr f ∈ IntSet ∧
      VertexIncidentFace M a f ∧ VertexIncidentFace M b f) ∧
  (∀ i j : Fin t, T.vertPairNonEdgeFace i j = true ↔
    ∃ (a b : V) (f : Face M), anc i = .inl a ∧ anc j = .inl b ∧ .inr f ∈ IntSet ∧
      VertexIncidentFace M a f ∧ VertexIncidentFace M b f ∧ ¬ EdgeIncidentFace M s(a, b) f) ∧
  (∀ i j : Fin t, T.facePairVert i j = true ↔
    ∃ (f g : Face M) (u : V), anc i = .inr f ∧ anc j = .inr g ∧ .inl u ∈ IntSet ∧
      VertexIncidentFace M u f ∧ VertexIncidentFace M u g)

/-- Extract the `hasBad4` equivalence from `IsValidFourCycleTable`. -/
theorem IsValidFourCycleTable.hasBad4_iff {M : PlanarMap G} {t : ℕ}
    {anc : Fin t → V ⊕ Face M} {IntSet : Set (V ⊕ Face M)} {T : FourCycleTable t}
    (h : IsValidFourCycleTable M anc IntSet T) :
    T.hasBad4 = true ↔
      ∃ (a b : V) (f g : Face M), IsBadFourCycle M a b f g ∧
        .inl a ∈ Set.range anc ∪ IntSet ∧ .inl b ∈ Set.range anc ∪ IntSet ∧
        .inr f ∈ Set.range anc ∪ IntSet ∧ .inr g ∈ Set.range anc ∪ IntSet :=
  h.1

/-- Computable leaf `FourCycleTable t` from `infoV : LocalAncInfo α (t + 1)` (where `Fin.last t`
is the leaf `v`). -/
def mkLeafFourCycleTable {α : Type*} [DecidableEq α] {t : ℕ}
    (infoV : LocalAncInfo α (t + 1)) : FourCycleTable t where
  hasBad4 :=
    (List.finRange (t + 1)).any fun ia ↦
      (List.finRange (t + 1)).any fun ib ↦
        (List.finRange (t + 1)).any fun ifa ↦
          (List.finRange (t + 1)).any fun ig ↦
            decide (ia ≠ ib ∧ ifa ≠ ig) &&
            infoV.isVert (infoV.anc ia) && infoV.isVert (infoV.anc ib) &&
            !infoV.isVert (infoV.anc ifa) && !infoV.isVert (infoV.anc ig) &&
            infoV.adjRad ia ifa && infoV.adjRad ib ifa &&
            infoV.adjRad ia ig && infoV.adjRad ib ig &&
            !(infoV.adjG ia ib &&
              decide (infoV.anc ifa ∈ infoV.edgeFaces ia ib) &&
              decide (infoV.anc ig ∈ infoV.edgeFaces ia ib))
  vertPairFace := fun i j ↦
    !infoV.isVert (infoV.anc (Fin.last t)) &&
    infoV.adjRad i.castSucc (Fin.last t) &&
    infoV.adjRad j.castSucc (Fin.last t)
  vertPairNonEdgeFace := fun i j ↦
    !infoV.isVert (infoV.anc (Fin.last t)) &&
    infoV.adjRad i.castSucc (Fin.last t) &&
    infoV.adjRad j.castSucc (Fin.last t) &&
    !(infoV.adjG i.castSucc j.castSucc &&
      decide (infoV.anc (Fin.last t) ∈ infoV.edgeFaces i.castSucc j.castSucc))
  facePairVert := fun i j ↦
    infoV.isVert (infoV.anc (Fin.last t)) &&
    infoV.adjRad (Fin.last t) i.castSucc &&
    infoV.adjRad (Fin.last t) j.castSucc

/-- Computable child-merge `FourCycleTable t` combining two disjoint non-adjacent subtrees. -/
def mergeChildrenFourCycleTable {t : ℕ}
    (T₁ T₂ : FourCycleTable t) : FourCycleTable t where
  hasBad4 :=
    T₁.hasBad4 || T₂.hasBad4 ||
    ((List.finRange t).any fun i ↦
      (List.finRange t).any fun j ↦
        decide (i ≠ j) &&
        ((T₁.vertPairNonEdgeFace i j && T₂.vertPairFace i j) ||
         (T₁.vertPairFace i j && T₂.vertPairNonEdgeFace i j) ||
         (T₁.facePairVert i j && T₂.facePairVert i j)))
  vertPairFace := fun i j ↦ T₁.vertPairFace i j || T₂.vertPairFace i j
  vertPairNonEdgeFace := fun i j ↦ T₁.vertPairNonEdgeFace i j || T₂.vertPairNonEdgeFace i j
  facePairVert := fun i j ↦ T₁.facePairVert i j || T₂.facePairVert i j

/-- Computable parent-promotion `FourCycleTable t` moving `v = Fin.last t` from the child boundary
into `insert v Int_ch`. -/
def mergeParentFourCycleTable {α : Type*} [DecidableEq α] {t : ℕ}
    (infoV : LocalAncInfo α (t + 1)) (T_ch : FourCycleTable (t + 1)) : FourCycleTable t where
  hasBad4 := T_ch.hasBad4
  vertPairFace := fun i j ↦
    T_ch.vertPairFace i.castSucc j.castSucc ||
    (!infoV.isVert (infoV.anc (Fin.last t)) &&
      infoV.adjRad i.castSucc (Fin.last t) &&
      infoV.adjRad j.castSucc (Fin.last t))
  vertPairNonEdgeFace := fun i j ↦
    T_ch.vertPairNonEdgeFace i.castSucc j.castSucc ||
    (!infoV.isVert (infoV.anc (Fin.last t)) &&
      infoV.adjRad i.castSucc (Fin.last t) &&
      infoV.adjRad j.castSucc (Fin.last t) &&
      !(infoV.adjG i.castSucc j.castSucc &&
        decide (infoV.anc (Fin.last t) ∈ infoV.edgeFaces i.castSucc j.castSucc)))
  facePairVert := fun i j ↦
    T_ch.facePairVert i.castSucc j.castSucc ||
    (infoV.isVert (infoV.anc (Fin.last t)) &&
      infoV.adjRad (Fin.last t) i.castSucc &&
      infoV.adjRad (Fin.last t) j.castSucc)

/-- Transport a `LocalAncInfo α t` along an injection `f : α → β`. -/
def LocalAncInfo.map {α β : Type*} {t : ℕ} (f : α → β) (isVertβ : β → Bool)
    (info : LocalAncInfo α t) : LocalAncInfo β t where
  anc := fun i ↦ f (info.anc i)
  isVert := isVertβ
  adjRad := info.adjRad
  adjG := info.adjG
  edgeFaces := fun i j ↦ (info.edgeFaces i j).map f

/-- Ancestor projection of `LocalAncInfo.map`. -/
@[simp] theorem LocalAncInfo.map_anc {α β : Type*} {t : ℕ} (f : α → β) (isVertβ : β → Bool)
    (info : LocalAncInfo α t) (i : Fin t) : (info.map f isVertβ).anc i = f (info.anc i) := by rfl

/-- Vertex-flag projection of `LocalAncInfo.map`. -/
@[simp] theorem LocalAncInfo.map_isVert {α β : Type*} {t : ℕ} (f : α → β) (isVertβ : β → Bool)
    (info : LocalAncInfo α t) (x : β) : (info.map f isVertβ).isVert x = isVertβ x := by rfl

/-- Radial-adjacency projection of `LocalAncInfo.map`. -/
@[simp] theorem LocalAncInfo.map_adjRad {α β : Type*} {t : ℕ} (f : α → β) (isVertβ : β → Bool)
    (info : LocalAncInfo α t) (i j : Fin t) :
    (info.map f isVertβ).adjRad i j = info.adjRad i j := by rfl

/-- `G`-adjacency projection of `LocalAncInfo.map`. -/
@[simp] theorem LocalAncInfo.map_adjG {α β : Type*} {t : ℕ} (f : α → β) (isVertβ : β → Bool)
    (info : LocalAncInfo α t) (i j : Fin t) :
    (info.map f isVertβ).adjG i j = info.adjG i j := by rfl

/-- Edge-faces projection of `LocalAncInfo.map`. -/
@[simp] theorem LocalAncInfo.map_edgeFaces {α β : Type*} {t : ℕ} (f : α → β) (isVertβ : β → Bool)
    (info : LocalAncInfo α t) (i j : Fin t) :
    (info.map f isVertβ).edgeFaces i j = (info.edgeFaces i j).map f := by rfl

/-- `mkLeafFourCycleTable` is invariant under injective relabeling `LocalAncInfo.map`. -/
theorem mkLeafFourCycleTable_map {α β : Type*} [DecidableEq α] [DecidableEq β] {t : ℕ}
    {f : α → β} (hf : Function.Injective f) {isVertβ : β → Bool}
    {infoV : LocalAncInfo α (t + 1)} (hvert : ∀ x, isVertβ (f x) = infoV.isVert x) :
    mkLeafFourCycleTable (infoV.map f isVertβ) = mkLeafFourCycleTable infoV := by
  ext i j <;> simp [mkLeafFourCycleTable, LocalAncInfo.map, hvert, List.mem_map_of_injective hf]

/-- `mergeParentFourCycleTable` is invariant under injective relabeling `LocalAncInfo.map`. -/
theorem mergeParentFourCycleTable_map {α β : Type*} [DecidableEq α] [DecidableEq β] {t : ℕ}
    {f : α → β} (hf : Function.Injective f) {isVertβ : β → Bool}
    {infoV : LocalAncInfo α (t + 1)} (hvert : ∀ x, isVertβ (f x) = infoV.isVert x)
    (T_ch : FourCycleTable (t + 1)) :
    mergeParentFourCycleTable (infoV.map f isVertβ) T_ch =
      mergeParentFourCycleTable infoV T_ch := by
  ext i j <;>
    simp [mergeParentFourCycleTable, LocalAncInfo.map, hvert, List.mem_map_of_injective hf]

private lemma adj_of_edgeIncidentFace {M : PlanarMap G} {a b : V} {f : Face M}
    (h : EdgeIncidentFace M s(a, b) f) : G.Adj a b := by
  obtain ⟨d, _, hedge⟩ := (edgeIncidentFace_iff M).mp h
  rcases Sym2.eq_iff.mp hedge with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact h1 ▸ h2 ▸ d.adj
  · exact h2 ▸ h1 ▸ d.adj.symm

/-- Soundness and completeness of `mkLeafFourCycleTable`. -/
theorem isValidFourCycleTable_mkLeaf {M : PlanarMap G} [DecidableEq (V ⊕ Face M)] {t : ℕ}
    {anc : Fin t → V ⊕ Face M} {v : V ⊕ Face M}
    (hinj : Function.Injective (fun i : Fin (t + 1) ↦ if hi : i.1 < t then anc ⟨i.1, hi⟩ else v)) :
    let ancV : Fin (t + 1) → V ⊕ Face M := fun i ↦ if hi : i.1 < t then anc ⟨i.1, hi⟩ else v
    IsValidFourCycleTable M anc {v} (mkLeafFourCycleTable (planarLocalAncInfo M ancV)) := by
  classical
  intro ancV
  have hancV_cast : ∀ i : Fin t, ancV i.castSucc = anc i := fun i ↦ by simp [ancV, i.2]
  have hancV_last : ancV (Fin.last t) = v := by simp [ancV]
  have hrange : Set.range ancV = Set.range anc ∪ {v} := by
    ext x; simp only [Set.mem_range, Set.mem_union, Set.mem_singleton_iff]
    constructor
    · rintro ⟨i, rfl⟩; dsimp only [ancV]; split_ifs with hi
      · exact Or.inl ⟨⟨i.1, hi⟩, rfl⟩
      · exact Or.inr rfl
    · rintro (⟨i, rfl⟩ | rfl)
      · exact ⟨i.castSucc, hancV_cast i⟩
      · exact ⟨Fin.last t, hancV_last⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mkLeafFourCycleTable, List.any_eq_true, List.mem_finRange, true_and,
      Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff, decide_eq_true_eq]
    constructor
    · rintro ⟨ia, ib, ifa, ig,
        ⟨⟨⟨⟨⟨⟨⟨⟨⟨hne, hva⟩, hvb⟩, hnf⟩, hng⟩, haf⟩, hbf⟩, hag⟩, hbg⟩, hbad⟩⟩
      cases ha : ancV ia with
      | inr _ => simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, ha] at hva
      | inl a =>
        cases hb : ancV ib with
        | inr _ => simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, hb] at hvb
        | inl b =>
          cases hf : ancV ifa with
          | inl _ => simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, hf] at hnf
          | inr f =>
            cases hg : ancV ig with
            | inl _ => simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, hg] at hng
            | inr g =>
              have hab : a ≠ b := fun h ↦
                hne.1 (hinj (ha.trans ((congrArg Sum.inl h).trans hb.symm)))
              have hfg : f ≠ g := fun h ↦
                hne.2 (hinj (hf.trans ((congrArg Sum.inr h).trans hg.symm)))
              have hrad_af : VertexIncidentFace M a f := by
                simpa [ha, hf] using (planarLocalAncInfo_adjRad ancV ia ifa).mp haf
              have hrad_bf : VertexIncidentFace M b f := by
                simpa [hb, hf] using (planarLocalAncInfo_adjRad ancV ib ifa).mp hbf
              have hrad_ag : VertexIncidentFace M a g := by
                simpa [ha, hg] using (planarLocalAncInfo_adjRad ancV ia ig).mp hag
              have hrad_bg : VertexIncidentFace M b g := by
                simpa [hb, hg] using (planarLocalAncInfo_adjRad ancV ib ig).mp hbg
              refine ⟨a, b, f, g, ⟨hab, hfg, hrad_af, hrad_bf, hrad_ag, hrad_bg, ?_⟩,
                hrange ▸ ⟨ia, ha⟩, hrange ▸ ⟨ib, hb⟩, hrange ▸ ⟨ifa, hf⟩, hrange ▸ ⟨ig, hg⟩⟩
              rintro ⟨hef, heg⟩
              have hadj : G.Adj a b := adj_of_edgeIncidentFace hef
              apply hbad
              have h1 : (planarLocalAncInfo M ancV).adjG ia ib = true := by
                exact (planarLocalAncInfo_adjG ancV ia ib).mpr ⟨a, b, ha, hb, hadj⟩
              have h2 : ancV ifa ∈ (planarLocalAncInfo M ancV).edgeFaces ia ib := by
                rw [hf]; exact (mem_planarLocalAncInfo_edgeFaces ha hb).mpr ⟨hadj, hef⟩
              have h3 : ancV ig ∈ (planarLocalAncInfo M ancV).edgeFaces ia ib := by
                rw [hg]; exact (mem_planarLocalAncInfo_edgeFaces ha hb).mpr ⟨hadj, heg⟩
              simp [planarLocalAncInfo_anc, h1, h2, h3]
    · rintro ⟨a, b, f, g, ⟨hab, hfg, haf, hbf, hag, hbg, hbad⟩, haM, hbM, hfM, hgM⟩
      obtain ⟨ia, ha⟩ := hrange.symm ▸ haM
      obtain ⟨ib, hb⟩ := hrange.symm ▸ hbM
      obtain ⟨ifa, hf⟩ := hrange.symm ▸ hfM
      obtain ⟨ig, hg⟩ := hrange.symm ▸ hgM
      refine ⟨ia, ib, ifa, ig, ?_⟩
      have hne_ab : ia ≠ ib := fun h ↦
        hab (Sum.inl.inj (ha.symm.trans ((congrArg ancV h).trans hb)))
      have hne_fg : ifa ≠ ig := fun h ↦
        hfg (Sum.inr.inj (hf.symm.trans ((congrArg ancV h).trans hg)))
      refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hne_ab, hne_fg⟩,
        by simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, ha]⟩,
        by simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, hb]⟩,
        by simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, hf]⟩,
        by simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, hg]⟩,
        (planarLocalAncInfo_adjRad ancV ia ifa).mpr (by simpa [ha, hf] using haf)⟩,
        (planarLocalAncInfo_adjRad ancV ib ifa).mpr (by simpa [hb, hf] using hbf)⟩,
        (planarLocalAncInfo_adjRad ancV ia ig).mpr (by simpa [ha, hg] using hag)⟩,
        (planarLocalAncInfo_adjRad ancV ib ig).mpr (by simpa [hb, hg] using hbg)⟩, ?_⟩
      intro hok
      simp only [Bool.and_eq_true, decide_eq_true_eq, planarLocalAncInfo_anc] at hok
      have hef := ((mem_planarLocalAncInfo_edgeFaces ha hb).mp (hf ▸ hok.1.2)).2
      have heg := ((mem_planarLocalAncInfo_edgeFaces ha hb).mp (hg ▸ hok.2)).2
      exact hbad ⟨hef, heg⟩
  · intro i j
    simp only [mkLeafFourCycleTable, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      Set.mem_singleton_iff]
    cases hv : v with
    | inl _ => simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, hancV_last, hv]
    | inr f =>
      cases hi : anc i with
      | inr _ =>
        simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, planarLocalAncInfo_adjRad,
          hancV_last, hancV_cast, hi, hv]
      | inl a =>
        cases hj : anc j with
        | inr _ =>
          simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, planarLocalAncInfo_adjRad,
            hancV_last, hancV_cast, hi, hj, hv]
        | inl b =>
          simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, planarLocalAncInfo_adjRad,
            hancV_last, hancV_cast, hi, hj, hv]
  · intro i j
    simp only [mkLeafFourCycleTable, Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
      Set.mem_singleton_iff]
    cases hv : v with
    | inl _ => simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, hancV_last, hv]
    | inr f =>
      cases hi : anc i with
      | inr _ =>
        simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, planarLocalAncInfo_adjRad,
          hancV_last, hancV_cast, hi, hv]
      | inl a =>
        cases hj : anc j with
        | inr _ =>
          simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, planarLocalAncInfo_adjRad,
            hancV_last, hancV_cast, hi, hj, hv]
        | inl b =>
          have hic : ancV i.castSucc = .inl a := (hancV_cast i).trans hi
          have hjc : ancV j.castSucc = .inl b := (hancV_cast j).trans hj
          simp only [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, planarLocalAncInfo_adjRad,
            hancV_last, hic, hjc, hv, Sum.isLeft_inr, radialGraph_adj_inl_inr,
            Sum.inl.injEq, Sum.inr.injEq]
          constructor
          · rintro ⟨⟨⟨_, haf⟩, hbf⟩, hne⟩
            refine ⟨a, b, f, rfl, rfl, rfl, haf, hbf, fun he ↦ hne ?_⟩
            have hadj := adj_of_edgeIncidentFace he
            exact (Bool.and_eq_true _ _).mpr
              ⟨(planarLocalAncInfo_adjG ancV _ _).mpr ⟨a, b, hic, hjc, hadj⟩,
               decide_eq_true ((mem_planarLocalAncInfo_edgeFaces hic hjc).mpr ⟨hadj, he⟩)⟩
          · rintro ⟨_, _, _, rfl, rfl, rfl, haf, hbf, hne⟩
            refine ⟨⟨⟨by decide, haf⟩, hbf⟩, fun hboth ↦ hne ?_⟩
            have hmem := ((Bool.and_eq_true _ _).mp hboth).2
            exact ((mem_planarLocalAncInfo_edgeFaces hic hjc).mp (of_decide_eq_true hmem)).2
  · intro i j
    simp only [mkLeafFourCycleTable, Bool.and_eq_true, Set.mem_singleton_iff]
    cases hv : v with
    | inr _ => simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, hancV_last, hv]
    | inl u =>
      cases hi : anc i with
      | inl _ =>
        simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, planarLocalAncInfo_adjRad,
          hancV_last, hancV_cast, hi, hv]
      | inr f =>
        cases hj : anc j with
        | inl _ =>
          simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, planarLocalAncInfo_adjRad,
            hancV_last, hancV_cast, hi, hj, hv]
        | inr g =>
          simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, planarLocalAncInfo_adjRad,
            hancV_last, hancV_cast, hi, hj, hv]

/-- Soundness and completeness of `mergeChildrenFourCycleTable`. -/
theorem isValidFourCycleTable_mergeChildren {M : PlanarMap G} {t : ℕ}
    {anc : Fin t → V ⊕ Face M} (hinj : Function.Injective anc)
    {Int₁ Int₂ : Set (V ⊕ Face M)}
    (hdisj_int : Disjoint Int₁ Int₂)
    (hno_edge : ∀ x ∈ Int₁, ∀ y ∈ Int₂, ¬ (augRadialGraph M).Adj x y)
    {T₁ T₂ : FourCycleTable t}
    (hT₁ : IsValidFourCycleTable M anc Int₁ T₁)
    (hT₂ : IsValidFourCycleTable M anc Int₂ T₂) :
    IsValidFourCycleTable M anc (Int₁ ∪ Int₂) (mergeChildrenFourCycleTable T₁ T₂) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [mergeChildrenFourCycleTable, Bool.or_eq_true, List.any_eq_true, List.mem_finRange,
      true_and, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((h1 | h2) | ⟨i, j, hne, ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩)⟩)
      · obtain ⟨a, b, f, g, hbad, ha, hb, hf, hg⟩ := hT₁.1.mp h1
        exact ⟨a, b, f, g, hbad, ha.imp id Or.inl, hb.imp id Or.inl,
          hf.imp id Or.inl, hg.imp id Or.inl⟩
      · obtain ⟨a, b, f, g, hbad, ha, hb, hf, hg⟩ := hT₂.1.mp h2
        exact ⟨a, b, f, g, hbad, ha.imp id Or.inr, hb.imp id Or.inr,
          hf.imp id Or.inr, hg.imp id Or.inr⟩
      · obtain ⟨a, b, f, hi1, hj1, hf1, haf, hbf, hnef⟩ := (hT₁.2.2.1 i j).mp h1
        obtain ⟨a', b', g, hi2, hj2, hg2, hag, hbg⟩ := (hT₂.2.1 i j).mp h2
        have ha : a = a' := Sum.inl.inj (hi1.symm.trans hi2); subst ha
        have hb : b = b' := Sum.inl.inj (hj1.symm.trans hj2); subst hb
        have hab : a ≠ b := fun h ↦ hne (hinj (hi1.trans ((congrArg Sum.inl h).trans hj1.symm)))
        have hfg : f ≠ g := fun h ↦ Set.disjoint_left.mp hdisj_int hf1 (h ▸ hg2)
        exact ⟨a, b, f, g, ⟨hab, hfg, haf, hbf, hag, hbg, fun ⟨hef, _⟩ ↦ hnef hef⟩,
          Or.inl ⟨i, hi1⟩, Or.inl ⟨j, hj1⟩, Or.inr (Or.inl hf1), Or.inr (Or.inr hg2)⟩
      · obtain ⟨a, b, f, hi1, hj1, hf1, haf, hbf⟩ := (hT₁.2.1 i j).mp h1
        obtain ⟨a', b', g, hi2, hj2, hg2, hag, hbg, hneg⟩ := (hT₂.2.2.1 i j).mp h2
        have ha : a = a' := Sum.inl.inj (hi1.symm.trans hi2); subst ha
        have hb : b = b' := Sum.inl.inj (hj1.symm.trans hj2); subst hb
        have hab : a ≠ b := fun h ↦ hne (hinj (hi1.trans ((congrArg Sum.inl h).trans hj1.symm)))
        have hfg : f ≠ g := fun h ↦ Set.disjoint_left.mp hdisj_int hf1 (h ▸ hg2)
        exact ⟨a, b, f, g, ⟨hab, hfg, haf, hbf, hag, hbg, fun ⟨_, heg⟩ ↦ hneg heg⟩,
          Or.inl ⟨i, hi1⟩, Or.inl ⟨j, hj1⟩, Or.inr (Or.inl hf1), Or.inr (Or.inr hg2)⟩
      · obtain ⟨f, g, a, hi1, hj1, ha1, haf, hag⟩ := (hT₁.2.2.2 i j).mp h1
        obtain ⟨f', g', b, hi2, hj2, hb2, hbf, hbg⟩ := (hT₂.2.2.2 i j).mp h2
        have hf : f = f' := Sum.inr.inj (hi1.symm.trans hi2); subst hf
        have hg : g = g' := Sum.inr.inj (hj1.symm.trans hj2); subst hg
        have hfg : f ≠ g := fun h ↦ hne (hinj (hi1.trans ((congrArg Sum.inr h).trans hj1.symm)))
        have hab : a ≠ b := fun h ↦ Set.disjoint_left.mp hdisj_int ha1 (h ▸ hb2)
        have hno_adj : ¬ G.Adj a b := fun hadj ↦ hno_edge (.inl a) ha1 (.inl b) hb2 hadj
        exact ⟨a, b, f, g, ⟨hab, hfg, haf, hbf, hag, hbg,
            fun ⟨hef, _⟩ ↦ hno_adj (adj_of_edgeIncidentFace hef)⟩,
          Or.inr (Or.inl ha1), Or.inr (Or.inr hb2), Or.inl ⟨i, hi1⟩, Or.inl ⟨j, hj1⟩⟩
    · rintro ⟨a, b, f, g, ⟨hab, hfg, haf, hbf, hag, hbg, hbad⟩, haM, hbM, hfM, hgM⟩
      -- Helper: no radial edge connects `Int₁` and `Int₂`.
      have hno_rad : ∀ (u : V) (h : Face M), VertexIncidentFace M u h →
          (.inl u ∈ Int₁ → .inr h ∉ Int₂) ∧ (.inr h ∈ Int₁ → .inl u ∉ Int₂) := fun u h huh ↦
        ⟨fun hu1 hh2 ↦ hno_edge _ hu1 _ hh2 (radialGraph_le_augRadialGraph M huh),
         fun hh1 hu2 ↦ hno_edge _ hh1 _ hu2 (radialGraph_le_augRadialGraph M huh)⟩
      -- Split on whether any of `{a, b, f, g}` lies in `Int₁` or `Int₂`!
      by_cases hall1 : .inl a ∈ Set.range anc ∪ Int₁ ∧ .inl b ∈ Set.range anc ∪ Int₁ ∧
          .inr f ∈ Set.range anc ∪ Int₁ ∧ .inr g ∈ Set.range anc ∪ Int₁
      · exact Or.inl (Or.inl (hT₁.1.mpr ⟨a, b, f, g, ⟨hab, hfg, haf, hbf, hag, hbg, hbad⟩,
          hall1.1, hall1.2.1, hall1.2.2.1, hall1.2.2.2⟩))
      · by_cases hall2 : .inl a ∈ Set.range anc ∪ Int₂ ∧ .inl b ∈ Set.range anc ∪ Int₂ ∧
            .inr f ∈ Set.range anc ∪ Int₂ ∧ .inr g ∈ Set.range anc ∪ Int₂
        · exact Or.inl (Or.inr (hT₂.1.mpr ⟨a, b, f, g, ⟨hab, hfg, haf, hbf, hag, hbg, hbad⟩,
            hall2.1, hall2.2.1, hall2.2.2.1, hall2.2.2.2⟩))
        · right
          -- Otherwise the 4-cycle genuinely straddles `Int₁` and `Int₂`:
          -- either `{a, b}` splits across `Int₁, Int₂` with `f, g ∈ range anc`, OR
          -- `{f, g}` splits across `Int₁, Int₂` with `a, b ∈ range anc`!
          rcases haM with haA | (ha1 | ha2)
          · rcases hbM with hbA | (hb1 | hb2)
            · -- `a, b ∈ range anc`: so `f, g` must split across `Int₁` and `Int₂`!
              obtain ⟨ia, hia⟩ := haA; obtain ⟨ib, hib⟩ := hbA
              have hne : ia ≠ ib := fun h ↦ hab (Sum.inl.inj (hia.symm.trans (h ▸ hib)))
              rcases hfM with hfA | (hf1 | hf2) <;> rcases hgM with hgA | (hg1 | hg2)
              · exact (hall1 ⟨Or.inl ⟨ia, hia⟩, Or.inl ⟨ib, hib⟩, Or.inl hfA, Or.inl hgA⟩).elim
              · exact (hall1 ⟨Or.inl ⟨ia, hia⟩, Or.inl ⟨ib, hib⟩, Or.inl hfA, Or.inr hg1⟩).elim
              · exact (hall2 ⟨Or.inl ⟨ia, hia⟩, Or.inl ⟨ib, hib⟩, Or.inl hfA, Or.inr hg2⟩).elim
              · exact (hall1 ⟨Or.inl ⟨ia, hia⟩, Or.inl ⟨ib, hib⟩, Or.inr hf1, Or.inl hgA⟩).elim
              · exact (hall1 ⟨Or.inl ⟨ia, hia⟩, Or.inl ⟨ib, hib⟩, Or.inr hf1, Or.inr hg1⟩).elim
              · -- `f ∈ Int₁`, `g ∈ Int₂`!
                refine ⟨ia, ib, hne, Or.inl ?_⟩
                by_cases hef : EdgeIncidentFace M s(a, b) f
                · have hneg : ¬ EdgeIncidentFace M s(a, b) g := fun heg ↦ hbad ⟨hef, heg⟩
                  exact Or.inr ⟨(hT₁.2.1 ia ib).mpr ⟨a, b, f, hia, hib, hf1, haf, hbf⟩,
                    (hT₂.2.2.1 ia ib).mpr ⟨a, b, g, hia, hib, hg2, hag, hbg, hneg⟩⟩
                · exact Or.inl ⟨(hT₁.2.2.1 ia ib).mpr ⟨a, b, f, hia, hib, hf1, haf, hbf, hef⟩,
                    (hT₂.2.1 ia ib).mpr ⟨a, b, g, hia, hib, hg2, hag, hbg⟩⟩
              · exact (hall2 ⟨Or.inl ⟨ia, hia⟩, Or.inl ⟨ib, hib⟩, Or.inr hf2, Or.inl hgA⟩).elim
              · -- `f ∈ Int₂`, `g ∈ Int₁`!
                refine ⟨ia, ib, hne, Or.inl ?_⟩
                by_cases heg : EdgeIncidentFace M s(a, b) g
                · have hnef : ¬ EdgeIncidentFace M s(a, b) f := fun hef ↦ hbad ⟨hef, heg⟩
                  exact Or.inr ⟨(hT₁.2.1 ia ib).mpr ⟨a, b, g, hia, hib, hg1, hag, hbg⟩,
                    (hT₂.2.2.1 ia ib).mpr ⟨a, b, f, hia, hib, hf2, haf, hbf, hnef⟩⟩
                · exact Or.inl ⟨(hT₁.2.2.1 ia ib).mpr ⟨a, b, g, hia, hib, hg1, hag, hbg, heg⟩,
                    (hT₂.2.1 ia ib).mpr ⟨a, b, f, hia, hib, hf2, haf, hbf⟩⟩
              · exact (hall2 ⟨Or.inl ⟨ia, hia⟩, Or.inl ⟨ib, hib⟩, Or.inr hf2, Or.inr hg2⟩).elim
            · -- `a ∈ range anc`, `b ∈ Int₁` ⇒ `f, g ∉ Int₂`, so all in `range anc ∪ Int₁`!
              have hf1' : .inr f ∈ Set.range anc ∪ Int₁ := by
                rcases hfM with h | (h | h)
                · exact Or.inl h
                · exact Or.inr h
                · exact ((hno_rad b f hbf).1 hb1 h).elim
              have hg1' : .inr g ∈ Set.range anc ∪ Int₁ := by
                rcases hgM with h | (h | h)
                · exact Or.inl h
                · exact Or.inr h
                · exact ((hno_rad b g hbg).1 hb1 h).elim
              exact (hall1 ⟨Or.inl haA, Or.inr hb1, hf1', hg1'⟩).elim
            · -- `a ∈ range anc`, `b ∈ Int₂` ⇒ `f, g ∉ Int₁`, so all in `range anc ∪ Int₂`!
              have hf2' : .inr f ∈ Set.range anc ∪ Int₂ := by
                rcases hfM with h | (h | h)
                · exact Or.inl h
                · exact ((hno_rad b f hbf).2 h hb2).elim
                · exact Or.inr h
              have hg2' : .inr g ∈ Set.range anc ∪ Int₂ := by
                rcases hgM with h | (h | h)
                · exact Or.inl h
                · exact ((hno_rad b g hbg).2 h hb2).elim
                · exact Or.inr h
              exact (hall2 ⟨Or.inl haA, Or.inr hb2, hf2', hg2'⟩).elim
          · -- `a ∈ Int₁` ⇒ `f, g ∉ Int₂`
            have hf1' : .inr f ∈ Set.range anc ∪ Int₁ := by
              rcases hfM with h | (h | h)
              · exact Or.inl h
              · exact Or.inr h
              · exact ((hno_rad a f haf).1 ha1 h).elim
            have hg1' : .inr g ∈ Set.range anc ∪ Int₁ := by
              rcases hgM with h | (h | h)
              · exact Or.inl h
              · exact Or.inr h
              · exact ((hno_rad a g hag).1 ha1 h).elim
            rcases hbM with hbA | (hb1 | hb2)
            · exact (hall1 ⟨Or.inr ha1, Or.inl hbA, hf1', hg1'⟩).elim
            · exact (hall1 ⟨Or.inr ha1, Or.inr hb1, hf1', hg1'⟩).elim
            · -- `a ∈ Int₁`, `b ∈ Int₂` ⇒ `f, g ∈ range anc`!
              have hfA : .inr f ∈ Set.range anc := by
                rcases hf1' with h | h
                · exact h
                · exact ((hno_rad b f hbf).2 h hb2).elim
              have hgA : .inr g ∈ Set.range anc := by
                rcases hg1' with h | h
                · exact h
                · exact ((hno_rad b g hbg).2 h hb2).elim
              obtain ⟨if', hif⟩ := hfA; obtain ⟨ig', hig⟩ := hgA
              have hne : if' ≠ ig' := fun h ↦ hfg (Sum.inr.inj (hif.symm.trans (h ▸ hig)))
              exact ⟨if', ig', hne, Or.inr
                ⟨(hT₁.2.2.2 if' ig').mpr ⟨f, g, a, hif, hig, ha1, haf, hag⟩,
                 (hT₂.2.2.2 if' ig').mpr ⟨f, g, b, hif, hig, hb2, hbf, hbg⟩⟩⟩
          · -- `a ∈ Int₂` ⇒ `f, g ∉ Int₁`
            have hf2' : .inr f ∈ Set.range anc ∪ Int₂ := by
              rcases hfM with h | (h | h)
              · exact Or.inl h
              · exact ((hno_rad a f haf).2 h ha2).elim
              · exact Or.inr h
            have hg2' : .inr g ∈ Set.range anc ∪ Int₂ := by
              rcases hgM with h | (h | h)
              · exact Or.inl h
              · exact ((hno_rad a g hag).2 h ha2).elim
              · exact Or.inr h
            rcases hbM with hbA | (hb1 | hb2)
            · exact (hall2 ⟨Or.inr ha2, Or.inl hbA, hf2', hg2'⟩).elim
            · -- `a ∈ Int₂`, `b ∈ Int₁` ⇒ `f, g ∈ range anc`!
              have hfA : .inr f ∈ Set.range anc := by
                rcases hf2' with h | h
                · exact h
                · exact ((hno_rad b f hbf).1 hb1 h).elim
              have hgA : .inr g ∈ Set.range anc := by
                rcases hg2' with h | h
                · exact h
                · exact ((hno_rad b g hbg).1 hb1 h).elim
              obtain ⟨if', hif⟩ := hfA; obtain ⟨ig', hig⟩ := hgA
              have hne : if' ≠ ig' := fun h ↦ hfg (Sum.inr.inj (hif.symm.trans (h ▸ hig)))
              exact ⟨if', ig', hne, Or.inr
                ⟨(hT₁.2.2.2 if' ig').mpr ⟨f, g, b, hif, hig, hb1, hbf, hbg⟩,
                 (hT₂.2.2.2 if' ig').mpr ⟨f, g, a, hif, hig, ha2, haf, hag⟩⟩⟩
            · exact (hall2 ⟨Or.inr ha2, Or.inr hb2, hf2', hg2'⟩).elim
  · intro i j
    simp only [mergeChildrenFourCycleTable, Bool.or_eq_true, hT₁.2.1 i j, hT₂.2.1 i j,
      Set.mem_union]
    exact ⟨by rintro (⟨a, b, f, h⟩ | ⟨a, b, f, h⟩) <;> exact ⟨a, b, f, by tauto⟩,
      by rintro ⟨a, b, f, h1, h2, h3 | h3, h4, h5⟩
         · exact Or.inl ⟨a, b, f, h1, h2, h3, h4, h5⟩
         · exact Or.inr ⟨a, b, f, h1, h2, h3, h4, h5⟩⟩
  · intro i j
    simp only [mergeChildrenFourCycleTable, Bool.or_eq_true, hT₁.2.2.1 i j, hT₂.2.2.1 i j,
      Set.mem_union]
    exact ⟨by rintro (⟨a, b, f, h⟩ | ⟨a, b, f, h⟩) <;> exact ⟨a, b, f, by tauto⟩,
      by rintro ⟨a, b, f, h1, h2, h3 | h3, h4, h5, h6⟩
         · exact Or.inl ⟨a, b, f, h1, h2, h3, h4, h5, h6⟩
         · exact Or.inr ⟨a, b, f, h1, h2, h3, h4, h5, h6⟩⟩
  · intro i j
    simp only [mergeChildrenFourCycleTable, Bool.or_eq_true, hT₁.2.2.2 i j, hT₂.2.2.2 i j,
      Set.mem_union]
    exact ⟨by rintro (⟨f, g, u, h⟩ | ⟨f, g, u, h⟩) <;> exact ⟨f, g, u, by tauto⟩,
      by rintro ⟨f, g, u, h1, h2, h3 | h3, h4, h5⟩
         · exact Or.inl ⟨f, g, u, h1, h2, h3, h4, h5⟩
         · exact Or.inr ⟨f, g, u, h1, h2, h3, h4, h5⟩⟩

/-- Soundness and completeness of `mergeParentFourCycleTable`. -/
theorem isValidFourCycleTable_mergeParent {M : PlanarMap G} [DecidableEq (V ⊕ Face M)] {t : ℕ}
    {anc : Fin t → V ⊕ Face M} {v : V ⊕ Face M}
    {Int_ch : Set (V ⊕ Face M)}
    {T_ch : FourCycleTable (t + 1)}
    (hT_ch : IsValidFourCycleTable M
      (fun i : Fin (t + 1) ↦ if hi : i.1 < t then anc ⟨i.1, hi⟩ else v) Int_ch T_ch) :
    let ancV : Fin (t + 1) → V ⊕ Face M := fun i ↦ if hi : i.1 < t then anc ⟨i.1, hi⟩ else v
    IsValidFourCycleTable M anc (insert v Int_ch)
      (mergeParentFourCycleTable (planarLocalAncInfo M ancV) T_ch) := by
  intro ancV
  change IsValidFourCycleTable M ancV Int_ch T_ch at hT_ch
  have hancV_cast : ∀ i : Fin t, ancV i.castSucc = anc i := fun i ↦ by simp [ancV, i.2]
  have hancV_last : ancV (Fin.last t) = v := by simp [ancV]
  have hrange_eq : Set.range ancV ∪ Int_ch = Set.range anc ∪ insert v Int_ch := by
    ext x; simp only [Set.mem_union, Set.mem_range, Set.mem_insert_iff]
    constructor
    · rintro (⟨i, rfl⟩ | hx)
      · dsimp only [ancV]; split_ifs with hi
        · exact Or.inl ⟨⟨i.1, hi⟩, rfl⟩
        · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr hx)
    · rintro (⟨i, rfl⟩ | rfl | hx)
      · exact Or.inl ⟨i.castSucc, hancV_cast i⟩
      · exact Or.inl ⟨Fin.last t, hancV_last⟩
      · exact Or.inr hx
  refine ⟨by simpa [mergeParentFourCycleTable, hrange_eq] using hT_ch.1, ?_, ?_, ?_⟩
  · intro i j
    simp only [mergeParentFourCycleTable, Bool.or_eq_true, hT_ch.2.1 i.castSucc j.castSucc,
      hancV_cast, Set.mem_insert_iff]
    have hv_iff :
        (!((planarLocalAncInfo M ancV).isVert ((planarLocalAncInfo M ancV).anc (Fin.last t))) &&
          (planarLocalAncInfo M ancV).adjRad i.castSucc (Fin.last t) &&
          (planarLocalAncInfo M ancV).adjRad j.castSucc (Fin.last t)) = true ↔
        ∃ (a b : V) (f : Face M), anc i = .inl a ∧ anc j = .inl b ∧ .inr f = v ∧
          VertexIncidentFace M a f ∧ VertexIncidentFace M b f := by
      cases hv : v with
      | inl _ => simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, hancV_last, hv]
      | inr f =>
        cases hi : anc i with
        | inr _ =>
          simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, planarLocalAncInfo_adjRad,
            hancV_last, hancV_cast, hi, hv]
        | inl a =>
          cases hj : anc j with
          | inr _ =>
            simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, planarLocalAncInfo_adjRad,
              hancV_last, hancV_cast, hi, hj, hv]
          | inl b =>
            simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, planarLocalAncInfo_adjRad,
              hancV_last, hancV_cast, hi, hj, hv]
    rw [hv_iff]
    exact ⟨by rintro (⟨a, b, f, h⟩ | ⟨a, b, f, h⟩) <;> exact ⟨a, b, f, by tauto⟩,
      by rintro ⟨a, b, f, h1, h2, h3 | h3, h4, h5⟩
         · exact Or.inr ⟨a, b, f, h1, h2, h3, h4, h5⟩
         · exact Or.inl ⟨a, b, f, h1, h2, h3, h4, h5⟩⟩
  · intro i j
    simp only [mergeParentFourCycleTable, Bool.or_eq_true, hT_ch.2.2.1 i.castSucc j.castSucc,
      hancV_cast, Set.mem_insert_iff]
    have hv_iff :
        (!((planarLocalAncInfo M ancV).isVert ((planarLocalAncInfo M ancV).anc (Fin.last t))) &&
          (planarLocalAncInfo M ancV).adjRad i.castSucc (Fin.last t) &&
          (planarLocalAncInfo M ancV).adjRad j.castSucc (Fin.last t) &&
          !((planarLocalAncInfo M ancV).adjG i.castSucc j.castSucc &&
            decide ((planarLocalAncInfo M ancV).anc (Fin.last t) ∈
              (planarLocalAncInfo M ancV).edgeFaces i.castSucc j.castSucc))) = true ↔
        ∃ (a b : V) (f : Face M), anc i = .inl a ∧ anc j = .inl b ∧ .inr f = v ∧
          VertexIncidentFace M a f ∧ VertexIncidentFace M b f ∧ ¬ EdgeIncidentFace M s(a, b) f := by
      cases hv : v with
      | inl _ => simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, hancV_last, hv]
      | inr f =>
        cases hi : anc i with
        | inr _ =>
          simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, planarLocalAncInfo_adjRad,
            hancV_last, hancV_cast, hi, hv]
        | inl a =>
          cases hj : anc j with
          | inr _ =>
            simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, planarLocalAncInfo_adjRad,
              hancV_last, hancV_cast, hi, hj, hv]
          | inl b =>
            have hic : ancV i.castSucc = .inl a := (hancV_cast i).trans hi
            have hjc : ancV j.castSucc = .inl b := (hancV_cast j).trans hj
            simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.eq_false_iff,
              planarLocalAncInfo_anc, planarLocalAncInfo_isVert, planarLocalAncInfo_adjRad,
              hancV_last, hic, hjc, hv, Sum.isLeft_inr, radialGraph_adj_inl_inr,
              Sum.inl.injEq, Sum.inr.injEq]
            constructor
            · rintro ⟨⟨⟨_, haf⟩, hbf⟩, hne⟩
              refine ⟨a, b, f, rfl, rfl, rfl, haf, hbf, fun he ↦ hne ?_⟩
              have hadj := adj_of_edgeIncidentFace he
              exact (Bool.and_eq_true _ _).mpr
                ⟨(planarLocalAncInfo_adjG ancV _ _).mpr ⟨a, b, hic, hjc, hadj⟩,
                 decide_eq_true ((mem_planarLocalAncInfo_edgeFaces hic hjc).mpr ⟨hadj, he⟩)⟩
            · rintro ⟨_, _, _, rfl, rfl, rfl, haf, hbf, hne⟩
              refine ⟨⟨⟨by decide, haf⟩, hbf⟩, fun hboth ↦ hne ?_⟩
              have hmem := ((Bool.and_eq_true _ _).mp hboth).2
              exact ((mem_planarLocalAncInfo_edgeFaces hic hjc).mp (of_decide_eq_true hmem)).2
    rw [hv_iff]
    exact ⟨by rintro (⟨a, b, f, h⟩ | ⟨a, b, f, h⟩) <;> exact ⟨a, b, f, by tauto⟩,
      by rintro ⟨a, b, f, h1, h2, h3 | h3, h4, h5, h6⟩
         · exact Or.inr ⟨a, b, f, h1, h2, h3, h4, h5, h6⟩
         · exact Or.inl ⟨a, b, f, h1, h2, h3, h4, h5, h6⟩⟩
  · intro i j
    simp only [mergeParentFourCycleTable, Bool.or_eq_true, hT_ch.2.2.2 i.castSucc j.castSucc,
      hancV_cast, Set.mem_insert_iff]
    have hv_iff :
        ((planarLocalAncInfo M ancV).isVert ((planarLocalAncInfo M ancV).anc (Fin.last t)) &&
          (planarLocalAncInfo M ancV).adjRad (Fin.last t) i.castSucc &&
          (planarLocalAncInfo M ancV).adjRad (Fin.last t) j.castSucc) = true ↔
        ∃ (f g : Face M) (u : V), anc i = .inr f ∧ anc j = .inr g ∧ .inl u = v ∧
          VertexIncidentFace M u f ∧ VertexIncidentFace M u g := by
      cases hv : v with
      | inr _ => simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, hancV_last, hv]
      | inl u =>
        cases hi : anc i with
        | inl _ =>
          simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, planarLocalAncInfo_adjRad,
            hancV_last, hancV_cast, hi, hv]
        | inr f =>
          cases hj : anc j with
          | inl _ =>
            simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, planarLocalAncInfo_adjRad,
              hancV_last, hancV_cast, hi, hj, hv]
          | inr g =>
            simp [planarLocalAncInfo_anc, planarLocalAncInfo_isVert, planarLocalAncInfo_adjRad,
              hancV_last, hancV_cast, hi, hj, hv]
    rw [hv_iff]
    exact ⟨by rintro (⟨f, g, u, h⟩ | ⟨f, g, u, h⟩) <;> exact ⟨f, g, u, by tauto⟩,
      by rintro ⟨f, g, u, h1, h2, h3 | h3, h4, h5⟩
         · exact Or.inr ⟨f, g, u, h1, h2, h3, h4, h5⟩
         · exact Or.inl ⟨f, g, u, h1, h2, h3, h4, h5⟩⟩

end FourCycleDP

end Papers.arxiv_2607_13677
