module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leon Kullmann, Phuoc Lucky Trinh, Leon
   Kellerhals, Mitja Krebs, André Nichterlein, Stefan Schmid, "Designing Caterpillars for
   Graphs: Approximation and Hardness", arXiv:2608.24510, https://arxiv.org/abs/2608.24510.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Density
public import Papers.arxiv_2608_24510.CliqueOpt

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Int.NatAbs
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Setup, Surgery Primitives, and Forward Direction for `GiC` NP-Hardness

This module formalizes the reduction parameters, embedded complement graph, layout surgery
primitives, and forward direction of **Theorem `thm:gec-NP-hardness`** (`main.tex:728-840`):

1. Reduction parameters `gicEll n`, `gicR Δ n`, graph embedding `embedG G r`, and clique-segment
   predicates `IsCliqueSeg`, `numCliqueSegs`, `midSet`.
2. Layout surgery primitives `deleteZeroLegSpine` and `swapSegs` with exact distance, leg-count,
   and clique-segment identities.
3. **Forward direction** (`gic_forward_core`): a cut of size `≥ k` in `G` produces a full
   degree-`Δ` caterpillar on `V ⊕ Fin r` with `graphCost (embedG G r)ᶜ C + k * ℓ ≤ opt(K_{n+r})`.
-/

namespace Papers.arxiv_2608_24510

open SimpleGraph

public section

/-! ### Reduction parameters and embedded graph -/

/-- Parameter `ℓ := C(n, 2) * (4n + 7) + 1` in the `Max Cut → GiC_Δ` reduction
(`main.tex:741`). -/
def gicEll (n : ℕ) : ℕ :=
  (n * (n - 1) / 2) * (4 * n + 7) + 1

/-- Parameter `r := ℓ * (Δ - 1) + 2` (number of universal clique vertices `U`) in the
`Max Cut → GiC_Δ` reduction (`main.tex:743`). -/
def gicR (Δ n : ℕ) : ℕ :=
  gicEll n * (Δ - 1) + 2

theorem gicEll_pos (n : ℕ) : 0 < gicEll n := by
  unfold gicEll; omega

theorem gicR_eq (Δ n : ℕ) : gicR Δ n = gicEll n * (Δ - 1) + 2 := by
  unfold gicR; rfl

theorem gicEll_eq (n : ℕ) : gicEll n = (n * (n - 1) / 2) * (4 * n + 7) + 1 := by
  unfold gicEll; rfl

/-- Embed `G : SimpleGraph V` on `V ⊕ Fin r` with no edges incident to `Fin r`. Its complement
`(embedG G r)ᶜ` is the reduction graph `G'` (`main.tex:747-749`). -/
def embedG {V : Type*} (G : SimpleGraph V) (r : ℕ) : SimpleGraph (V ⊕ Fin r) where
  Adj x y := match x, y with
    | Sum.inl u, Sum.inl v => G.Adj u v
    | _, _ => False
  symm := ⟨fun x y h ↦ by
    cases x <;> cases y <;> simp only at h ⊢
    exact h.symm⟩
  loopless := ⟨fun x h ↦ by
    cases x <;> simp only at h
    exact G.loopless.irrefl _ h⟩

theorem embedG_adj {V : Type*} {G : SimpleGraph V} {r : ℕ} {x y : V ⊕ Fin r} :
    (embedG G r).Adj x y ↔ ∃ u v : V, x = Sum.inl u ∧ y = Sum.inl v ∧ G.Adj u v := by
  cases x <;> cases y <;> simp [embedG]

theorem compl_embedG_adj_of_isRight {V : Type*} {G : SimpleGraph V} {r : ℕ}
    {x y : V ⊕ Fin r} (hx : x.isRight = true) (hne : x ≠ y) :
    (embedG G r)ᶜ.Adj x y := by
  rw [SimpleGraph.compl_adj]
  refine ⟨hne, ?_⟩
  cases x with
  | inl _ => simp at hx
  | inr _ => simp [embedG]

theorem graphCost_compl_embedG_add {V : Type*} [Fintype V] (G : SimpleGraph V) (r : ℕ)
    (C : SimpleGraph (V ⊕ Fin r)) :
    graphCost (embedG G r)ᶜ C + graphCost (embedG G r) C =
      graphCost (⊤ : SimpleGraph (V ⊕ Fin r)) C := by
  have hsup : (embedG G r)ᶜ ⊔ embedG G r = ⊤ := compl_sup_eq_top
  have hdisj : Disjoint (embedG G r)ᶜ (embedG G r) := disjoint_compl_left
  rw [← graphCost_disjoint_sup hdisj, hsup]

/-- Segment `j` of a caterpillar layout `L` on `V ⊕ Fin r` is a **clique segment** if every vertex
in `segVerts j` is a clique vertex (`Sum.inr _`, `main.tex:866`). -/
def IsCliqueSeg {V : Type*} [Fintype V] {r : ℕ} (L : CaterpillarLayout (V ⊕ Fin r))
    (j : Fin L.spine.length) : Prop :=
  ∀ x ∈ L.segVerts j, x.isRight = true

theorem isCliqueSeg_iff {V : Type*} [Fintype V] {r : ℕ} {L : CaterpillarLayout (V ⊕ Fin r)}
    {j : Fin L.spine.length} :
    IsCliqueSeg L j ↔ ∀ x : V ⊕ Fin r, L.segIdx x = j → x.isRight = true := by
  constructor
  · intro h x hx; exact h x ((L.mem_segVerts j x).mpr hx)
  · intro h x hx; exact h x ((L.mem_segVerts j x).mp hx)

/-- Total number of clique segments in a layout `L`. -/
noncomputable def numCliqueSegs {V : Type*} [Fintype V] {r : ℕ}
    (L : CaterpillarLayout (V ⊕ Fin r)) : ℕ := by
  classical
  exact (Finset.univ.filter fun j : Fin L.spine.length ↦ IsCliqueSeg L j).card

theorem numCliqueSegs_eq {V : Type*} [Fintype V] {r : ℕ}
    (L : CaterpillarLayout (V ⊕ Fin r)) [DecidablePred (IsCliqueSeg L)] :
    numCliqueSegs L = (Finset.univ.filter fun j : Fin L.spine.length ↦ IsCliqueSeg L j).card := by
  classical
  unfold numCliqueSegs
  congr 1; ext j; simp

/-- The set `S(L) ⊆ V` of original vertices lying strictly between two clique segments
(`main.tex:910-914`). -/
noncomputable def midSet {V : Type*} [Fintype V] {r : ℕ}
    (L : CaterpillarLayout (V ⊕ Fin r)) : Finset V := by
  classical
  exact Finset.univ.filter fun v : V ↦
    (∃ i : Fin L.spine.length, IsCliqueSeg L i ∧ i.val < (L.segIdx (Sum.inl v)).val) ∧
    (∃ j : Fin L.spine.length, IsCliqueSeg L j ∧ (L.segIdx (Sum.inl v)).val < j.val)

theorem mem_midSet_iff {V : Type*} [Fintype V] {r : ℕ}
    {L : CaterpillarLayout (V ⊕ Fin r)} {v : V} :
    v ∈ midSet L ↔
      (∃ i : Fin L.spine.length, IsCliqueSeg L i ∧ i.val < (L.segIdx (Sum.inl v)).val) ∧
      (∃ j : Fin L.spine.length, IsCliqueSeg L j ∧ (L.segIdx (Sum.inl v)).val < j.val) := by
  classical
  unfold midSet
  simp

/-! ### Layout surgery primitives: `deleteZeroLegSpine` and `swapSegs` -/

/-- Delete a zero-leg spine vertex `s_p` (`p + 1 < spine.length`) from the spine and attach it as
a leg of `s_{p+1}`, shifting all segment indices `> p` down by `1`. -/
def deleteZeroLegSpine {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (p : Fin L.spine.length) (hp : p.val + 1 < L.spine.length)
    (_h0 : (L.legs p).card = 0) : CaterpillarLayout V :=
  let sp' := L.spine.eraseIdx p.val
  have hlen : sp'.length = L.spine.length - 1 := List.length_eraseIdx_of_lt p.isLt
  have hlen_pos : 0 < sp'.length := by omega
  { spine := sp'
    segIdx := fun x ↦
      if hlt : (L.segIdx x).val < p.val then ⟨(L.segIdx x).val, by omega⟩
      else if (L.segIdx x).val = p.val then ⟨p.val, by omega⟩
      else ⟨(L.segIdx x).val - 1, by have := (L.segIdx x).isLt; omega⟩
    spine_ne_nil := List.ne_nil_of_length_pos hlen_pos
    spine_nodup := L.spine_nodup.eraseIdx p.val
    segIdx_spine := fun j ↦ by
      apply Fin.ext
      have hj_lt : j.val < L.spine.length - 1 := by omega
      have hget : sp'.get j =
          if hlt : j.val < p.val then L.spineVert ⟨j.val, by omega⟩
          else L.spineVert ⟨j.val + 1, by omega⟩ := by
        rw [List.get_eq_getElem]
        dsimp only [sp']
        rw [List.getElem_eraseIdx]
        split_ifs <;> rfl
      rw [hget]
      by_cases h1 : j.val < p.val
      · simp only [h1, ↓reduceDIte]
        have hseg : (L.segIdx (L.spineVert ⟨j.val, by omega⟩)).val = j.val :=
          congrArg Fin.val (L.segIdx_spine ⟨j.val, by omega⟩)
        split_ifs <;> dsimp only <;> omega
      · simp only [h1, ↓reduceDIte]
        have hseg : (L.segIdx (L.spineVert ⟨j.val + 1, by omega⟩)).val = j.val + 1 :=
          congrArg Fin.val (L.segIdx_spine ⟨j.val + 1, by omega⟩)
        split_ifs <;> dsimp only <;> omega }

theorem deleteZeroLegSpine_spine_length {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (p : Fin L.spine.length) (hp : p.val + 1 < L.spine.length) (h0 : (L.legs p).card = 0) :
    (deleteZeroLegSpine L p hp h0).spine.length = L.spine.length - 1 :=
  List.length_eraseIdx_of_lt p.isLt

theorem deleteZeroLegSpine_segIdx_val {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (p : Fin L.spine.length) (hp : p.val + 1 < L.spine.length) (h0 : (L.legs p).card = 0)
    (x : V) :
    ((deleteZeroLegSpine L p hp h0).segIdx x).val =
      if (L.segIdx x).val < p.val then (L.segIdx x).val
      else if (L.segIdx x).val = p.val then p.val
      else (L.segIdx x).val - 1 := by
  unfold deleteZeroLegSpine
  dsimp only
  split_ifs <;> rfl

theorem deleteZeroLegSpine_eq_spineVert_of_segIdx_eq {V : Type*} [Fintype V]
    {L : CaterpillarLayout V} {p : Fin L.spine.length} (h0 : (L.legs p).card = 0)
    {x : V} (hx : L.segIdx x = p) : x = L.spineVert p := by
  by_contra hne
  have hmem : x ∈ L.legs p := (L.mem_legs p x).mpr ⟨hx, hne⟩
  have hpos : 0 < (L.legs p).card := Finset.card_pos.mpr ⟨x, hmem⟩
  omega

theorem deleteZeroLegSpine_isLeg_iff {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (p : Fin L.spine.length) (hp : p.val + 1 < L.spine.length) (h0 : (L.legs p).card = 0)
    (x : V) :
    (deleteZeroLegSpine L p hp h0).IsLeg x ↔ x = L.spineVert p ∨ L.IsLeg x := by
  rw [CaterpillarLayout.isLeg_iff_not_isSpine, CaterpillarLayout.isLeg_iff_not_isSpine,
    CaterpillarLayout.isSpine_iff_mem_spine, CaterpillarLayout.isSpine_iff_mem_spine]
  have hmem_erase : x ∈ (deleteZeroLegSpine L p hp h0).spine ↔
      x ∈ L.spine ∧ x ≠ L.spineVert p := by
    change x ∈ L.spine.eraseIdx p.val ↔ x ∈ L.spine ∧ x ≠ L.spine.get p
    rw [List.mem_iff_getElem, List.mem_iff_getElem, List.get_eq_getElem]
    have hlen : (L.spine.eraseIdx p.val).length = L.spine.length - 1 :=
      List.length_eraseIdx_of_lt p.isLt
    constructor
    · rintro ⟨j, hj, hget⟩
      rw [List.getElem_eraseIdx] at hget
      split_ifs at hget with hlt
      · refine ⟨⟨j, by omega, hget⟩, fun heq ↦ ?_⟩
        have hinj := List.nodup_iff_injective_getElem.mp L.spine_nodup
        have hfin : (⟨j, by omega⟩ : Fin L.spine.length) = ⟨p.val, p.isLt⟩ :=
          hinj (hget.trans heq)
        have := congrArg Fin.val hfin; dsimp only at this; omega
      · refine ⟨⟨j + 1, by omega, hget⟩, fun heq ↦ ?_⟩
        have hinj := List.nodup_iff_injective_getElem.mp L.spine_nodup
        have hfin : (⟨j + 1, by omega⟩ : Fin L.spine.length) = ⟨p.val, p.isLt⟩ :=
          hinj (hget.trans heq)
        have := congrArg Fin.val hfin; dsimp only at this; omega
    · rintro ⟨⟨j, hj, hget⟩, hne⟩
      have hjp : j ≠ p.val := fun heq ↦ hne (by subst heq; exact hget.symm)
      by_cases hlt : j < p.val
      · refine ⟨j, by omega, ?_⟩
        rw [List.getElem_eraseIdx]; simp only [hlt, ↓reduceDIte]; exact hget
      · refine ⟨j - 1, by omega, ?_⟩
        rw [List.getElem_eraseIdx]
        have hn : ¬j - 1 < p.val := by omega
        simp only [hn, ↓reduceDIte]
        have : j - 1 + 1 = j := by omega
        simpa only [this] using hget
  rw [hmem_erase]
  by_cases hxp : x = L.spineVert p
  · subst hxp; simp
  · simp [hxp]

theorem deleteZeroLegSpine_legs_card {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (p : Fin L.spine.length) (hp : p.val + 1 < L.spine.length) (h0 : (L.legs p).card = 0)
    (j : Fin (deleteZeroLegSpine L p hp h0).spine.length) :
    ((deleteZeroLegSpine L p hp h0).legs j).card =
      if hlt : j.val < p.val then (L.legs ⟨j.val, by omega⟩).card
      else if j.val = p.val then (L.legs ⟨p.val + 1, hp⟩).card + 1
      else (L.legs ⟨j.val + 1, by
        have := deleteZeroLegSpine_spine_length L p hp h0
        have := j.isLt; omega⟩).card := by
  classical
  have hlen : (deleteZeroLegSpine L p hp h0).spine.length = L.spine.length - 1 :=
    deleteZeroLegSpine_spine_length L p hp h0
  have hleg_char : ∀ x : V, x ∈ (deleteZeroLegSpine L p hp h0).legs j ↔
      (deleteZeroLegSpine L p hp h0).IsLeg x ∧
        ((deleteZeroLegSpine L p hp h0).segIdx x).val = j.val := by
    intro x
    rw [CaterpillarLayout.mem_legs, CaterpillarLayout.isLeg_iff_not_isSpine]
    constructor
    · rintro ⟨hseg, hne⟩
      exact ⟨fun hsp ↦ hne (by rw [← hseg, ((deleteZeroLegSpine L p hp h0).isSpine_iff x).mp hsp]),
        congrArg Fin.val hseg⟩
    · rintro ⟨hnsp, hval⟩
      exact ⟨Fin.ext hval,
        fun heq ↦ hnsp (by rw [heq]; exact (deleteZeroLegSpine L p hp h0).isSpine_spineVert j)⟩
  have hL_leg_char : ∀ (q : Fin L.spine.length) (x : V),
      x ∈ L.legs q ↔ L.IsLeg x ∧ (L.segIdx x).val = q.val := by
    intro q x
    rw [L.mem_legs, L.isLeg_iff_not_isSpine]
    constructor
    · rintro ⟨hseg, hne⟩
      exact ⟨fun hsp ↦ hne (by rw [← hseg, (L.isSpine_iff x).mp hsp]), congrArg Fin.val hseg⟩
    · rintro ⟨hnsp, hval⟩
      exact ⟨Fin.ext hval, fun heq ↦ hnsp (by rw [heq]; exact L.isSpine_spineVert q)⟩
  split_ifs with hlt heq
  · have hset : (deleteZeroLegSpine L p hp h0).legs j = L.legs ⟨j.val, by omega⟩ := by
      ext x
      rw [hleg_char, hL_leg_char, deleteZeroLegSpine_isLeg_iff, deleteZeroLegSpine_segIdx_val]
      constructor
      · rintro ⟨rfl | hleg, hval⟩
        · have hsp : (L.segIdx (L.spineVert p)).val = p.val := congrArg Fin.val (L.segIdx_spine p)
          simp only [hsp, lt_self_iff_false, ↓reduceIte] at hval; omega
        · refine ⟨hleg, ?_⟩
          split_ifs at hval <;> omega
      · rintro ⟨hleg, hval⟩
        refine ⟨Or.inr hleg, ?_⟩
        dsimp only at hval
        simp only [hval, hlt, ↓reduceIte]
    rw [hset]
  · have hset : (deleteZeroLegSpine L p hp h0).legs j =
        insert (L.spineVert p) (L.legs ⟨p.val + 1, hp⟩) := by
      ext x
      rw [hleg_char, Finset.mem_insert, hL_leg_char, deleteZeroLegSpine_isLeg_iff,
        deleteZeroLegSpine_segIdx_val]
      constructor
      · rintro ⟨rfl | hleg, hval⟩
        · exact Or.inl rfl
        · right
          refine ⟨hleg, ?_⟩
          dsimp only
          split_ifs at hval with h1 h2
          · omega
          · exfalso
            have hx_eq := deleteZeroLegSpine_eq_spineVert_of_segIdx_eq h0 (Fin.ext h2)
            subst hx_eq
            exact (L.isLeg_iff_not_isSpine _).mp hleg (L.isSpine_spineVert p)
          · omega
      · rintro (rfl | ⟨hleg, hval⟩)
        · refine ⟨Or.inl rfl, ?_⟩
          have hsp : (L.segIdx (L.spineVert p)).val = p.val := congrArg Fin.val (L.segIdx_spine p)
          simp only [hsp, lt_self_iff_false, ↓reduceIte, heq]
        · refine ⟨Or.inr hleg, ?_⟩
          dsimp only at hval
          have hn1 : ¬(L.segIdx x).val < p.val := by omega
          have hn2 : (L.segIdx x).val ≠ p.val := by omega
          simp only [hn1, hn2, ↓reduceIte]
          omega
    have hnotmem : L.spineVert p ∉ L.legs ⟨p.val + 1, hp⟩ := by
      rw [hL_leg_char]; rintro ⟨hleg, -⟩
      exact (L.isLeg_iff_not_isSpine _).mp hleg (L.isSpine_spineVert p)
    rw [hset, Finset.card_insert_of_notMem hnotmem]
  · have hset : (deleteZeroLegSpine L p hp h0).legs j = L.legs ⟨j.val + 1, by omega⟩ := by
      ext x
      rw [hleg_char, hL_leg_char, deleteZeroLegSpine_isLeg_iff, deleteZeroLegSpine_segIdx_val]
      constructor
      · rintro ⟨rfl | hleg, hval⟩
        · have hsp : (L.segIdx (L.spineVert p)).val = p.val := congrArg Fin.val (L.segIdx_spine p)
          simp only [hsp, lt_self_iff_false, ↓reduceIte] at hval; omega
        · refine ⟨hleg, ?_⟩
          dsimp only
          split_ifs at hval <;> omega
      · rintro ⟨hleg, hval⟩
        refine ⟨Or.inr hleg, ?_⟩
        dsimp only at hval
        have hn1 : ¬(L.segIdx x).val < p.val := by omega
        have hn2 : (L.segIdx x).val ≠ p.val := by omega
        simp only [hn1, hn2, ↓reduceIte]
        omega
    rw [hset]

theorem deleteZeroLegSpine_dist {V : Type*} [Fintype V] [DecidableEq V] (L : CaterpillarLayout V)
    (p : Fin L.spine.length) (hp : p.val + 1 < L.spine.length) (h0 : (L.legs p).card = 0)
    {x y : V} (hxy : x ≠ y) :
    let L' := deleteZeroLegSpine L p hp h0
    let u := L.spineVert p
    if x = u then
      L'.toSimpleGraph.dist x y =
        L.toSimpleGraph.dist x y + if (L.segIdx y).val < p.val then 1 else 0
    else if y = u then
      L'.toSimpleGraph.dist x y =
        L.toSimpleGraph.dist x y + if (L.segIdx x).val < p.val then 1 else 0
    else
      L'.toSimpleGraph.dist x y +
        (if ((L.segIdx x).val < p.val ∧ p.val < (L.segIdx y).val) ∨
            ((L.segIdx y).val < p.val ∧ p.val < (L.segIdx x).val) then 1 else 0) =
      L.toSimpleGraph.dist x y := by
  classical
  dsimp only
  set L' := deleteZeroLegSpine L p hp h0
  set u := L.spineVert p
  have hu_seg : (L.segIdx u).val = p.val := congrArg Fin.val (L.segIdx_spine p)
  have hu_not_leg : ¬L.IsLeg u := fun h ↦ (L.isLeg_iff_not_isSpine u).mp h (L.isSpine_spineVert p)
  have hu_leg' : L'.IsLeg u := (deleteZeroLegSpine_isLeg_iff L p hp h0 u).mpr (Or.inl rfl)
  have hne_seg : ∀ z : V, z ≠ u → (L.segIdx z).val ≠ p.val := fun z hz heq ↦
    hz (deleteZeroLegSpine_eq_spineVert_of_segIdx_eq h0 (Fin.ext heq))
  by_cases hxu : x = u
  · subst hxu
    simp only [↓reduceIte]
    rw [L'.dist_toSimpleGraph hxy, L.dist_toSimpleGraph hxy]
    have hyne : (L.segIdx y).val ≠ p.val := hne_seg y hxy.symm
    have hyleg : L'.IsLeg y ↔ L.IsLeg y := by
      rw [show L' = deleteZeroLegSpine L p hp h0 from rfl, deleteZeroLegSpine_isLeg_iff]
      simp [show y ≠ L.spineVert p from hxy.symm]
    simp only [hu_leg', hu_not_leg, hyleg, ↓reduceIte]
    rw [show L' = deleteZeroLegSpine L p hp h0 from rfl, deleteZeroLegSpine_segIdx_val,
      deleteZeroLegSpine_segIdx_val]
    simp only [hu_seg, lt_self_iff_false, ↓reduceIte, hyne]
    split_ifs <;> omega
  · by_cases hyu : y = u
    · subst hyu
      simp only [hxu, ↓reduceIte]
      rw [L'.dist_toSimpleGraph hxy, L.dist_toSimpleGraph hxy]
      have hxne : (L.segIdx x).val ≠ p.val := hne_seg x hxy
      have hxleg : L'.IsLeg x ↔ L.IsLeg x := by
        rw [show L' = deleteZeroLegSpine L p hp h0 from rfl, deleteZeroLegSpine_isLeg_iff]
        simp [show x ≠ L.spineVert p from hxy]
      simp only [hu_leg', hu_not_leg, hxleg, ↓reduceIte]
      rw [show L' = deleteZeroLegSpine L p hp h0 from rfl, deleteZeroLegSpine_segIdx_val,
        deleteZeroLegSpine_segIdx_val]
      simp only [hu_seg, lt_self_iff_false, ↓reduceIte, hxne]
      split_ifs <;> omega
    · simp only [hxu, hyu, ↓reduceIte]
      rw [L'.dist_toSimpleGraph hxy, L.dist_toSimpleGraph hxy]
      simp only [L', deleteZeroLegSpine_segIdx_val, deleteZeroLegSpine_isLeg_iff]
      have hxne : (L.segIdx x).val ≠ p.val := hne_seg x hxu
      have hyne : (L.segIdx y).val ≠ p.val := hne_seg y hyu
      have hxleg : (x = L.spineVert p ∨ L.IsLeg x) ↔ L.IsLeg x := by
        simp [show x ≠ L.spineVert p from hxu]
      have hyleg : (y = L.spineVert p ∨ L.IsLeg y) ↔ L.IsLeg y := by
        simp [show y ≠ L.spineVert p from hyu]
      simp only [hxne, hyne, hxleg, hyleg, ↓reduceIte]
      split_ifs <;> omega

/-- Swap segments `i` and `j` of a caterpillar layout `L`. -/
def swapSegs {V : Type*} (L : CaterpillarLayout V) (i j : Fin L.spine.length) :
    CaterpillarLayout V :=
  let σ := Equiv.swap i j
  let sp' := List.ofFn fun t : Fin L.spine.length ↦ L.spineVert (σ t)
  { spine := sp'
    segIdx := fun x ↦ ⟨(σ (L.segIdx x)).val, by rw [List.length_ofFn]; exact (σ _).isLt⟩
    spine_ne_nil := by
      intro h
      have hlen : sp'.length = 0 := by rw [h]; rfl
      have hlen2 : sp'.length = L.spine.length := List.length_ofFn
      have := L.spine_length_pos; omega
    spine_nodup := by
      rw [List.nodup_iff_injective_get]
      intro a b hab
      have hlen : sp'.length = L.spine.length := List.length_ofFn
      simp only [sp', List.get_eq_getElem, List.getElem_ofFn] at hab
      have h1 : (⟨a.val, by have := a.isLt; omega⟩ : Fin L.spine.length) =
          ⟨b.val, by have := b.isLt; omega⟩ :=
        σ.injective (L.spineVert_injective hab)
      have hval : a.val = b.val := Fin.mk.inj h1
      exact Fin.ext hval
    segIdx_spine := fun t ↦ by
      apply Fin.ext
      have hlen : sp'.length = L.spine.length := List.length_ofFn
      have ht : t.val < L.spine.length := by have := t.isLt; omega
      have hget : sp'.get t = L.spineVert (σ ⟨t.val, ht⟩) := by
        dsimp only [sp']; rw [List.get_eq_getElem, List.getElem_ofFn]
      change (σ (L.segIdx (sp'.get t))).val = t.val
      rw [hget, CaterpillarLayout.spineVert_eq_get, L.segIdx_spine]
      simp [σ] }

theorem swapSegs_spine_length {V : Type*} (L : CaterpillarLayout V) (i j : Fin L.spine.length) :
    (swapSegs L i j).spine.length = L.spine.length := by
  unfold swapSegs; dsimp only; exact List.length_ofFn

theorem swapSegs_segIdx_val {V : Type*} (L : CaterpillarLayout V) (i j : Fin L.spine.length)
    (x : V) :
    ((swapSegs L i j).segIdx x).val = (Equiv.swap i j (L.segIdx x)).val := by
  unfold swapSegs; rfl

theorem swapSegs_isLeg_iff {V : Type*} (L : CaterpillarLayout V) (i j : Fin L.spine.length)
    (x : V) :
    (swapSegs L i j).IsLeg x ↔ L.IsLeg x := by
  rw [CaterpillarLayout.isLeg_iff_not_isSpine, CaterpillarLayout.isLeg_iff_not_isSpine,
    CaterpillarLayout.isSpine_iff_mem_spine, CaterpillarLayout.isSpine_iff_mem_spine]
  have hmem : x ∈ (swapSegs L i j).spine ↔ x ∈ L.spine := by
    change x ∈ List.ofFn (fun t : Fin L.spine.length ↦ L.spineVert (Equiv.swap i j t)) ↔ x ∈ L.spine
    rw [List.mem_ofFn, List.mem_iff_get]
    constructor
    · rintro ⟨t, rfl⟩; exact ⟨Equiv.swap i j t, rfl⟩
    · rintro ⟨t, rfl⟩
      exact ⟨Equiv.swap i j t, by rw [CaterpillarLayout.spineVert_eq_get]; simp⟩
  rw [hmem]

theorem swapSegs_legs_card {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i j : Fin L.spine.length) (t : Fin (swapSegs L i j).spine.length) :
    ((swapSegs L i j).legs t).card =
      (L.legs (Equiv.swap i j (finCongr (swapSegs_spine_length L i j) t))).card := by
  classical
  set t0 : Fin L.spine.length := finCongr (swapSegs_spine_length L i j) t
  have hset : (swapSegs L i j).legs t = L.legs (Equiv.swap i j t0) := by
    ext x
    rw [CaterpillarLayout.mem_legs, CaterpillarLayout.mem_legs]
    have hleg_iff : ∀ (M : CaterpillarLayout V) (q : Fin M.spine.length),
        (M.segIdx x = q ∧ x ≠ M.spineVert q) ↔ M.IsLeg x ∧ (M.segIdx x).val = q.val := by
      intro M q
      rw [M.isLeg_iff_not_isSpine]
      constructor
      · rintro ⟨hs, hn⟩
        exact ⟨fun hsp ↦ hn (by rw [← hs, (M.isSpine_iff x).mp hsp]), congrArg Fin.val hs⟩
      · rintro ⟨hn, hv⟩
        exact ⟨Fin.ext hv, fun heq ↦ hn (by rw [heq]; exact M.isSpine_spineVert q)⟩
    rw [hleg_iff, hleg_iff, swapSegs_isLeg_iff, swapSegs_segIdx_val]
    refine and_congr_right fun _ ↦ ?_
    constructor
    · intro h
      have hfin : Equiv.swap i j (L.segIdx x) = t0 := Fin.ext h
      have h2 := congrArg (Equiv.swap i j) hfin
      simp only [Equiv.swap_apply_self] at h2
      exact congrArg Fin.val h2
    · intro h
      have hfin : L.segIdx x = Equiv.swap i j t0 := Fin.ext h
      rw [hfin]; simp [t0]
  rw [hset]

theorem swapSegs_segVerts {V : Type*} [Fintype V] (L : CaterpillarLayout V)
    (i j : Fin L.spine.length) (t : Fin (swapSegs L i j).spine.length) :
    (swapSegs L i j).segVerts t =
      L.segVerts (Equiv.swap i j (finCongr (swapSegs_spine_length L i j) t)) := by
  classical
  set t0 : Fin L.spine.length := finCongr (swapSegs_spine_length L i j) t
  ext x
  rw [CaterpillarLayout.mem_segVerts, CaterpillarLayout.mem_segVerts]
  constructor
  · intro h
    have hval : ((swapSegs L i j).segIdx x).val = t0.val := congrArg Fin.val h
    rw [swapSegs_segIdx_val] at hval
    have hfin : Equiv.swap i j (L.segIdx x) = t0 := Fin.ext hval
    have h2 := congrArg (Equiv.swap i j) hfin
    simpa only [Equiv.swap_apply_self] using h2
  · intro h
    apply Fin.ext
    rw [swapSegs_segIdx_val, h]
    simp [t0]

theorem swapSegs_numCliqueSegs {V : Type*} [Fintype V] {r : ℕ}
    (L : CaterpillarLayout (V ⊕ Fin r)) (i j : Fin L.spine.length) :
    numCliqueSegs (swapSegs L i j) = numCliqueSegs L := by
  classical
  rw [numCliqueSegs_eq, numCliqueSegs_eq]
  have hlen := swapSegs_spine_length L i j
  let e : Fin (swapSegs L i j).spine.length ≃ Fin L.spine.length :=
    (finCongr hlen).trans (Equiv.swap i j)
  refine Finset.card_bij (fun t _ ↦ e t) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
    intro x hx
    exact ht x (by rw [swapSegs_segVerts]; exact hx)
  · intro t ht
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
    refine ⟨e.symm t, ?_, e.apply_symm_apply t⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    intro x hx
    rw [swapSegs_segVerts] at hx
    have hidx : Equiv.swap i j (finCongr hlen (e.symm t)) = t := e.apply_symm_apply t
    rw [hidx] at hx
    exact ht x hx

/-! ### Forward direction of `thm:gec-NP-hardness` -/

/-- **Forward direction of Theorem `thm:gec-NP-hardness`** (`main.tex:755-837`):
given `Δ ≥ 2`, a graph `G` on `V` (`n = |V| ≥ 1`), and a partition `S ⊆ V` with at least `k`
crossing edges, there is a degree-`Δ` caterpillar `C` on `V ⊕ Fin (gicR Δ n)` with
`graphCost (embedG G (gicR Δ n))ᶜ C + k * gicEll n ≤ fullCliqueCost Δ (n + gicR Δ n)`. -/
theorem gic_forward_core {V : Type*} [Fintype V] [DecidableEq V] {Δ k : ℕ} (hΔ : 2 ≤ Δ)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 1 ≤ Fintype.card V)
    (S : Finset V) (hcut : k ≤ (G.interedges S Sᶜ).card) :
    ∃ C : SimpleGraph (V ⊕ Fin (gicR Δ (Fintype.card V))),
      IsDegreeCaterpillar Δ C ∧
      graphCost (embedG G (gicR Δ (Fintype.card V)))ᶜ C + k * gicEll (Fintype.card V) ≤
        fullCliqueCost Δ (Fintype.card V + gicR Δ (Fintype.card V)) := by
  classical
  set n := Fintype.card V
  set ℓ := gicEll n
  set r := gicR Δ n
  set N := n + r
  have hℓ : 1 ≤ ℓ := gicEll_pos n
  have hr : r = ℓ * (Δ - 1) + 2 := gicR_eq Δ n
  have hN : Δ + 2 ≤ N := by
    have : 1 * (Δ - 1) ≤ ℓ * (Δ - 1) := Nat.mul_le_mul_right _ hℓ
    omega
  let L0 := canonicalFullCliqueLayout Δ N hΔ hN
  -- Sort Fin N by non-decreasing segment index of L0
  let rel : Fin N → Fin N → Bool :=
    fun a b ↦ decide ((L0.segIdx a).val ≤ (L0.segIdx b).val)
  let l := (List.finRange N).mergeSort rel
  have hperm : l.Perm (List.finRange N) := List.mergeSort_perm _ _
  have hlen_l : l.length = N := by rw [hperm.length_eq, List.length_finRange]
  have hnd_l : l.Nodup := hperm.nodup_iff.mpr (List.nodup_finRange N)
  let segRankFun : Fin N → Fin N := fun p ↦ l[p.val]'(by omega)
  have hsegRank_inj : Function.Injective segRankFun := fun a b hab ↦ by
    have hinj := List.nodup_iff_injective_getElem.mp hnd_l
    have h1 : (⟨a.val, by omega⟩ : Fin l.length) = ⟨b.val, by omega⟩ :=
      hinj (by simpa only [segRankFun] using hab)
    have hv : a.val = b.val := Fin.mk.inj h1
    exact Fin.ext hv
  let segRank : Fin N ≃ Fin N :=
    Equiv.ofBijective segRankFun
      ((Fintype.bijective_iff_injective_and_card segRankFun).mpr ⟨hsegRank_inj, rfl⟩)
  have hsegRank_mono : ∀ p q : Fin N, p.val ≤ q.val →
      (L0.segIdx (segRank p)).val ≤ (L0.segIdx (segRank q)).val := by
    intro p q hpq
    have hsorted : l.Pairwise (fun a b ↦ rel a b = true) :=
      List.pairwise_mergeSort (le := rel)
        (fun a b c hab hbc ↦ by simp only [rel, decide_eq_true_eq] at hab hbc ⊢; omega)
        (fun a b ↦ by simp only [rel, Bool.or_eq_true, decide_eq_true_eq]; omega)
        (List.finRange N)
    by_cases hlt : p.val < q.val
    · have hpair := (List.pairwise_iff_getElem.mp hsorted) p.val q.val (by omega) (by omega) hlt
      have hpair' : (L0.segIdx l[p.val]).val ≤ (L0.segIdx l[q.val]).val := by
        simpa only [rel, decide_eq_true_eq] using hpair
      exact hpair'
    · have heq : p = q := Fin.ext (by omega)
      rw [heq]
  -- Bijection φ : Fin N ≃ V ⊕ Fin r placing S in [0, s1), Fin r in [s1, s1+r), Sᶜ in [s1+r, N)
  set s1 := S.card
  have hs1_le : s1 ≤ n := Finset.card_le_univ S
  let e1 : Fin s1 ≃ {v : V // v ∈ S} := (Fintype.equivFinOfCardEq (by simp [s1])).symm
  let e2 : Fin (n - s1) ≃ {v : V // v ∈ (Sᶜ : Finset V)} :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, Finset.card_compl])).symm
  let φ_fun : Fin N → V ⊕ Fin r := fun p ↦
    if h1 : p.val < s1 then Sum.inl (e1 ⟨p.val, h1⟩).1
    else if h2 : p.val < s1 + r then Sum.inr ⟨p.val - s1, by omega⟩
    else Sum.inl (e2 ⟨p.val - (s1 + r), by omega⟩).1
  have hφ_inj : Function.Injective φ_fun := by
    intro p q hpq
    dsimp only [φ_fun] at hpq
    by_cases h1p : p.val < s1
    · simp only [h1p, ↓reduceDIte] at hpq
      by_cases h1q : q.val < s1
      · simp only [h1q, ↓reduceDIte] at hpq
        have hsub : e1 ⟨p.val, h1p⟩ = e1 ⟨q.val, h1q⟩ := Subtype.ext (Sum.inl.inj hpq)
        have hv : p.val = q.val := Fin.mk.inj (e1.injective hsub)
        exact Fin.ext hv
      · simp only [h1q, ↓reduceDIte] at hpq
        by_cases h2q : q.val < s1 + r
        · simp only [h2q, ↓reduceDIte] at hpq
          cases hpq
        · simp only [h2q, ↓reduceDIte] at hpq
          exfalso
          have h1m := (e1 ⟨p.val, h1p⟩).2
          have h2m := (e2 ⟨q.val - (s1 + r), by omega⟩).2
          rw [Sum.inl.inj hpq] at h1m
          exact (Finset.mem_compl.mp h2m) h1m
    · simp only [h1p, ↓reduceDIte] at hpq
      by_cases h2p : p.val < s1 + r
      · simp only [h2p, ↓reduceDIte] at hpq
        by_cases h1q : q.val < s1
        · simp only [h1q, ↓reduceDIte] at hpq; cases hpq
        · simp only [h1q, ↓reduceDIte] at hpq
          by_cases h2q : q.val < s1 + r
          · simp only [h2q, ↓reduceDIte] at hpq
            have hval := congrArg Fin.val (Sum.inr.inj hpq)
            dsimp only at hval
            exact Fin.ext (by omega)
          · simp only [h2q, ↓reduceDIte] at hpq; cases hpq
      · simp only [h2p, ↓reduceDIte] at hpq
        by_cases h1q : q.val < s1
        · simp only [h1q, ↓reduceDIte] at hpq
          exfalso
          have h1m := (e1 ⟨q.val, h1q⟩).2
          have h2m := (e2 ⟨p.val - (s1 + r), by omega⟩).2
          rw [← Sum.inl.inj hpq] at h1m
          exact (Finset.mem_compl.mp h2m) h1m
        · simp only [h1q, ↓reduceDIte] at hpq
          by_cases h2q : q.val < s1 + r
          · simp only [h2q, ↓reduceDIte] at hpq; cases hpq
          · simp only [h2q, ↓reduceDIte] at hpq
            have hsub : e2 ⟨p.val - (s1 + r), by omega⟩ = e2 ⟨q.val - (s1 + r), by omega⟩ :=
              Subtype.ext (Sum.inl.inj hpq)
            have hval := congrArg Fin.val (e2.injective hsub)
            dsimp only at hval
            exact Fin.ext (by omega)
  have hcard_V' : Fintype.card (V ⊕ Fin r) = N := by simp [N, n]
  let φ : Fin N ≃ V ⊕ Fin r :=
    Equiv.ofBijective φ_fun ((Fintype.bijective_iff_injective_and_card φ_fun).mpr
      ⟨hφ_inj, by rw [Fintype.card_fin, hcard_V']⟩)
  let e : Fin N ≃ V ⊕ Fin r := segRank.symm.trans φ
  let L := L0.mapEquiv e
  refine ⟨L.toSimpleGraph, ?_, ?_⟩
  · -- L.toSimpleGraph is isomorphic to L0.toSimpleGraph, which is a degree-Δ caterpillar
    have hL0_deg : IsDegreeCaterpillar Δ L0.toSimpleGraph :=
      L0.toSimpleGraph_isDegreeCaterpillar (canonicalFullCliqueLayout_hasMaxDegree Δ N hΔ hN)
        (Or.inl (by omega))
    exact (isDegreeCaterpillar_iso (L0.mapEquivIso e)).mp hL0_deg
  · -- Compute graphCost ⊤ L = fullCliqueCost Δ N and lower-bound graphCost (embedG G r) L ≥ k * ℓ
    have htop_eq :
        graphCost (⊤ : SimpleGraph (V ⊕ Fin r)) L.toSimpleGraph = fullCliqueCost Δ N := by
      rw [← graphCost_top_eq_of_iso (L0.mapEquivIso e)]
      exact graphCost_top_canonicalFullCliqueLayout Δ N hΔ hN
    have hadd := graphCost_compl_embedG_add G r L.toSimpleGraph
    rw [htop_eq] at hadd
    -- Show every u ∈ S and v ∈ Sᶜ satisfy dist_L (inl u) (inl v) ≥ ℓ
    have hφ_S : ∀ u ∈ S, (φ.symm (Sum.inl u)).val < s1 := by
      intro u hu
      have hpre : φ ⟨(e1.symm ⟨u, hu⟩).val, by have := (e1.symm ⟨u, hu⟩).isLt; omega⟩ =
          Sum.inl u := by
        change φ_fun _ = Sum.inl u
        dsimp only [φ_fun]
        have hlt : (e1.symm ⟨u, hu⟩).val < s1 := (e1.symm ⟨u, hu⟩).isLt
        simp only [hlt, ↓reduceDIte]
        have heq : (⟨(e1.symm ⟨u, hu⟩).val, hlt⟩ : Fin s1) = e1.symm ⟨u, hu⟩ := Fin.ext rfl
        rw [heq, Equiv.apply_symm_apply]
      have hsym := congrArg φ.symm hpre
      rw [Equiv.symm_apply_apply] at hsym
      rw [← hsym]
      exact (e1.symm ⟨u, hu⟩).isLt
    have hφ_Sc : ∀ v ∈ (Sᶜ : Finset V), s1 + r ≤ (φ.symm (Sum.inl v)).val := by
      intro v hv
      have hpre : φ ⟨s1 + r + (e2.symm ⟨v, hv⟩).val, by
          have := (e2.symm ⟨v, hv⟩).isLt; omega⟩ = Sum.inl v := by
        change φ_fun _ = Sum.inl v
        dsimp only [φ_fun]
        have hn1 : ¬s1 + r + (e2.symm ⟨v, hv⟩).val < s1 := by omega
        have hn2 : ¬s1 + r + (e2.symm ⟨v, hv⟩).val < s1 + r := by omega
        simp only [hn1, hn2, ↓reduceDIte]
        have heq : (⟨s1 + r + (e2.symm ⟨v, hv⟩).val - (s1 + r), by
            have := (e2.symm ⟨v, hv⟩).isLt; omega⟩ : Fin (n - s1)) = e2.symm ⟨v, hv⟩ :=
          Fin.ext (by dsimp only; omega)
        rw [heq, Equiv.apply_symm_apply]
      have hsym := congrArg φ.symm hpre
      rw [Equiv.symm_apply_apply] at hsym
      rw [← hsym]
      dsimp only; omega
    have hdist_cut : ∀ u ∈ S, ∀ v ∈ (Sᶜ : Finset V),
        ℓ ≤ L.toSimpleGraph.dist (Sum.inl u) (Sum.inl v) := by
      intro u hu v hv
      set pu := φ.symm (Sum.inl u)
      set pv := φ.symm (Sum.inl v)
      have hpu : pu.val < s1 := hφ_S u hu
      have hpv : s1 + r ≤ pv.val := hφ_Sc v hv
      set ju := L0.segIdx (segRank pu)
      set jv := L0.segIdx (segRank pv)
      have hju_le_jv : ju.val ≤ jv.val := hsegRank_mono pu pv (by omega)
      -- Count vertices in segments ju .. jv: must cover all of [pu, pv], hence ≥ r + 2 vertices!
      have hsub : (Finset.univ.filter fun p : Fin N ↦ pu.val ≤ p.val ∧ p.val ≤ pv.val).image
            segRank ⊆
          Finset.univ.filter fun x : Fin N ↦
            ju.val ≤ (L0.segIdx x).val ∧ (L0.segIdx x).val ≤ jv.val := by
        intro x hx
        rw [Finset.mem_image] at hx
        rcases hx with ⟨p, hp, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨hsegRank_mono pu p hp.1, hsegRank_mono p pv hp.2⟩
      have hcard_lhs : r + 2 ≤
          ((Finset.univ.filter fun p : Fin N ↦ pu.val ≤ p.val ∧ p.val ≤ pv.val).image
            segRank).card := by
        rw [Finset.card_image_of_injective _ segRank.injective]
        have hbij : (Finset.univ.filter fun p : Fin N ↦ pu.val ≤ p.val ∧ p.val ≤ pv.val).card =
            pv.val + 1 - pu.val := by
          refine (Finset.card_bij (fun (p : Fin N) _ ↦ p.val) ?_
            (fun _ _ _ _ h ↦ Fin.ext h) ?_).trans (Nat.card_Ico pu.val (pv.val + 1))
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            exact Finset.mem_Ico.mpr ⟨hp.1, by omega⟩
          · intro b hb
            rw [Finset.mem_Ico] at hb
            refine ⟨⟨b, by have := pv.isLt; omega⟩, ?_, rfl⟩
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
        omega
      have hcard_rhs :
          (Finset.univ.filter fun x : Fin N ↦
            ju.val ≤ (L0.segIdx x).val ∧ (L0.segIdx x).val ≤ jv.val).card ≤
          (jv.val - ju.val + 1) * (Δ - 1) + 2 := by
        -- Fiberwise over j ∈ [ju, jv]: at most 2 endpoints have size ≤ Δ, interior have size Δ - 1
        have hfib : (Finset.univ.filter fun x : Fin N ↦
              ju.val ≤ (L0.segIdx x).val ∧ (L0.segIdx x).val ≤ jv.val).card =
            ∑ j ∈ Finset.univ.filter (fun j : Fin L0.spine.length ↦
                ju.val ≤ j.val ∧ j.val ≤ jv.val),
              (L0.segVerts j).card := by
          rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to (g := L0.segIdx)
            (t := Finset.univ.filter fun j : Fin L0.spine.length ↦
              ju.val ≤ j.val ∧ j.val ≤ jv.val)]
          · refine Finset.sum_congr rfl fun j hj ↦ ?_
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
            have hset : (Finset.univ.filter fun x : Fin N ↦
                ju.val ≤ (L0.segIdx x).val ∧ (L0.segIdx x).val ≤ jv.val).filter
                (fun x ↦ L0.segIdx x = j) = L0.segVerts j := by
              ext x
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, L0.mem_segVerts]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨by rw [h]; exact hj, h⟩⟩
            rw [hset, Finset.sum_const, smul_eq_mul, mul_one]
          · intro x hx
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
            exact hx
        rw [hfib]
        have hseg_le : ∀ j : Fin L0.spine.length, (L0.segVerts j).card ≤
            (Δ - 1) + (if j.val = 0 then 1 else 0) +
              (if j.val + 1 < L0.spine.length then 0 else 1) := by
          intro j
          rw [canonicalFullCliqueLayout_segVerts_card]
          have hrem : (N - 3) % (Δ - 1) < Δ - 1 := Nat.mod_lt _ (by omega)
          split_ifs <;> omega
        let J : Finset (Fin L0.spine.length) :=
          Finset.univ.filter fun j ↦ ju.val ≤ j.val ∧ j.val ≤ jv.val
        have hJ_card : J.card = jv.val + 1 - ju.val := by
          refine (Finset.card_bij (fun (j : Fin L0.spine.length) _ ↦ j.val) ?_
            (fun _ _ _ _ h ↦ Fin.ext h) ?_).trans (Nat.card_Ico ju.val (jv.val + 1))
          · intro j hj
            simp only [J, Finset.mem_filter, Finset.mem_univ, true_and] at hj
            exact Finset.mem_Ico.mpr ⟨hj.1, by omega⟩
          · intro b hb
            rw [Finset.mem_Ico] at hb
            refine ⟨⟨b, by have := jv.isLt; omega⟩, ?_, rfl⟩
            simp only [J, Finset.mem_filter, Finset.mem_univ, true_and]; omega
        have hsum_le : ∑ j ∈ J, (L0.segVerts j).card ≤
            ∑ j ∈ J, ((Δ - 1) + (if j.val = 0 then 1 else 0) +
              (if j.val + 1 < L0.spine.length then 0 else 1)) :=
          Finset.sum_le_sum fun j _ ↦ hseg_le j
        simp_rw [Finset.sum_add_distrib] at hsum_le
        have hs1_b : ∑ j ∈ J, (if j.val = 0 then 1 else 0) ≤ 1 := by
          rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
          have hsub1 : J.filter (fun j : Fin L0.spine.length ↦ j.val = 0) ⊆
              {⟨0, L0.spine_length_pos⟩} := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_singleton] at hj ⊢
            exact Fin.ext hj.2
          exact (Finset.card_le_card hsub1).trans (by simp)
        have hs2_b : ∑ j ∈ J, (if j.val + 1 < L0.spine.length then 0 else 1) ≤ 1 := by
          have hflip : ∀ j ∈ J, (if j.val + 1 < L0.spine.length then 0 else 1) =
              if j.val = L0.spine.length - 1 then 1 else 0 := fun j _ ↦ by
            have := j.isLt; split_ifs <;> omega
          rw [Finset.sum_congr rfl hflip, ← Finset.sum_filter, Finset.sum_const, smul_eq_mul,
            mul_one]
          have hsub1 : J.filter (fun j : Fin L0.spine.length ↦ j.val = L0.spine.length - 1) ⊆
              {⟨L0.spine.length - 1, Nat.sub_lt L0.spine_length_pos (by omega)⟩} := by
            intro j hj
            simp only [Finset.mem_filter, Finset.mem_singleton] at hj ⊢
            exact Fin.ext hj.2
          exact (Finset.card_le_card hsub1).trans (by simp)
        have hJ_card' : J.card = jv.val - ju.val + 1 := by omega
        have hconst : ∑ _j ∈ J, (Δ - 1) = (jv.val - ju.val + 1) * (Δ - 1) := by
          rw [Finset.sum_const, smul_eq_mul, hJ_card']
        change ∑ j ∈ J, (L0.segVerts j).card ≤ (jv.val - ju.val + 1) * (Δ - 1) + 2
        omega
      have hcard_le := Finset.card_le_card hsub
      have hgap : ℓ ≤ jv.val - ju.val := by
        -- r + 2 = ℓ*(Δ-1) + 4 ≤ (jv - ju + 1)*(Δ-1) + 2, so ℓ*(Δ-1) + 2 ≤ (jv - ju + 1)*(Δ-1)
        by_contra hlt
        have hle1 : jv.val - ju.val + 1 ≤ ℓ := by omega
        have hmul : (jv.val - ju.val + 1) * (Δ - 1) ≤ ℓ * (Δ - 1) :=
          Nat.mul_le_mul_right _ hle1
        omega
      -- Now relate L.dist (inl u) (inl v) = L0.dist (segRank pu) (segRank pv) ≥ jv - ju ≥ ℓ
      have hne_uv : (Sum.inl u : V ⊕ Fin r) ≠ Sum.inl v := fun h ↦
        (Finset.mem_compl.mp hv) (Sum.inl.inj h ▸ hu)
      have hdist_eq : L.toSimpleGraph.dist (Sum.inl u) (Sum.inl v) =
          L0.toSimpleGraph.dist (segRank pu) (segRank pv) := by
        have h1 : e (segRank pu) = Sum.inl u := by simp [e, pu]
        have h2 : e (segRank pv) = Sum.inl v := by simp [e, pv]
        rw [← h1, ← h2]
        exact L0.dist_mapEquiv e (segRank pu) (segRank pv)
      rw [hdist_eq, L0.dist_toSimpleGraph (fun h ↦ hne_uv (by
        have h1 : e (segRank pu) = Sum.inl u := by simp [e, pu]
        have h2 : e (segRank pv) = Sum.inl v := by simp [e, pv]
        rw [← h1, ← h2, h]))]
      change ℓ ≤ Int.natAbs ((ju.val : ℤ) - (jv.val : ℤ)) + _ + _
      omega
    -- Sum over cut edges to get k * ℓ ≤ graphCost (embedG G r) L.toSimpleGraph
    have hcost_ge : k * ℓ ≤ graphCost (embedG G r) L.toSimpleGraph := by
      have h2 := two_mul_graphCost (embedG G r) L.toSimpleGraph
      -- Each (u, v) ∈ G.interedges S Sᶜ contributes both (inl u, inl v) and (inl v, inl u)
      have hcut_sum : 2 * ((G.interedges S Sᶜ).card * ℓ) ≤
          ∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
            if (embedG G r).Adj x y then L.toSimpleGraph.dist x y else 0 := by
        have hsplit_pair :
            (∑ x : V ⊕ Fin r, ∑ y : V ⊕ Fin r,
              if (embedG G r).Adj x y then L.toSimpleGraph.dist x y else 0) =
            ∑ p : (V ⊕ Fin r) × (V ⊕ Fin r),
              if (embedG G r).Adj p.1 p.2 then L.toSimpleGraph.dist p.1 p.2 else 0 :=
          (Fintype.sum_prod_type (fun p : (V ⊕ Fin r) × (V ⊕ Fin r) ↦
            if (embedG G r).Adj p.1 p.2 then L.toSimpleGraph.dist p.1 p.2 else 0)).symm
        rw [hsplit_pair]
        let A₁ : Finset ((V ⊕ Fin r) × (V ⊕ Fin r)) :=
          (G.interedges S Sᶜ).image fun p ↦ (Sum.inl p.1, Sum.inl p.2)
        let A₂ : Finset ((V ⊕ Fin r) × (V ⊕ Fin r)) :=
          (G.interedges S Sᶜ).image fun p ↦ (Sum.inl p.2, Sum.inl p.1)
        have hdisj : Disjoint A₁ A₂ := by
          rw [Finset.disjoint_left]
          intro q hq1 hq2
          rw [Finset.mem_image] at hq1 hq2
          rcases hq1 with ⟨p1, hp1, rfl⟩
          rcases hq2 with ⟨p2, hp2, heq⟩
          rw [Prod.mk.injEq] at heq
          have hu : p1.1 = p2.2 := (Sum.inl.inj heq.1).symm
          have h1 : p1.1 ∈ S := by
            rw [SimpleGraph.interedges_def, Finset.mem_filter, Finset.mem_product] at hp1
            exact hp1.1.1
          have h2 : p2.2 ∈ Sᶜ := by
            rw [SimpleGraph.interedges_def, Finset.mem_filter, Finset.mem_product] at hp2
            exact hp2.1.2
          rw [hu] at h1
          exact (Finset.mem_compl.mp h2) h1
        have hge1 : (G.interedges S Sᶜ).card * ℓ ≤
            ∑ q ∈ A₁, if (embedG G r).Adj q.1 q.2 then L.toSimpleGraph.dist q.1 q.2 else 0 := by
          rw [Finset.sum_image (fun a _ b _ h ↦ by
            rw [Prod.mk.injEq] at h; exact Prod.ext (Sum.inl.inj h.1) (Sum.inl.inj h.2))]
          calc
            (G.interedges S Sᶜ).card * ℓ = ∑ _p ∈ G.interedges S Sᶜ, ℓ := by simp
            _ ≤ ∑ p ∈ G.interedges S Sᶜ,
                  if (embedG G r).Adj (Sum.inl p.1) (Sum.inl p.2) then
                    L.toSimpleGraph.dist (Sum.inl p.1) (Sum.inl p.2) else 0 := by
                refine Finset.sum_le_sum fun p hp ↦ ?_
                rw [SimpleGraph.interedges_def, Finset.mem_filter, Finset.mem_product] at hp
                rcases hp with ⟨⟨h1, h2⟩, hadj⟩
                have hadj' : (embedG G r).Adj (Sum.inl p.1) (Sum.inl p.2) := hadj
                simp only [hadj', ↓reduceIte]
                exact hdist_cut p.1 h1 p.2 h2
        have hge2 : (G.interedges S Sᶜ).card * ℓ ≤
            ∑ q ∈ A₂, if (embedG G r).Adj q.1 q.2 then L.toSimpleGraph.dist q.1 q.2 else 0 := by
          rw [Finset.sum_image (fun a _ b _ h ↦ by
            rw [Prod.mk.injEq] at h; exact Prod.ext (Sum.inl.inj h.2) (Sum.inl.inj h.1))]
          calc
            (G.interedges S Sᶜ).card * ℓ = ∑ _p ∈ G.interedges S Sᶜ, ℓ := by simp
            _ ≤ ∑ p ∈ G.interedges S Sᶜ,
                  if (embedG G r).Adj (Sum.inl p.2) (Sum.inl p.1) then
                    L.toSimpleGraph.dist (Sum.inl p.2) (Sum.inl p.1) else 0 := by
                refine Finset.sum_le_sum fun p hp ↦ ?_
                rw [SimpleGraph.interedges_def, Finset.mem_filter, Finset.mem_product] at hp
                rcases hp with ⟨⟨h1, h2⟩, hadj⟩
                have hadj' : (embedG G r).Adj (Sum.inl p.2) (Sum.inl p.1) := hadj.symm
                simp only [hadj', ↓reduceIte, SimpleGraph.dist_comm]
                exact hdist_cut p.1 h1 p.2 h2
        have hunion :
            (∑ q ∈ A₁ ∪ A₂,
              if (embedG G r).Adj q.1 q.2 then L.toSimpleGraph.dist q.1 q.2 else 0) ≤
            ∑ p : (V ⊕ Fin r) × (V ⊕ Fin r),
              if (embedG G r).Adj p.1 p.2 then L.toSimpleGraph.dist p.1 p.2 else 0 :=
          Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
        rw [Finset.sum_union hdisj] at hunion
        omega
      have hmul : k * ℓ ≤ (G.interedges S Sᶜ).card * ℓ := Nat.mul_le_mul_right ℓ hcut
      omega
    omega

end

end Papers.arxiv_2608_24510
