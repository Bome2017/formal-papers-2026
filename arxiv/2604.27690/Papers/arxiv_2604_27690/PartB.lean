module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hirotaka Yoneda, Masataka Yoneda, "Online
   Coloring for Graphs of Large Odd Girth", arXiv:2604.27690, https://arxiv.org/abs/2604.27690.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_27690.GroupColoring
public import Papers.arxiv_2604_27690.PartBMerge
public import Papers.arxiv_2604_27690.Subroutine

import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Generalized Part B Reduction (Algorithm `alg:main-0.4` and Lemma `lem:general-b`)

This module formalizes the core merging reduction of H. Yoneda and M. Yoneda,
*Online Coloring for Graphs of Large Odd Girth* (`arXiv:2604.27690`, Sections 4.4–4.5 and 5.1):
given any real parameter `Δ ≥ 1`, any deterministic online group coloring algorithm `GC`, and any
deterministic algorithm `S₁` for the `(6 * r* / Δ, 5 * d* + 14)`-subroutine, `partBAlg Δ S₁ GC`
deterministically solves the `(r*, d*)`-subroutine on graphs with odd girth at least `d* + 5`,
using at most `Δ^2 + 2` extra colors beyond `S₁`.

## Main definitions

* `gcGraph`, `gcGrp`, `gcGraphCons`, `gcGrpCons`: induced online group coloring instance from
  Step 2-a queries.
* `PartBState`, `partBRun`, `partBAlg`: Algorithm `alg:main-0.4` (`main.tex:389-409`), generalized
  to arbitrary real `Δ` and black-box `S₁` and `GC`.

## Main results

* `partB_remark_alg_future`: formalization of Remark `remark:alg-future` (`main.tex:411-413`).
* `partB_bases_evenDiam_le`: generalized Lemma `lem:x2-diameter` (`main.tex:421-423`).
* `partB_centers_dist_ge_three`: generalized Lemma `lem:x2-dist3` (`main.tex:447-449`).
* `partB_baseCount_le`: generalized Lemma `lem:x2-size` (`main.tex:459-461`).
* `partB_inputs_valid`: generalized Lemma `lem:special-valid` (`main.tex:467-469`).
* `partBAlg_spec`, `lem_general_b`: Lemma `lem:general-b` (`main.tex:509-515`).
-/

public section

namespace Papers.arxiv_2604_27690

open SimpleGraph

/-! ### 1. Online Group Coloring Graph Bridge and Part B State Machine -/

/-- The induced graph on the vertices in `gcList` (in arrival order). -/
def gcGraph {V : Type*} (gcList : List (V × ℕ)) (G : SimpleGraph V) :
    SimpleGraph (Fin gcList.length) where
  Adj a b := G.Adj (gcList[a.1]).1 (gcList[b.1]).1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩

/-- The group assignment function on `Fin gcList.length`. -/
def gcGrp {V : Type*} (gcList : List (V × ℕ)) : Fin gcList.length → ℕ :=
  fun a ↦ (gcList[a.1]).2

/-- The induced graph on `prev ++ [cur]`, typed directly on `Fin (prev.length + 1)`. -/
def gcGraphCons {V : Type*} (prev : List (V × ℕ)) (cur : V × ℕ) (G : SimpleGraph V) :
    SimpleGraph (Fin (prev.length + 1)) where
  Adj a b := G.Adj ((prev ++ [cur])[a.1]'(by simp; omega)).1
    ((prev ++ [cur])[b.1]'(by simp; omega)).1
  symm := ⟨fun _ _ h ↦ h.symm⟩
  loopless := ⟨fun _ h ↦ G.loopless.irrefl _ h⟩

/-- Group labels on `prev ++ [cur]`, typed directly on `Fin (prev.length + 1)`. -/
def gcGrpCons {V : Type*} (prev : List (V × ℕ)) (cur : V × ℕ) : Fin (prev.length + 1) → ℕ :=
  fun a ↦ ((prev ++ [cur])[a.1]'(by simp; omega)).2

/-- Prefix of `gcGraph (prev ++ [cur] ++ rest) G` at index `prev.length` equals `gcGraphCons`. -/
theorem prefixGraph_gcGraph_eq {V : Type*} (prev rest : List (V × ℕ)) (cur : V × ℕ)
    (G : SimpleGraph V) (hq : prev.length < (prev ++ [cur] ++ rest).length) :
    prefixGraph (gcGraph (prev ++ [cur] ++ rest) G) prev.length hq = gcGraphCons prev cur G := by
  ext a b
  rw [prefixGraph_adj]
  simp only [gcGraph, gcGraphCons]
  have ha : a.1 < (prev ++ [cur]).length := by simp; omega
  have hb : b.1 < (prev ++ [cur]).length := by simp; omega
  rw [List.getElem_append_left ha, List.getElem_append_left hb]

/-- Internal state of Algorithm `alg:main-0.4` (generalized to arbitrary `Δ`, `S₁`, `GC`). -/
@[ext]
structure PartBState (V : Type*) where
  /-- Bases `X_0, …, X_{r-1}` added to the outer subroutine `S₀`. -/
  bases : List (Finset V)
  /-- Sets `Y'_i` of vertices in group `i` that reached Step 2. -/
  yPrime : ℕ → Finset V
  /-- Sequence of `(v, i)` pairs delegated to online group coloring in Step 2-a. -/
  gcList : List (V × ℕ)
  /-- Sequence of events emitted to the inner subroutine `S₁`. -/
  subEvents : List (SubroutineEvent V)
  /-- Log of `(z, D₀, D₁, D₂)` snapshots at each occurrence of Step 2-b. -/
  step2bLog : List (ℕ × Finset ℕ × Finset ℕ × Finset ℕ)

/-- Initial state of Part B. -/
def partBInit (V : Type*) : PartBState V :=
  ⟨[], fun _ ↦ ∅, [], [], []⟩

/-- Update Part B state on an outer `baseAdd X` event. -/
def partBOnBase {V : Type*} (st : PartBState V) (X : Finset V) : PartBState V :=
  { st with bases := st.bases ++ [X] }

/-- The 6 bases added to `S₁` in Step 2-b (`main.tex:402-403`). -/
noncomputable def partBNewBases {V : Type*} (bases : List (Finset V)) (yPrime : ℕ → Finset V)
    (D0 D1 D2 : Finset ℕ) : List (SubroutineEvent V) :=
  [ .baseAdd (mergeBases bases D0),
    .baseAdd (mergeYPrime yPrime D0),
    .baseAdd (mergeBases bases D1),
    .baseAdd (mergeYPrime yPrime D1),
    .baseAdd (mergeBases bases D2),
    .baseAdd (mergeYPrime yPrime D2) ]

/-- Single query transition of Algorithm `alg:main-0.4` (`main.tex:395-406`). -/
noncomputable def partBOnQuery {V : Type*} (Δ : ℝ) (S₁ : SubroutineAlg V)
    (GC : OnlineGroupColoringAlg) (G : SimpleGraph V) (st : PartBState V) (v : V) (i : ℕ) :
    PartBState V × ℕ := by
  classical
  match (basesOf st.subEvents).findIdx? (fun B ↦ decide (∃ u ∈ B, G.Adj v u)) with
  | some bIdx =>
    let col := S₁.color st.subEvents v bIdx G
    exact ({ st with subEvents := st.subEvents ++ [.query v bIdx] }, 2 * col)
  | none =>
    let yPrime' : ℕ → Finset V := Function.update st.yPrime i (insert v (st.yPrime i))
    let r := st.bases.length
    let D1 := distOne r yPrime' G i
    if (D1.card : ℝ) ≤ Δ then
      let col := GC.color st.gcList.length
        (gcGraphCons st.gcList (v, i) G) (gcGrpCons st.gcList (v, i))
      exact ({ st with yPrime := yPrime', gcList := st.gcList ++ [(v, i)] }, 2 * col + 1)
    else
      let D0 := distZero i
      let D2 := distTwo r yPrime' G i
      let bIdx := (basesOf st.subEvents).length
      let ev' := st.subEvents ++ partBNewBases st.bases yPrime' D0 D1 D2
      let col := S₁.color ev' v bIdx G
      exact ({ st with
        yPrime := yPrime'
        subEvents := ev' ++ [.query v bIdx]
        step2bLog := st.step2bLog ++ [(i, D0, D1, D2)] }, 2 * col)

/-- Fold Part B transitions over a sequence of outer subroutine events. -/
noncomputable def partBRun {V : Type*} (Δ : ℝ) (S₁ : SubroutineAlg V)
    (GC : OnlineGroupColoringAlg) (G : SimpleGraph V) :
    List (SubroutineEvent V) → PartBState V
  | [] => partBInit V
  | es =>
    es.foldl (fun st e ↦
      match e with
      | .baseAdd X => partBOnBase st X
      | .query v i => (partBOnQuery Δ S₁ GC G st v i).1) (partBInit V)

private theorem partBRun_eq_foldl {V : Type*} (Δ : ℝ) (S₁ : SubroutineAlg V)
    (GC : OnlineGroupColoringAlg) (G : SimpleGraph V) (es : List (SubroutineEvent V)) :
    partBRun Δ S₁ GC G es =
      es.foldl (fun st e ↦
        match e with
        | .baseAdd X => partBOnBase st X
        | .query v i => (partBOnQuery Δ S₁ GC G st v i).1) (partBInit V) := by
  cases es <;> rfl

/-- Initial state equation for `partBRun` on an empty event list. -/
@[simp]
theorem partBRun_nil {V : Type*} (Δ : ℝ) (S₁ : SubroutineAlg V)
    (GC : OnlineGroupColoringAlg) (G : SimpleGraph V) :
    partBRun Δ S₁ GC G [] = partBInit V := by
  simp [partBRun]

/-- Step equation for `partBRun` on an appended `baseAdd` event. -/
theorem partBRun_append_baseAdd {V : Type*} (Δ : ℝ) (S₁ : SubroutineAlg V)
    (GC : OnlineGroupColoringAlg) (G : SimpleGraph V) (es : List (SubroutineEvent V))
    (X : Finset V) :
    partBRun Δ S₁ GC G (es ++ [.baseAdd X]) = partBOnBase (partBRun Δ S₁ GC G es) X := by
  rw [partBRun_eq_foldl, List.foldl_append, ← partBRun_eq_foldl]
  rfl

/-- Step equation for `partBRun` on an appended `query` event. -/
theorem partBRun_append_query {V : Type*} (Δ : ℝ) (S₁ : SubroutineAlg V)
    (GC : OnlineGroupColoringAlg) (G : SimpleGraph V) (es : List (SubroutineEvent V))
    (v : V) (i : ℕ) :
    partBRun Δ S₁ GC G (es ++ [.query v i]) =
      (partBOnQuery Δ S₁ GC G (partBRun Δ S₁ GC G es) v i).1 := by
  rw [partBRun_eq_foldl, List.foldl_append, ← partBRun_eq_foldl]
  rfl

/-! ### 2. Causality of Part B -/

private structure PartBRevealed {V : Type*} (st : PartBState V) (S : Finset V) : Prop where
  bases_sub : ∀ X ∈ st.bases, ∀ x ∈ X, x ∈ S
  yPrime_sub : ∀ j, ∀ x ∈ st.yPrime j, x ∈ S
  gcList_sub : ∀ p ∈ st.gcList, p.1 ∈ S
  subEvents_sub : ∀ x ∈ revealed st.subEvents, x ∈ S

private theorem partBRevealed_mono {V : Type*} {st : PartBState V} {S₁ S₂ : Finset V}
    (h : PartBRevealed st S₁) (hsub : S₁ ⊆ S₂) : PartBRevealed st S₂ :=
  { bases_sub := fun X hX x hx ↦ hsub (h.bases_sub X hX x hx)
    yPrime_sub := fun j x hx ↦ hsub (h.yPrime_sub j x hx)
    gcList_sub := fun p hp ↦ hsub (h.gcList_sub p hp)
    subEvents_sub := fun x hx ↦ hsub (h.subEvents_sub x hx) }

private theorem partBNewBases_revealed_sub {V : Type*} {bases : List (Finset V)}
    {yPrime : ℕ → Finset V} {D0 D1 D2 : Finset ℕ} {S : Finset V}
    (hb : ∀ X ∈ bases, ∀ x ∈ X, x ∈ S) (hy : ∀ j, ∀ x ∈ yPrime j, x ∈ S) :
    ∀ x ∈ revealed (partBNewBases bases yPrime D0 D1 D2), x ∈ S := by
  have hmergeB : ∀ D : Finset ℕ, ∀ x ∈ mergeBases bases D, x ∈ S := by
    intro D x hx
    obtain ⟨j, _, hj, hxj⟩ := mem_mergeBases.mp hx
    exact hb _ (List.getElem_mem hj) x hxj
  have hmergeY : ∀ D : Finset ℕ, ∀ x ∈ mergeYPrime yPrime D, x ∈ S := by
    intro D x hx
    obtain ⟨j, _, hxj⟩ := mem_mergeYPrime.mp hx
    exact hy j x hxj
  intro x hx
  simp only [partBNewBases, mem_revealed_cons_baseAdd, revealed_nil] at hx
  rcases hx with h1 | h2 | h3 | h4 | h5 | h6 | h7
  · exact hmergeB D0 x h1
  · exact hmergeY D0 x h2
  · exact hmergeB D1 x h3
  · exact hmergeY D1 x h4
  · exact hmergeB D2 x h5
  · exact hmergeY D2 x h6
  · exact absurd h7 (Finset.notMem_empty x)

private theorem list_findIdx?_congr {α : Type*} {l : List α} {p₁ p₂ : α → Bool}
    (h : ∀ a ∈ l, p₁ a = p₂ a) : l.findIdx? p₁ = l.findIdx? p₂ := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.findIdx?_cons, h x List.mem_cons_self]
    cases p₂ x <;> simp [ih (fun a ha ↦ h a (List.mem_cons_of_mem x ha))]

private theorem partBOnQuery_causal {V : Type*} (Δ : ℝ) (S₁ : SubroutineAlg V)
    (GC : OnlineGroupColoringAlg) {G₁ G₂ : SimpleGraph V} {st : PartBState V}
    {S : Finset V} (hrev : PartBRevealed st S) (v : V) (i : ℕ)
    (hagree : ∀ x, (x = v ∨ x ∈ S) → ∀ y, (y = v ∨ y ∈ S) → (G₁.Adj x y ↔ G₂.Adj x y)) :
    partBOnQuery Δ S₁ GC G₁ st v i = partBOnQuery Δ S₁ GC G₂ st v i ∧
      PartBRevealed (partBOnQuery Δ S₁ GC G₁ st v i).1 (by classical exact insert v S) := by
  classical
  have hrev_ins : PartBRevealed st (insert v S) :=
    partBRevealed_mono hrev (Finset.subset_insert v S)
  have hagree_ins : ∀ x ∈ insert v S, ∀ y ∈ insert v S, (G₁.Adj x y ↔ G₂.Adj x y) := by
    intro x hx y hy
    exact hagree x (Finset.mem_insert.mp hx) y (Finset.mem_insert.mp hy)
  have hfind_eq :
      (basesOf st.subEvents).findIdx? (fun B ↦ decide (∃ u ∈ B, G₁.Adj v u)) =
      (basesOf st.subEvents).findIdx? (fun B ↦ decide (∃ u ∈ B, G₂.Adj v u)) := by
    apply list_findIdx?_congr
    intro B hB
    have hiff : (∃ u ∈ B, G₁.Adj v u) ↔ (∃ u ∈ B, G₂.Adj v u) := by
      constructor <;> rintro ⟨u, hu, hadj⟩
      · exact ⟨u, hu, (hagree v (Or.inl rfl) u
          (Or.inr (hrev.subEvents_sub u (mem_revealed_of_mem_base hB hu)))).mp hadj⟩
      · exact ⟨u, hu, (hagree v (Or.inl rfl) u
          (Or.inr (hrev.subEvents_sub u (mem_revealed_of_mem_base hB hu)))).mpr hadj⟩
    exact decide_eq_decide.mpr hiff
  let yPrime' : ℕ → Finset V := Function.update st.yPrime i (insert v (st.yPrime i))
  have hyPrime'_sub : ∀ j, ∀ x ∈ yPrime' j, x ∈ insert v S := by
    intro j x hx
    by_cases hj : j = i
    · subst hj
      simp only [yPrime', Function.update_self, Finset.mem_insert] at hx ⊢
      rcases hx with rfl | hx
      · exact Or.inl rfl
      · exact Or.inr (hrev.yPrime_sub j x hx)
    · simp only [yPrime', Function.update_of_ne hj] at hx
      exact Finset.mem_insert_of_mem (hrev.yPrime_sub j x hx)
  have hHPlus_eq : HPlus st.bases.length yPrime' G₁ = HPlus st.bases.length yPrime' G₂ := by
    ext a b
    simp only [HPlus_adj]
    constructor <;> rintro ⟨ha, hb, hne, u, hu, w, hw, hadj⟩
    · exact ⟨ha, hb, hne, u, hu, w, hw,
        (hagree_ins u (hyPrime'_sub a u hu) w (hyPrime'_sub b w hw)).mp hadj⟩
    · exact ⟨ha, hb, hne, u, hu, w, hw,
        (hagree_ins u (hyPrime'_sub a u hu) w (hyPrime'_sub b w hw)).mpr hadj⟩
  have hD1_eq : distOne st.bases.length yPrime' G₁ i = distOne st.bases.length yPrime' G₂ i := by
    ext j; simp only [mem_distOne, hHPlus_eq]
  have hD2_eq : distTwo st.bases.length yPrime' G₁ i = distTwo st.bases.length yPrime' G₂ i := by
    ext j; simp only [mem_distTwo, hHPlus_eq]
  have hgc_eq : gcGraphCons st.gcList (v, i) G₁ = gcGraphCons st.gcList (v, i) G₂ := by
    have hmem : ∀ a : Fin (st.gcList.length + 1),
        ((st.gcList ++ [(v, i)])[a.1]'(by simp; omega)).1 ∈ insert v S := by
      intro a
      by_cases ha : a.1 < st.gcList.length
      · rw [List.getElem_append_left ha]
        exact Finset.mem_insert_of_mem (hrev.gcList_sub _ (List.getElem_mem ha))
      · have heq : a.1 = st.gcList.length := by omega
        simp only [heq, List.getElem_append_right le_rfl, Nat.sub_self, List.getElem_singleton]
        exact Finset.mem_insert_self v S
    ext a b
    simp only [gcGraphCons]
    exact hagree_ins _ (hmem a) _ (hmem b)
  unfold partBOnQuery
  simp only []
  rw [← hfind_eq]
  cases hfind : (basesOf st.subEvents).findIdx? (fun B ↦ decide (∃ u ∈ B, G₁.Adj v u)) with
  | some bIdx =>
    have hcol : S₁.color st.subEvents v bIdx G₁ = S₁.color st.subEvents v bIdx G₂ := by
      apply S₁.causal
      intro x hx y hy
      exact hagree x (hx.imp id (hrev.subEvents_sub x)) y (hy.imp id (hrev.subEvents_sub y))
    simp only [hcol, true_and]
    refine ⟨hrev_ins.bases_sub, hrev_ins.yPrime_sub, hrev_ins.gcList_sub, ?_⟩
    intro x hx
    rw [mem_revealed_append, mem_revealed_cons_query, revealed_nil] at hx
    rcases hx with hx | rfl | hx
    · exact Finset.mem_insert_of_mem (hrev.subEvents_sub x hx)
    · exact Finset.mem_insert_self _ S
    · exact absurd hx (Finset.notMem_empty x)
  | none =>
    dsimp only [yPrime'] at hD1_eq hD2_eq
    simp only [← hD1_eq, ← hD2_eq, ← hgc_eq]
    split_ifs with hdeg
    · refine ⟨rfl, hrev_ins.bases_sub, hyPrime'_sub, ?_, hrev_ins.subEvents_sub⟩
      intro p hp
      simp only [List.mem_append, List.mem_singleton] at hp
      rcases hp with hp | rfl
      · exact Finset.mem_insert_of_mem (hrev.gcList_sub p hp)
      · exact Finset.mem_insert_self _ S
    · let D0 := distZero i
      let D1 := distOne st.bases.length yPrime' G₁ i
      let D2 := distTwo st.bases.length yPrime' G₁ i
      let ev' := st.subEvents ++ partBNewBases st.bases yPrime' D0 D1 D2
      have hev'_sub : ∀ x ∈ revealed ev', x ∈ insert v S := by
        intro x hx
        rw [mem_revealed_append] at hx
        rcases hx with hx | hx
        · exact Finset.mem_insert_of_mem (hrev.subEvents_sub x hx)
        · exact partBNewBases_revealed_sub hrev_ins.bases_sub hyPrime'_sub x hx
      have hcol : S₁.color ev' v (basesOf st.subEvents).length G₁ =
          S₁.color ev' v (basesOf st.subEvents).length G₂ := by
        apply S₁.causal
        intro x hx y hy
        have hx' : x ∈ insert v S := by
          rcases hx with rfl | hx
          · exact Finset.mem_insert_self _ S
          · exact hev'_sub x hx
        have hy' : y ∈ insert v S := by
          rcases hy with rfl | hy
          · exact Finset.mem_insert_self _ S
          · exact hev'_sub y hy
        exact hagree_ins x hx' y hy'
      refine ⟨by dsimp only [D0, D1, D2, ev', yPrime'] at hcol; simp only [hcol],
        hrev_ins.bases_sub, hyPrime'_sub, hrev_ins.gcList_sub, ?_⟩
      intro x hx
      rw [mem_revealed_append, mem_revealed_cons_query, revealed_nil] at hx
      rcases hx with hx | rfl | hx
      · exact hev'_sub x hx
      · exact Finset.mem_insert_self _ S
      · exact absurd hx (Finset.notMem_empty x)

private theorem partBRun_causal {V : Type*} (Δ : ℝ) (S₁ : SubroutineAlg V)
    (GC : OnlineGroupColoringAlg) (es : List (SubroutineEvent V))
    {G₁ G₂ : SimpleGraph V}
    (hagree : ∀ x ∈ revealed es, ∀ y ∈ revealed es, (G₁.Adj x y ↔ G₂.Adj x y)) :
    partBRun Δ S₁ GC G₁ es = partBRun Δ S₁ GC G₂ es ∧
      PartBRevealed (partBRun Δ S₁ GC G₁ es) (revealed es) := by
  classical
  induction es using List.reverseRecOn with
  | nil =>
    refine ⟨rfl, ?_⟩
    exact ⟨fun _ h ↦ by simp [partBInit] at h,
      fun _ _ h ↦ by simp [partBInit] at h,
      fun _ h ↦ by simp [partBInit] at h,
      fun _ h ↦ by simp [partBInit] at h⟩
  | append_singleton es e ih =>
    have hsub : revealed es ⊆ revealed (es ++ [e]) := by
      intro x hx; exact mem_revealed_append.mpr (Or.inl hx)
    have ⟨hrun_eq, hrev_es⟩ := ih fun x hx y hy ↦ hagree x (hsub hx) y (hsub hy)
    cases e with
    | baseAdd X =>
      rw [partBRun_append_baseAdd, partBRun_append_baseAdd, ← hrun_eq]
      refine ⟨rfl, ?_⟩
      have hrev_new := partBRevealed_mono hrev_es hsub
      refine ⟨?_, hrev_new.yPrime_sub, hrev_new.gcList_sub, hrev_new.subEvents_sub⟩
      intro B hB x hx
      simp only [partBOnBase, List.mem_append, List.mem_singleton] at hB
      rcases hB with hB | rfl
      · exact hrev_new.bases_sub B hB x hx
      · exact mem_revealed_append.mpr (Or.inr (mem_revealed_cons_baseAdd.mpr (Or.inl hx)))
    | query v i =>
      rw [partBRun_append_query, partBRun_append_query, ← hrun_eq]
      have hrev_eq : revealed (es ++ [.query v i]) = insert v (revealed es) := by
        ext x
        simp only [mem_revealed_append, mem_revealed_cons_query, revealed_nil,
          Finset.notMem_empty, Finset.mem_insert]
        tauto
      have hagree_q : ∀ x, (x = v ∨ x ∈ revealed es) → ∀ y, (y = v ∨ y ∈ revealed es) →
          (G₁.Adj x y ↔ G₂.Adj x y) := by
        intro x hx y hy
        exact hagree x (by rw [hrev_eq]; exact Finset.mem_insert.mpr hx)
          y (by rw [hrev_eq]; exact Finset.mem_insert.mpr hy)
      have ⟨hq_eq, hq_rev⟩ := partBOnQuery_causal Δ S₁ GC hrev_es v i hagree_q
      rw [hrev_eq]
      exact ⟨congrArg Prod.fst hq_eq, hq_rev⟩

/-- The generalized Part B deterministic online subroutine algorithm (Algorithm `alg:main-0.4`,
`main.tex:389-409`), parameterized by `Δ : ℝ`, inner subroutine solver `S₁`, and online group
coloring algorithm `GC`. -/
noncomputable def partBAlg {V : Type*} (Δ : ℝ) (S₁ : SubroutineAlg V)
    (GC : OnlineGroupColoringAlg) : SubroutineAlg V where
  color := fun past v i G ↦ (partBOnQuery Δ S₁ GC G (partBRun Δ S₁ GC G past) v i).2
  causal := by
    intro past v i G₁ G₂ hagree
    have ⟨hrun_eq, hrev⟩ := partBRun_causal Δ S₁ GC past
      (fun x hx y hy ↦ hagree x (Or.inr hx) y (Or.inr hy))
    rw [← hrun_eq]
    exact congrArg Prod.snd (partBOnQuery_causal Δ S₁ GC hrev v i hagree).1

/-- Color evaluation of `partBAlg` at a query step. -/
theorem partBAlg_color {V : Type*} (Δ : ℝ) (S₁ : SubroutineAlg V)
    (GC : OnlineGroupColoringAlg) (past : List (SubroutineEvent V)) (v : V) (i : ℕ)
    (G : SimpleGraph V) :
    (partBAlg Δ S₁ GC).color past v i G =
      (partBOnQuery Δ S₁ GC G (partBRun Δ S₁ GC G past) v i).2 := by
  simp [partBAlg]

/-! ### 3. Full Invariant Proof of Part B -/

private theorem validSubroutineInput_of_append {V : Type*} {G : SimpleGraph V} {rStar : ℝ}
    {dStar : ℕ} {es : List (SubroutineEvent V)} {e : SubroutineEvent V}
    (h : ValidSubroutineInput G rStar dStar (es ++ [e])) :
    ValidSubroutineInput G rStar dStar es where
  baseCount_le := by
    have hle : (basesOf es).length ≤ (basesOf (es ++ [e])).length := by
      simp [basesOf_append]
    exact (Nat.cast_le.mpr hle).trans h.baseCount_le
  base_evenDiam := fun X hX ↦
    h.base_evenDiam X (by rw [basesOf_append]; exact List.mem_append_left _ hX)
  queried_nodup := by
    have hnd := h.queried_nodup
    rw [queriedOf_append] at hnd
    exact (List.nodup_append.mp hnd).1
  query_adj := by
    intro k hk v idx heq
    have hk' : k < (es ++ [e]).length := lt_trans hk (by simp)
    have heq' : (es ++ [e])[k] = .query v idx := by
      rw [List.getElem_append_left hk]; exact heq
    have htake : (es ++ [e]).take k = es.take k := List.take_append_of_le_length (le_of_lt hk)
    simpa [htake] using h.query_adj k hk' v idx heq'

private theorem mergeBases_eq_of_prefix {V : Type*} {bs : List (Finset V)} {X : Finset V}
    {D : Finset ℕ} (hD : ∀ j ∈ D, j < bs.length) :
    mergeBases (bs ++ [X]) D = mergeBases bs D := by
  ext x
  simp only [mem_mergeBases]
  constructor <;> rintro ⟨j, hjD, _, hxj⟩
  · have hj := hD j hjD
    rw [List.getElem_append_left hj] at hxj
    exact ⟨j, hjD, hj, hxj⟩
  · have hj := hD j hjD
    exact ⟨j, hjD, by simp; omega, by rwa [List.getElem_append_left hj]⟩

private theorem mergeYPrime_update_of_notMem {V : Type*} {yPrime : ℕ → Finset V} {i : ℕ}
    {S : Finset V} {D : Finset ℕ} (hi : i ∉ D) :
    mergeYPrime (Function.update yPrime i S) D = mergeYPrime yPrime D := by
  ext x
  simp only [mem_mergeYPrime]
  constructor <;> rintro ⟨j, hjD, hxj⟩
  · have hne : j ≠ i := fun h ↦ hi (h ▸ hjD)
    rw [Function.update_of_ne hne] at hxj
    exact ⟨j, hjD, hxj⟩
  · have hne : j ≠ i := fun h ↦ hi (h ▸ hjD)
    exact ⟨j, hjD, by rwa [Function.update_of_ne hne]⟩

private structure LogEntrySpec {V : Type*} (G : SimpleGraph V) (Δ : ℝ) (st : PartBState V)
    (e : ℕ × Finset ℕ × Finset ℕ × Finset ℕ) : Prop where
  z_lt : e.1 < st.bases.length
  D0_eq : e.2.1 = {e.1}
  D1_sub : ∀ j ∈ e.2.2.1, j < st.bases.length ∧ (HPlus st.bases.length st.yPrime G).Adj e.1 j
  D2_sub : ∀ j ∈ e.2.2.2, j < st.bases.length
  D1_card_gt : Δ < (e.2.2.1.card : ℝ)
  base_D0_mem : mergeBases st.bases e.2.1 ∈ basesOf st.subEvents
  base_D1_mem : mergeBases st.bases e.2.2.1 ∈ basesOf st.subEvents
  base_D2_mem : mergeBases st.bases e.2.2.2 ∈ basesOf st.subEvents
  yPrime_D0_mem : mergeYPrime st.yPrime e.2.1 ∈ basesOf st.subEvents
  yPrime_D1_mem : mergeYPrime st.yPrime e.2.2.1 ∈ basesOf st.subEvents
  yPrime_D2_mem : mergeYPrime st.yPrime e.2.2.2 ∈ basesOf st.subEvents
  nbr_z_mem : ∀ b, (HPlus st.bases.length st.yPrime G).Adj e.1 b → b ∈ e.2.2.1
  nbr_D1_mem : ∀ m ∈ e.2.2.1, ∀ b, (HPlus st.bases.length st.yPrime G).Adj m b →
    b ∈ e.2.1 ∪ e.2.2.1 ∪ e.2.2.2

private structure PartBInv {V : Type*} (Δ : ℝ) (S₁ : SubroutineAlg V)
    (GC : OnlineGroupColoringAlg) (G : SimpleGraph V) (dStar : ℕ)
    (es : List (SubroutineEvent V)) (st : PartBState V) : Prop where
  bases_eq : st.bases = basesOf es
  yPrime_empty_of_ge : ∀ j, st.bases.length ≤ j → st.yPrime j = ∅
  yPrime_adj : ∀ (j : ℕ) (hj : j < st.bases.length), ∀ u ∈ st.yPrime j,
    ∃ x ∈ st.bases[j], G.Adj u x
  gcList_mem_yPrime : ∀ p ∈ st.gcList, p.2 < st.bases.length ∧ p.1 ∈ st.yPrime p.2
  gc_valid : ValidGroupInstance (gcGraph st.gcList G) (gcGrp st.gcList) Δ
  sub_queried_sub : ∀ w ∈ queriedOf st.subEvents, w ∈ queriedOf es
  sub_queried_nodup : (queriedOf st.subEvents).Nodup
  sub_base_evenDiam : ∀ B ∈ basesOf st.subEvents,
    evenDiam G (B : Set V) ≤ ((5 * dStar + 14 : ℕ) : ℕ∞)
  sub_query_adj : ∀ (q : ℕ) (hq : q < st.subEvents.length) (w : V) (bIdx : ℕ),
    st.subEvents[q] = .query w bIdx →
    ∃ hb : bIdx < (basesOf (st.subEvents.take q)).length,
      ∃ x ∈ (basesOf (st.subEvents.take q))[bIdx], G.Adj w x
  sub_baseCount_eq : (basesOf st.subEvents).length = 6 * st.step2bLog.length
  log_spec : ∀ e ∈ st.step2bLog, LogEntrySpec G Δ st e
  log_pairwise : st.step2bLog.Pairwise fun e₁ e₂ ↦ e₂.1 ∉ e₁.2.1 ∪ e₁.2.2.1 ∪ e₁.2.2.2
  query_rec : ∀ (k : ℕ) (hk : k < es.length) (v : V) (i : ℕ), es[k] = .query v i →
    (∃ (q : ℕ) (hq : q < st.subEvents.length) (bIdx : ℕ),
      st.subEvents[q] = .query v bIdx ∧
      (partBAlg Δ S₁ GC).color (es.take k) v i G =
        2 * S₁.color (st.subEvents.take q) v bIdx G) ∨
    (∃ (g : ℕ) (hg : g < st.gcList.length),
      (st.gcList[g]).1 = v ∧
      (partBAlg Δ S₁ GC).color (es.take k) v i G =
        2 * GC.run (gcGraph st.gcList G) (gcGrp st.gcList) ⟨g, hg⟩ + 1)

private theorem HPlus_mono_yPrime {V : Type*} {r : ℕ} {yPrime : ℕ → Finset V}
    {G : SimpleGraph V} {i : ℕ} {v : V} {a b : ℕ}
    (h : (HPlus r yPrime G).Adj a b) :
    (HPlus r (Function.update yPrime i (by classical exact insert v (yPrime i))) G).Adj a b := by
  classical
  obtain ⟨ha, hb, hne, u, hu, w, hw, hadj⟩ := (HPlus_adj r yPrime G a b).mp h
  have hsub : ∀ j, yPrime j ⊆ Function.update yPrime i (insert v (yPrime i)) j := by
    intro j
    by_cases hj : j = i
    · subst hj; simp [Finset.subset_insert]
    · simp [Function.update_of_ne hj]
  exact (HPlus_adj ..).mpr ⟨ha, hb, hne, u, hsub a hu, w, hsub b hw, hadj⟩

private theorem partBInv_holds {V : Type*} (Δ : ℝ) (S₁ : SubroutineAlg V)
    (GC : OnlineGroupColoringAlg) {G : SimpleGraph V} {rStar : ℝ} {dStar : ℕ}
    (hg : ((dStar + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth) :
    ∀ es : List (SubroutineEvent V), ValidSubroutineInput G rStar dStar es →
      PartBInv Δ S₁ GC G dStar es (partBRun Δ S₁ GC G es) := by
  classical
  intro es
  induction es using List.reverseRecOn with
  | nil =>
    intro _
    refine
      { bases_eq := by simp [partBRun_nil, partBInit]
        yPrime_empty_of_ge := fun _ _ ↦ rfl
        yPrime_adj := fun _ hj ↦ by simp [partBInit] at hj
        gcList_mem_yPrime := fun _ hp ↦ by simp [partBInit] at hp
        gc_valid := ⟨fun u _ _ ↦ Fin.elim0 u, fun t ↦ Fin.elim0 t⟩
        sub_queried_sub := fun _ hw ↦ by simp [partBInit] at hw
        sub_queried_nodup := by simp [partBInit]
        sub_base_evenDiam := fun _ hB ↦ by simp [partBInit] at hB
        sub_query_adj := fun _ hq ↦ by simp [partBInit] at hq
        sub_baseCount_eq := by simp [partBInit]
        log_spec := fun _ he ↦ by simp [partBInit] at he
        log_pairwise := by simp [partBInit]
        query_rec := fun _ hk ↦ by simp at hk }
  | append_singleton es e ih =>
    intro hvalid
    have ih' := ih (validSubroutineInput_of_append hvalid)
    set st := partBRun Δ S₁ GC G es with hst_def
    have hX_diam : ∀ (j : ℕ) (hj : j < st.bases.length),
        evenDiam G (st.bases[j] : Set V) ≤ (dStar : ℕ∞) := by
      intro j hj
      have hmem : st.bases[j] ∈ basesOf (es ++ [e]) := by
        rw [basesOf_append, ← ih'.bases_eq]
        exact List.mem_append_left _ (List.getElem_mem hj)
      exact hvalid.base_evenDiam _ hmem
    cases e with
    | baseAdd X =>
      rw [partBRun_append_baseAdd, ← hst_def]
      have hH_eq :
          HPlus (st.bases.length + 1) st.yPrime G = HPlus st.bases.length st.yPrime G := by
        ext a b
        simp only [HPlus_adj]
        constructor
        · rintro ⟨_, _, hne, u, hu, w, hw, hadj⟩
          have ha : a < st.bases.length := by
            by_contra hge
            rw [ih'.yPrime_empty_of_ge a (Nat.le_of_not_lt hge)] at hu
            exact Finset.notMem_empty u hu
          have hb : b < st.bases.length := by
            by_contra hge
            rw [ih'.yPrime_empty_of_ge b (Nat.le_of_not_lt hge)] at hw
            exact Finset.notMem_empty w hw
          exact ⟨ha, hb, hne, u, hu, w, hw, hadj⟩
        · rintro ⟨ha, hb, hne, u, hu, w, hw, hadj⟩
          exact ⟨by omega, by omega, hne, u, hu, w, hw, hadj⟩
      refine
        { bases_eq := by simp [partBOnBase, ih'.bases_eq, basesOf_append]
          yPrime_empty_of_ge := fun j hj ↦
            ih'.yPrime_empty_of_ge j (by simp [partBOnBase] at hj; omega)
          yPrime_adj := fun j hj u hu ↦ by
            have hj' : j < st.bases.length := by
              by_contra hge
              change u ∈ st.yPrime j at hu
              rw [ih'.yPrime_empty_of_ge j (Nat.le_of_not_lt hge)] at hu
              exact Finset.notMem_empty u hu
            simpa [partBOnBase, List.getElem_append_left hj'] using ih'.yPrime_adj j hj' u hu
          gcList_mem_yPrime := fun p hp ↦
            ⟨by have := (ih'.gcList_mem_yPrime p hp).1; simp [partBOnBase]; omega,
             (ih'.gcList_mem_yPrime p hp).2⟩
          gc_valid := ih'.gc_valid
          sub_queried_sub := fun w hw ↦ by
            rw [queriedOf_append]
            exact List.mem_append_left _ (ih'.sub_queried_sub w hw)
          sub_queried_nodup := ih'.sub_queried_nodup
          sub_base_evenDiam := ih'.sub_base_evenDiam
          sub_query_adj := ih'.sub_query_adj
          sub_baseCount_eq := ih'.sub_baseCount_eq
          log_spec := fun le hle ↦ by
            have hs := ih'.log_spec le hle
            have hD0_lt : ∀ j ∈ le.2.1, j < st.bases.length := by
              intro j hj; rw [hs.D0_eq, Finset.mem_singleton] at hj; exact hj ▸ hs.z_lt
            refine
              { z_lt := by have := hs.z_lt; simp [partBOnBase]; omega
                D0_eq := hs.D0_eq
                D1_sub := fun j hj ↦
                  ⟨by have := (hs.D1_sub j hj).1; simp [partBOnBase]; omega,
                   by simpa [partBOnBase, hH_eq] using (hs.D1_sub j hj).2⟩
                D2_sub := fun j hj ↦ by have := hs.D2_sub j hj; simp [partBOnBase]; omega
                D1_card_gt := hs.D1_card_gt
                base_D0_mem := by
                  simpa [partBOnBase, mergeBases_eq_of_prefix hD0_lt] using hs.base_D0_mem
                base_D1_mem := by
                  simpa [partBOnBase, mergeBases_eq_of_prefix (fun j hj ↦ (hs.D1_sub j hj).1)]
                    using hs.base_D1_mem
                base_D2_mem := by
                  simpa [partBOnBase, mergeBases_eq_of_prefix hs.D2_sub] using hs.base_D2_mem
                yPrime_D0_mem := hs.yPrime_D0_mem
                yPrime_D1_mem := hs.yPrime_D1_mem
                yPrime_D2_mem := hs.yPrime_D2_mem
                nbr_z_mem := fun b hb ↦ hs.nbr_z_mem b (by simpa [partBOnBase, hH_eq] using hb)
                nbr_D1_mem := fun m hm b hb ↦
                  hs.nbr_D1_mem m hm b (by simpa [partBOnBase, hH_eq] using hb) }
          log_pairwise := ih'.log_pairwise
          query_rec := fun k hk v i heq ↦ by
            have hk_lt : k < es.length := by
              by_contra hge
              have hke : k = es.length := by simp at hk; omega
              subst hke
              simp at heq
            have heq' : es[k] = .query v i := by rwa [List.getElem_append_left hk_lt] at heq
            have htake : (es ++ [SubroutineEvent.baseAdd X]).take k = es.take k :=
              List.take_append_of_le_length (le_of_lt hk_lt)
            simpa [partBOnBase, htake] using ih'.query_rec k hk_lt v i heq' }
    | query v i =>
      rw [partBRun_append_query, ← hst_def]
      have hv_notMem : v ∉ queriedOf es := by
        have hnd := hvalid.queried_nodup
        rw [queriedOf_append, queriedOf_cons_query, queriedOf_nil, List.nodup_append] at hnd
        intro hv
        exact hnd.2.2 v hv v List.mem_cons_self rfl
      have hv_notMem_sub : v ∉ queriedOf st.subEvents :=
        fun hv ↦ hv_notMem (ih'.sub_queried_sub v hv)
      have hq_outer := hvalid.query_adj es.length (by simp) v i (by simp)
      rw [List.take_left, ← ih'.bases_eq] at hq_outer
      obtain ⟨hi_lt, xv, hxv_mem, hv_adj_xv⟩ := hq_outer
      have hqrec_prev_sub : ∀ (suffix : List (SubroutineEvent V)),
          ∀ (k : ℕ) (hk : k < es.length) (w : V) (j : ℕ), es[k] = .query w j →
          (∃ (q : ℕ) (hq : q < (st.subEvents ++ suffix).length) (bIdx : ℕ),
            (st.subEvents ++ suffix)[q] = .query w bIdx ∧
            (partBAlg Δ S₁ GC).color ((es ++ [SubroutineEvent.query v i]).take k) w j G =
              2 * S₁.color ((st.subEvents ++ suffix).take q) w bIdx G) ∨
          (∃ (g : ℕ) (hg : g < st.gcList.length),
            (st.gcList[g]).1 = w ∧
            (partBAlg Δ S₁ GC).color ((es ++ [SubroutineEvent.query v i]).take k) w j G =
              2 * GC.run (gcGraph st.gcList G) (gcGrp st.gcList) ⟨g, hg⟩ + 1) := by
        intro suffix k hk w j heq
        rw [List.take_append_of_le_length (le_of_lt hk)]
        rcases ih'.query_rec k hk w j heq with ⟨q, hq, bIdx, hsq, hcol⟩ | ⟨g, hg, hgv, hcol⟩
        · left
          refine ⟨q, lt_of_lt_of_le hq (by simp), bIdx, ?_, ?_⟩
          · rw [List.getElem_append_left hq]; exact hsq
          · rw [List.take_append_of_le_length (le_of_lt hq)]; exact hcol
        · right
          exact ⟨g, hg, hgv, hcol⟩
      unfold partBOnQuery
      simp only []
      cases hfind : (basesOf st.subEvents).findIdx? (fun B ↦ decide (∃ u ∈ B, G.Adj v u)) with
      | some bIdx =>
        have hfind_spec := List.findIdx?_eq_some_iff_getElem.mp hfind
        obtain ⟨hbIdx_lt, hpred_true, _⟩ := hfind_spec
        have ⟨u_nbr, hu_mem, hv_adj_u⟩ : ∃ u ∈ (basesOf st.subEvents)[bIdx], G.Adj v u :=
          of_decide_eq_true hpred_true
        have hcol_cur : (partBAlg Δ S₁ GC).color es v i G =
            2 * S₁.color st.subEvents v bIdx G := by
          rw [partBAlg_color, ← hst_def]
          unfold partBOnQuery
          simp only [hfind]
        refine
          { bases_eq := by simp [ih'.bases_eq, basesOf_append]
            yPrime_empty_of_ge := ih'.yPrime_empty_of_ge
            yPrime_adj := ih'.yPrime_adj
            gcList_mem_yPrime := ih'.gcList_mem_yPrime
            gc_valid := ih'.gc_valid
            sub_queried_sub := fun w hw ↦ by
              simp only [queriedOf_append, queriedOf_cons_query, queriedOf_nil,
                List.mem_append, List.mem_singleton] at hw ⊢
              exact hw.imp (ih'.sub_queried_sub w) id
            sub_queried_nodup := by
              rw [queriedOf_append, queriedOf_cons_query, queriedOf_nil, List.nodup_append]
              refine ⟨ih'.sub_queried_nodup, List.nodup_singleton v, ?_⟩
              intro a ha b hb heq
              rw [List.mem_singleton.mp hb] at heq
              exact hv_notMem_sub (heq ▸ ha)
            sub_base_evenDiam := by
              simpa [basesOf_append] using ih'.sub_base_evenDiam
            sub_query_adj := fun q hq w bIdx' heq ↦ by
              by_cases hq_lt : q < st.subEvents.length
              · rw [List.getElem_append_left hq_lt] at heq
                rw [List.take_append_of_le_length (le_of_lt hq_lt)]
                exact ih'.sub_query_adj q hq_lt w bIdx' heq
              · have hqe : q = st.subEvents.length := by simp at hq; omega
                subst hqe
                simp only [List.getElem_append_right le_rfl, Nat.sub_self,
                  List.getElem_singleton, SubroutineEvent.query.injEq] at heq
                rcases heq with ⟨rfl, rfl⟩
                rw [List.take_left]
                exact ⟨hbIdx_lt, u_nbr, hu_mem, hv_adj_u⟩
            sub_baseCount_eq := by simpa [basesOf_append] using ih'.sub_baseCount_eq
            log_spec := fun le hle ↦ by
              have hs := ih'.log_spec le hle
              exact
                { z_lt := hs.z_lt
                  D0_eq := hs.D0_eq
                  D1_sub := hs.D1_sub
                  D2_sub := hs.D2_sub
                  D1_card_gt := hs.D1_card_gt
                  base_D0_mem := by simpa [basesOf_append] using hs.base_D0_mem
                  base_D1_mem := by simpa [basesOf_append] using hs.base_D1_mem
                  base_D2_mem := by simpa [basesOf_append] using hs.base_D2_mem
                  yPrime_D0_mem := by simpa [basesOf_append] using hs.yPrime_D0_mem
                  yPrime_D1_mem := by simpa [basesOf_append] using hs.yPrime_D1_mem
                  yPrime_D2_mem := by simpa [basesOf_append] using hs.yPrime_D2_mem
                  nbr_z_mem := hs.nbr_z_mem
                  nbr_D1_mem := hs.nbr_D1_mem }
            log_pairwise := ih'.log_pairwise
            query_rec := fun k hk w j heq ↦ by
              by_cases hk_lt : k < es.length
              · rw [List.getElem_append_left hk_lt] at heq
                exact hqrec_prev_sub [.query v bIdx] k hk_lt w j heq
              · have hke : k = es.length := by simp at hk; omega
                subst hke
                simp only [List.getElem_append_right le_rfl, Nat.sub_self,
                  List.getElem_singleton, SubroutineEvent.query.injEq] at heq
                rcases heq with ⟨rfl, rfl⟩
                left
                refine ⟨st.subEvents.length, by simp, bIdx, by simp, ?_⟩
                rw [List.take_left, List.take_left]
                exact hcol_cur }
      | none =>
        have hno_nbr : ∀ B ∈ basesOf st.subEvents, ∀ u ∈ B, ¬ G.Adj v u := by
          intro B hB u hu hadj
          have hfalse := List.findIdx?_eq_none_iff.mp hfind B hB
          have htrue : decide (∃ u ∈ B, G.Adj v u) = true :=
            decide_eq_true (⟨u, hu, hadj⟩ : ∃ u ∈ B, G.Adj v u)
          rw [htrue] at hfalse
          exact Bool.noConfusion hfalse
        let yPrime' : ℕ → Finset V := Function.update st.yPrime i (insert v (st.yPrime i))
        let r := st.bases.length
        let D1 := distOne r yPrime' G i
        have hyPrime'_empty : ∀ j, st.bases.length ≤ j → yPrime' j = ∅ := by
          intro j hj
          have hne : j ≠ i := by omega
          simp only [yPrime', Function.update_of_ne hne]
          exact ih'.yPrime_empty_of_ge j hj
        have hyPrime'_adj : ∀ (j : ℕ) (hj : j < st.bases.length), ∀ u ∈ yPrime' j,
            ∃ x ∈ st.bases[j], G.Adj u x := by
          intro j hj u hu
          by_cases hji : j = i
          · subst hji
            simp only [yPrime', Function.update_self, Finset.mem_insert] at hu
            rcases hu with rfl | hu
            · exact ⟨xv, hxv_mem, hv_adj_xv⟩
            · exact ih'.yPrime_adj j hj u hu
          · simp only [yPrime', Function.update_of_ne hji] at hu
            exact ih'.yPrime_adj j hj u hu
        have hi_notMem_log : ∀ le ∈ st.step2bLog, i ∉ le.2.1 ∪ le.2.2.1 ∪ le.2.2.2 := by
          intro le hle hi_mem
          have hs := ih'.log_spec le hle
          simp only [Finset.mem_union] at hi_mem
          have hv_in_merge : ∀ {D : Finset ℕ}, i ∈ D →
              mergeBases st.bases D ∈ basesOf st.subEvents → False := by
            intro D hiD hDmem
            have hxv_in : xv ∈ mergeBases st.bases D :=
              mem_mergeBases.mpr ⟨i, hiD, hi_lt, hxv_mem⟩
            exact hno_nbr _ hDmem xv hxv_in hv_adj_xv
          rcases hi_mem with (hi0 | hi1) | hi2
          · exact hv_in_merge hi0 hs.base_D0_mem
          · exact hv_in_merge hi1 hs.base_D1_mem
          · exact hv_in_merge hi2 hs.base_D2_mem
        have hlog_preserve : ∀ (gcL : List (V × ℕ)) (extraBases : List (SubroutineEvent V))
            (logL : List (ℕ × Finset ℕ × Finset ℕ × Finset ℕ)),
            ∀ le ∈ st.step2bLog, LogEntrySpec G Δ
              { bases := st.bases, yPrime := yPrime', gcList := gcL,
                subEvents := st.subEvents ++ extraBases, step2bLog := logL } le := by
          intro gcL extraBases logL le hle
          have hs := ih'.log_spec le hle
          have hi_not := hi_notMem_log le hle
          simp only [Finset.mem_union, not_or] at hi_not
          have hi0 : i ∉ le.2.1 := hi_not.1.1
          have hi1 : i ∉ le.2.2.1 := hi_not.1.2
          have hi2 : i ∉ le.2.2.2 := hi_not.2
          have hfrozen_adj : ∀ a, (a ∈ le.2.1 ∨ a ∈ le.2.2.1) → ∀ b,
              (HPlus st.bases.length yPrime' G).Adj a b →
              (HPlus st.bases.length st.yPrime G).Adj a b := by
            intro a ha b hab
            obtain ⟨ha_lt, hb_lt, hne, u, hu, w, hw, hadj⟩ := (HPlus_adj ..).mp hab
            have ha_ne_i : a ≠ i := by
              rintro rfl
              rcases ha with h0 | h1
              · exact hi0 h0
              · exact hi1 h1
            have hu_old : u ∈ st.yPrime a := by
              simpa [yPrime', Function.update_of_ne ha_ne_i] using hu
            have hw_old : w ∈ st.yPrime b := by
              by_cases hbi : b = i
              · subst hbi
                simp only [yPrime', Function.update_self, Finset.mem_insert] at hw
                rcases hw with rfl | hw
                · exfalso
                  rcases ha with ha0 | ha1
                  · have hu_m : u ∈ mergeYPrime st.yPrime le.2.1 :=
                      mem_mergeYPrime.mpr ⟨a, ha0, hu_old⟩
                    exact hno_nbr _ hs.yPrime_D0_mem u hu_m hadj.symm
                  · have hu_m : u ∈ mergeYPrime st.yPrime le.2.2.1 :=
                      mem_mergeYPrime.mpr ⟨a, ha1, hu_old⟩
                    exact hno_nbr _ hs.yPrime_D1_mem u hu_m hadj.symm
                · exact hw
              · simpa [yPrime', Function.update_of_ne hbi] using hw
            exact (HPlus_adj ..).mpr ⟨ha_lt, hb_lt, hne, u, hu_old, w, hw_old, hadj⟩
          have hmem_ext : ∀ B ∈ basesOf st.subEvents, B ∈ basesOf (st.subEvents ++ extraBases) :=
            fun B hB ↦ by rw [basesOf_append]; exact List.mem_append_left _ hB
          refine
            { z_lt := hs.z_lt
              D0_eq := hs.D0_eq
              D1_sub := fun j hj ↦ ⟨(hs.D1_sub j hj).1, HPlus_mono_yPrime (hs.D1_sub j hj).2⟩
              D2_sub := hs.D2_sub
              D1_card_gt := hs.D1_card_gt
              base_D0_mem := hmem_ext _ hs.base_D0_mem
              base_D1_mem := hmem_ext _ hs.base_D1_mem
              base_D2_mem := hmem_ext _ hs.base_D2_mem
              yPrime_D0_mem := by
                rw [mergeYPrime_update_of_notMem hi0]; exact hmem_ext _ hs.yPrime_D0_mem
              yPrime_D1_mem := by
                rw [mergeYPrime_update_of_notMem hi1]; exact hmem_ext _ hs.yPrime_D1_mem
              yPrime_D2_mem := by
                rw [mergeYPrime_update_of_notMem hi2]; exact hmem_ext _ hs.yPrime_D2_mem
              nbr_z_mem := fun b hb ↦
                hs.nbr_z_mem b (hfrozen_adj le.1 (Or.inl (by rw [hs.D0_eq]; simp)) b hb)
              nbr_D1_mem := fun m hm b hb ↦
                hs.nbr_D1_mem m hm b (hfrozen_adj m (Or.inr hm) b hb) }
        dsimp only
        split_ifs with hdeg
        · -- Step 2-a: delegate `(v, i)` to online group coloring `GC`
          let gcNew := st.gcList ++ [(v, i)]
          have hgc_mem : ∀ p ∈ gcNew, p.2 < st.bases.length ∧ p.1 ∈ yPrime' p.2 := by
            intro p hp
            simp only [gcNew, List.mem_append, List.mem_singleton] at hp
            rcases hp with hp | rfl
            · obtain ⟨hp1, hp2⟩ := ih'.gcList_mem_yPrime p hp
              refine ⟨hp1, ?_⟩
              by_cases hpi : p.2 = i
              · rw [hpi]; simp [yPrime', hpi ▸ hp2]
              · simp [yPrime', Function.update_of_ne hpi, hp2]
            · exact ⟨hi_lt, by simp [yPrime']⟩
          have hgc_valid_new : ValidGroupInstance (gcGraph gcNew G) (gcGrp gcNew) Δ := by
            refine ⟨?_, ?_⟩
            · intro a b hab heq
              have ha_mem := hgc_mem _ (List.getElem_mem a.2)
              have hb_mem := hgc_mem _ (List.getElem_mem b.2)
              change (gcNew[a.1]).2 = (gcNew[b.1]).2 at heq
              have ha_adj := hyPrime'_adj (gcNew[a.1]).2 ha_mem.1 (gcNew[a.1]).1 ha_mem.2
              have hb_adj := hyPrime'_adj (gcNew[a.1]).2 ha_mem.1 (gcNew[b.1]).1
                (heq ▸ hb_mem.2)
              obtain ⟨xa, hxa, ha_xa⟩ := ha_adj
              obtain ⟨xb, hxb, hb_xb⟩ := hb_adj
              exact not_adj_of_evenDiam_le (hX_diam _ ha_mem.1) hg
                (Finset.mem_coe.mpr hxa) (Finset.mem_coe.mpr hxb) ha_xa hb_xb hab
            · intro t
              by_cases ht : t.1 < st.gcList.length
              · have hpref := groupNeighborsAt_prefix (gcGraph gcNew G) (gcGrp gcNew) t.1 t.2
                have hpref_old := groupNeighborsAt_prefix (gcGraph st.gcList G) (gcGrp st.gcList)
                  t.1 ht
                have hG_eq : prefixGraph (gcGraph gcNew G) t.1 t.2 =
                    prefixGraph (gcGraph st.gcList G) t.1 ht := by
                  ext a b
                  rw [prefixGraph_adj, prefixGraph_adj]
                  simp only [gcGraph, gcNew]
                  have ha : a.1 < st.gcList.length := by omega
                  have hb : b.1 < st.gcList.length := by omega
                  rw [List.getElem_append_left ha, List.getElem_append_left hb]
                have hgrp_eq : (fun j : Fin (t.1 + 1) ↦
                    gcGrp gcNew ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt t.2)⟩) =
                    (fun j : Fin (t.1 + 1) ↦
                    gcGrp st.gcList ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt ht)⟩) := by
                  funext j
                  simp only [gcGrp, gcNew,
                    List.getElem_append_left (by omega : j.1 < st.gcList.length)]
                have hcard_eq : groupNeighborsAt (gcGraph gcNew G) (gcGrp gcNew) t =
                    groupNeighborsAt (gcGraph st.gcList G) (gcGrp st.gcList) ⟨t.1, ht⟩ := by
                  rw [← hpref, ← hpref_old, hG_eq, hgrp_eq]
                rw [hcard_eq]
                exact ih'.gc_valid.degree_le ⟨t.1, ht⟩
              · have hte : t.1 = st.gcList.length := by
                  have ht2 := t.2; simp [gcNew] at ht2; omega
                have ht_grp : gcGrp gcNew t = i := by
                  simp [gcGrp, gcNew, hte]
                have hsub_D1 : groupNeighborsAt (gcGraph gcNew G) (gcGrp gcNew) t ⊆ D1 := by
                  intro j hj
                  rw [mem_groupNeighborsAt] at hj
                  obtain ⟨u, w, -, -, hgw, hgu, hadj⟩ := hj
                  rw [ht_grp] at hgw
                  rw [mem_distOne, HPlus_adj]
                  have hu_mem := hgc_mem _ (List.getElem_mem u.2)
                  have hw_mem := hgc_mem _ (List.getElem_mem w.2)
                  change (gcNew[w.1]).2 = i at hgw
                  change (gcNew[u.1]).2 = j at hgu
                  have hne : i ≠ j := by
                    intro hij
                    have hw_adj := hyPrime'_adj i hi_lt (gcNew[w.1]).1 (hgw ▸ hw_mem.2)
                    have hu_adj := hyPrime'_adj i hi_lt (gcNew[u.1]).1
                      ((hgu.trans hij.symm) ▸ hu_mem.2)
                    obtain ⟨xw, hxw, hww⟩ := hw_adj
                    obtain ⟨xu, hxu, huu⟩ := hu_adj
                    exact not_adj_of_evenDiam_le (hX_diam i hi_lt) hg
                      (Finset.mem_coe.mpr hxw) (Finset.mem_coe.mpr hxu) hww huu hadj
                  exact ⟨hi_lt, hgu ▸ hu_mem.1, hne,
                    (gcNew[w.1]).1, hgw ▸ hw_mem.2, (gcNew[u.1]).1, hgu ▸ hu_mem.2, hadj⟩
                exact (Nat.cast_le.mpr (Finset.card_le_card hsub_D1)).trans hdeg
          have hcol_cur : (partBAlg Δ S₁ GC).color es v i G =
              2 * GC.run (gcGraph gcNew G) (gcGrp gcNew)
                ⟨st.gcList.length, by simp [gcNew]⟩ + 1 := by
            rw [partBAlg_color, ← hst_def]
            unfold partBOnQuery
            simp only [hfind]
            split_ifs
            rw [OnlineGroupColoringAlg.run_apply]
            have hpref_gc : prefixGraph (gcGraph gcNew G) st.gcList.length (by simp [gcNew]) =
                gcGraphCons st.gcList (v, i) G := by
              ext a b; rw [prefixGraph_adj]; rfl
            have hgrp_eq : (fun j : Fin (st.gcList.length + 1) ↦
                gcGrp gcNew ⟨j.1, lt_of_lt_of_le j.2 (Nat.succ_le_of_lt (by simp [gcNew]))⟩) =
                gcGrpCons st.gcList (v, i) := rfl
            rw [hpref_gc, hgrp_eq]
          refine
            { bases_eq := by simp [ih'.bases_eq, basesOf_append]
              yPrime_empty_of_ge := hyPrime'_empty
              yPrime_adj := hyPrime'_adj
              gcList_mem_yPrime := hgc_mem
              gc_valid := hgc_valid_new
              sub_queried_sub := fun w hw ↦ by
                rw [queriedOf_append]; exact List.mem_append_left _ (ih'.sub_queried_sub w hw)
              sub_queried_nodup := ih'.sub_queried_nodup
              sub_base_evenDiam := ih'.sub_base_evenDiam
              sub_query_adj := ih'.sub_query_adj
              sub_baseCount_eq := ih'.sub_baseCount_eq
              log_spec := fun le hle ↦ by
                simpa using hlog_preserve gcNew [] st.step2bLog le hle
              log_pairwise := ih'.log_pairwise
              query_rec := fun k hk w j heq ↦ by
                by_cases hk_lt : k < es.length
                · rw [List.getElem_append_left hk_lt] at heq
                  rw [List.take_append_of_le_length (le_of_lt hk_lt)]
                  rcases ih'.query_rec k hk_lt w j heq with
                    ⟨q, hq, bIdx, hsq, hcol⟩ | ⟨g, hg, hgv, hcol⟩
                  · exact Or.inl ⟨q, hq, bIdx, hsq, hcol⟩
                  · right
                    have hg' : g < gcNew.length := lt_of_lt_of_le hg (by simp [gcNew])
                    refine ⟨g, hg', ?_, ?_⟩
                    · simp only [gcNew, List.getElem_append_left hg]; exact hgv
                    · rw [hcol]
                      have hrun_eq :
                          GC.run (gcGraph st.gcList G) (gcGrp st.gcList) ⟨g, hg⟩ =
                          GC.run (gcGraph gcNew G) (gcGrp gcNew) ⟨g, hg'⟩ := by
                        have hcast := GC.run_eq_of_prefix_eq le_rfl (by simp [gcNew])
                          (gcGraph st.gcList G) (gcGraph gcNew G)
                          (gcGrp st.gcList) (gcGrp gcNew) ?_ ?_ ⟨g, hg⟩
                        · exact hcast
                        · ext a b
                          simp only [comap_adj, Fin.castLEEmb_apply, gcGraph, gcNew,
                            Fin.val_castLE, List.getElem_append_left a.2,
                            List.getElem_append_left b.2]
                        · intro a
                          simp only [gcGrp, gcNew, Fin.val_castLE, List.getElem_append_left a.2]
                      rw [hrun_eq]
                · have hke : k = es.length := by simp at hk; omega
                  subst hke
                  simp only [List.getElem_append_right le_rfl, Nat.sub_self,
                    List.getElem_singleton, SubroutineEvent.query.injEq] at heq
                  rcases heq with ⟨rfl, rfl⟩
                  right
                  refine ⟨st.gcList.length, by simp, by simp, ?_⟩
                  rw [List.take_left]
                  exact hcol_cur }
        · -- Step 2-b: merge `D0, D1, D2` into 6 new bases for `S₁` and query `S₁`
          let D0 := distZero i
          let D2 := distTwo r yPrime' G i
          let bIdx := (basesOf st.subEvents).length
          let newBases := partBNewBases st.bases yPrime' D0 D1 D2
          let ev' := st.subEvents ++ newBases
          have hD0_walk : ∀ j ∈ D0, ∃ p : (HPlus st.bases.length yPrime' G).Walk j i,
              p.length = 0 := by
            intro j hj
            rw [mem_distZero.mp hj]
            exact ⟨.nil, rfl⟩
          have hD1_walk : ∀ j ∈ D1, ∃ p : (HPlus st.bases.length yPrime' G).Walk j i,
              p.length = 1 := by
            intro j hj
            exact ⟨.cons (mem_distOne.mp hj).symm .nil, rfl⟩
          have hD2_walk : ∀ j ∈ D2, ∃ p : (HPlus st.bases.length yPrime' G).Walk j i,
              p.length = 2 := by
            intro j hj
            obtain ⟨_, _, m, hm1, hm2⟩ := mem_distTwo.mp hj
            exact ⟨.cons hm2.symm (.cons hm1.symm .nil), rfl⟩
          have hnew_diam : ∀ B ∈ basesOf newBases,
              evenDiam G (B : Set V) ≤ ((5 * dStar + 14 : ℕ) : ℕ∞) := by
            intro B hB
            simp only [newBases, partBNewBases, basesOf_cons_baseAdd, basesOf_nil,
              List.mem_cons, List.not_mem_nil, or_false] at hB
            have hle12 : ((5 * dStar + 12 : ℕ) : ℕ∞) ≤ ((5 * dStar + 14 : ℕ) : ℕ∞) :=
              ENat.natCast_le_natCast.mpr (by omega)
            rcases hB with rfl | rfl | rfl | rfl | rfl | rfl
            · exact (evenDiam_merged_X_le hX_diam hyPrime'_adj (by omega) hD0_walk).trans hle12
            · exact evenDiam_merged_Y_le hX_diam hyPrime'_adj hi_lt (by omega) hD0_walk
            · exact (evenDiam_merged_X_le hX_diam hyPrime'_adj (by omega) hD1_walk).trans hle12
            · exact evenDiam_merged_Y_le hX_diam hyPrime'_adj hi_lt (by omega) hD1_walk
            · exact (evenDiam_merged_X_le hX_diam hyPrime'_adj (by omega) hD2_walk).trans hle12
            · exact evenDiam_merged_Y_le hX_diam hyPrime'_adj hi_lt (by omega) hD2_walk
          have hnew_queried : queriedOf newBases = [] := by
            simp [newBases, partBNewBases]
          have hnew_len : (basesOf newBases).length = 6 := by
            simp [newBases, partBNewBases]
          have hcol_cur : (partBAlg Δ S₁ GC).color es v i G =
              2 * S₁.color ev' v bIdx G := by
            rw [partBAlg_color, ← hst_def]
            unfold partBOnQuery
            simp only [hfind]
            split_ifs
            rfl
          change PartBInv Δ S₁ GC G dStar (es ++ [SubroutineEvent.query v i])
            { bases := st.bases, yPrime := yPrime', gcList := st.gcList,
              subEvents := ev' ++ [SubroutineEvent.query v bIdx],
              step2bLog := st.step2bLog ++ [(i, D0, D1, D2)] }
          refine
            { bases_eq := by simp [ih'.bases_eq, basesOf_append]
              yPrime_empty_of_ge := hyPrime'_empty
              yPrime_adj := hyPrime'_adj
              gcList_mem_yPrime := fun p hp ↦ by
                obtain ⟨hp1, hp2⟩ := ih'.gcList_mem_yPrime p hp
                refine ⟨hp1, ?_⟩
                by_cases hpi : p.2 = i
                · rw [hpi]; simp [yPrime', hpi ▸ hp2]
                · simp [yPrime', Function.update_of_ne hpi, hp2]
              gc_valid := ih'.gc_valid
              sub_queried_sub := fun w hw ↦ by
                simp only [ev', queriedOf_append, hnew_queried, queriedOf_cons_query,
                  queriedOf_nil, List.append_nil, List.mem_append, List.mem_singleton] at hw ⊢
                exact hw.imp (ih'.sub_queried_sub w) id
              sub_queried_nodup := by
                simp only [ev', queriedOf_append, hnew_queried, queriedOf_cons_query,
                  queriedOf_nil, List.append_nil, List.nodup_append]
                refine ⟨ih'.sub_queried_nodup, List.nodup_singleton v, ?_⟩
                intro a ha b hb heq
                rw [List.mem_singleton.mp hb] at heq
                exact hv_notMem_sub (heq ▸ ha)
              sub_base_evenDiam := fun B hB ↦ by
                simp only [ev', basesOf_append, basesOf_cons_query, basesOf_nil,
                  List.append_nil, List.mem_append] at hB
                rcases hB with hB | hB
                · exact ih'.sub_base_evenDiam B hB
                · exact hnew_diam B hB
              sub_query_adj := fun q hq w bIdx' heq ↦ by
                by_cases hq_lt : q < st.subEvents.length
                · have heq' : st.subEvents[q] = .query w bIdx' := by
                    simpa [ev', List.append_assoc, List.getElem_append_left hq_lt] using heq
                  have htake :
                      (ev' ++ [SubroutineEvent.query v bIdx]).take q = st.subEvents.take q := by
                    simp [ev', List.append_assoc, List.take_append_of_le_length (le_of_lt hq_lt)]
                  rw [htake]
                  exact ih'.sub_query_adj q hq_lt w bIdx' heq'
                · have hqe : q = ev'.length := by
                    by_contra hne
                    have hlt_ev : q < ev'.length := by simp at hq; omega
                    have hmem_nb : (ev' ++ [SubroutineEvent.query v bIdx])[q] ∈ newBases := by
                      rw [List.getElem_append_left hlt_ev,
                        List.getElem_append_right (Nat.le_of_not_lt hq_lt)]
                      exact List.getElem_mem (by simp [ev'] at hlt_ev; omega)
                    rw [heq] at hmem_nb
                    simp [newBases, partBNewBases] at hmem_nb
                  subst hqe
                  simp only [List.getElem_append_right le_rfl, Nat.sub_self,
                    List.getElem_singleton, SubroutineEvent.query.injEq] at heq
                  rcases heq with ⟨rfl, rfl⟩
                  rw [List.take_left]
                  have hbIdx_lt' : bIdx < (basesOf ev').length := by
                    simp [ev', bIdx, basesOf_append, hnew_len]
                  refine ⟨hbIdx_lt', xv, ?_, hv_adj_xv⟩
                  have hget : (basesOf ev')[bIdx] = mergeBases st.bases D0 := by
                    simp [ev', bIdx, basesOf_append, newBases, partBNewBases]
                  rw [hget, mem_mergeBases]
                  exact ⟨i, by simp [D0, mem_distZero], hi_lt, hxv_mem⟩
              sub_baseCount_eq := by
                simp only [ev', basesOf_append, basesOf_cons_query, basesOf_nil, List.append_nil,
                  List.length_append, List.length_singleton, hnew_len, ih'.sub_baseCount_eq]
                omega
              log_spec := fun le hle ↦ by
                simp only [List.mem_append, List.mem_singleton] at hle
                rcases hle with hle | rfl
                · simpa [ev', List.append_assoc] using
                    hlog_preserve st.gcList (newBases ++ [SubroutineEvent.query v bIdx])
                      (st.step2bLog ++ [(i, D0, D1, D2)]) le hle
                · have hnb_sub : ∀ B ∈ basesOf newBases,
                      B ∈ basesOf (ev' ++ [SubroutineEvent.query v bIdx]) := fun B hB ↦ by
                    simp only [ev', basesOf_append, basesOf_cons_query, basesOf_nil,
                      List.append_nil, List.mem_append]
                    exact Or.inr hB
                  refine
                    { z_lt := hi_lt
                      D0_eq := distZero_eq i
                      D1_sub := fun j hj ↦
                        ⟨((HPlus_adj ..).mp (mem_distOne.mp hj)).2.1, mem_distOne.mp hj⟩
                      D2_sub := fun j hj ↦ by
                        obtain ⟨_, _, _, _, hm2⟩ := mem_distTwo.mp hj
                        exact ((HPlus_adj ..).mp hm2).2.1
                      D1_card_gt := lt_of_not_ge hdeg
                      base_D0_mem := hnb_sub _ (by simp [newBases, partBNewBases])
                      base_D1_mem := hnb_sub _ (by simp [newBases, partBNewBases])
                      base_D2_mem := hnb_sub _ (by simp [newBases, partBNewBases])
                      yPrime_D0_mem := hnb_sub _ (by simp [newBases, partBNewBases])
                      yPrime_D1_mem := hnb_sub _ (by simp [newBases, partBNewBases])
                      yPrime_D2_mem := hnb_sub _ (by simp [newBases, partBNewBases])
                      nbr_z_mem := fun b hb ↦ mem_distOne.mpr hb
                      nbr_D1_mem := fun m hm b hb ↦ by
                        simp only [Finset.mem_union]
                        by_cases hbi : b = i
                        · exact Or.inl (Or.inl (by rw [hbi]; simp [D0, mem_distZero]))
                        · by_cases hba : (HPlus st.bases.length yPrime' G).Adj i b
                          · exact Or.inl (Or.inr (mem_distOne.mpr hba))
                          · exact Or.inr (mem_distTwo.mpr ⟨hbi, hba, m, mem_distOne.mp hm, hb⟩) }
              log_pairwise := by
                rw [List.pairwise_append]
                refine ⟨ih'.log_pairwise, List.pairwise_singleton _ _, ?_⟩
                intro le hle le₂ hle₂
                rw [List.mem_singleton.mp hle₂]
                exact hi_notMem_log le hle
              query_rec := fun k hk w j heq ↦ by
                by_cases hk_lt : k < es.length
                · rw [List.getElem_append_left hk_lt] at heq
                  dsimp only [ev']
                  rw [List.append_assoc]
                  exact hqrec_prev_sub (newBases ++ [SubroutineEvent.query v bIdx]) k hk_lt w j heq
                · have hke : k = es.length := by simp at hk; omega
                  subst hke
                  simp only [List.getElem_append_right le_rfl, Nat.sub_self,
                    List.getElem_singleton, SubroutineEvent.query.injEq] at heq
                  rcases heq with ⟨rfl, rfl⟩
                  left
                  refine ⟨ev'.length, by simp, bIdx, by simp, ?_⟩
                  rw [List.take_left, List.take_left]
                  exact hcol_cur }

/-! ### 4. Structural Lemmas and Lemma `lem:general-b` -/

/-- Formalization of Remark `remark:alg-future` (`main.tex:411-413`): after Step 2-b has been
performed on `(z, D0, D1, D2)`, any subsequent valid query `(v, j)` with `j ∈ D0 ∪ D1 ∪ D2` is
processed in Step 1 (hence `yPrime` and `gcList` remain unchanged). -/
theorem partB_remark_alg_future {V : Type*} (Δ : ℝ) (S₁ : SubroutineAlg V)
    (GC : OnlineGroupColoringAlg) {G : SimpleGraph V} {rStar : ℝ} {dStar : ℕ}
    (hg : ((dStar + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth)
    {es : List (SubroutineEvent V)} {v : V} {j : ℕ}
    (hvalid : ValidSubroutineInput G rStar dStar (es ++ [.query v j]))
    {z : ℕ} {D0 D1 D2 : Finset ℕ}
    (hlog : (z, D0, D1, D2) ∈ (partBRun Δ S₁ GC G es).step2bLog)
    (hj : j ∈ D0 ∪ D1 ∪ D2) :
    (partBRun Δ S₁ GC G (es ++ [.query v j])).yPrime = (partBRun Δ S₁ GC G es).yPrime ∧
      (partBRun Δ S₁ GC G (es ++ [.query v j])).gcList = (partBRun Δ S₁ GC G es).gcList := by
  classical
  have hinv := partBInv_holds Δ S₁ GC hg es (validSubroutineInput_of_append hvalid)
  set st := partBRun Δ S₁ GC G es with hst_def
  have hs := hinv.log_spec _ hlog
  have hq_outer := hvalid.query_adj es.length (by simp) v j (by simp)
  rw [List.take_left, ← hinv.bases_eq] at hq_outer
  obtain ⟨hj_lt, xv, hxv_mem, hv_adj_xv⟩ := hq_outer
  have hex : ∃ B ∈ basesOf st.subEvents, ∃ u ∈ B, G.Adj v u := by
    simp only [Finset.mem_union] at hj
    rcases hj with (hj0 | hj1) | hj2
    · exact ⟨mergeBases st.bases D0, hs.base_D0_mem, xv,
        mem_mergeBases.mpr ⟨j, hj0, hj_lt, hxv_mem⟩, hv_adj_xv⟩
    · exact ⟨mergeBases st.bases D1, hs.base_D1_mem, xv,
        mem_mergeBases.mpr ⟨j, hj1, hj_lt, hxv_mem⟩, hv_adj_xv⟩
    · exact ⟨mergeBases st.bases D2, hs.base_D2_mem, xv,
        mem_mergeBases.mpr ⟨j, hj2, hj_lt, hxv_mem⟩, hv_adj_xv⟩
  have hne_none :
      (basesOf st.subEvents).findIdx? (fun B ↦ decide (∃ u ∈ B, G.Adj v u)) ≠ none := by
    intro hnone
    obtain ⟨B, hB, u, hu, hadj⟩ := hex
    have hfalse := List.findIdx?_eq_none_iff.mp hnone B hB
    have htrue : decide (∃ u ∈ B, G.Adj v u) = true :=
      decide_eq_true (⟨u, hu, hadj⟩ : ∃ u ∈ B, G.Adj v u)
    rw [htrue] at hfalse
    exact Bool.noConfusion hfalse
  obtain ⟨bIdx, hbIdx⟩ := Option.ne_none_iff_exists'.mp hne_none
  rw [partBRun_append_query, ← hst_def]
  unfold partBOnQuery
  simp only [hbIdx, and_self]

/-- Generalized Lemma `lem:x2-diameter` (`main.tex:421-423`): every base added to the inner
subroutine `S₁` has even-diameter at most `5 * dStar + 14`. -/
theorem partB_bases_evenDiam_le {V : Type*} (Δ : ℝ) (S₁ : SubroutineAlg V)
    (GC : OnlineGroupColoringAlg) {G : SimpleGraph V} {rStar : ℝ} {dStar : ℕ}
    (hg : ((dStar + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth)
    {es : List (SubroutineEvent V)} (hvalid : ValidSubroutineInput G rStar dStar es)
    {B : Finset V} (hB : B ∈ basesOf (partBRun Δ S₁ GC G es).subEvents) :
    evenDiam G (B : Set V) ≤ ((5 * dStar + 14 : ℕ) : ℕ∞) :=
  (partBInv_holds Δ S₁ GC hg es hvalid).sub_base_evenDiam B hB

/-- Generalized Lemma `lem:x2-dist3` (`main.tex:447-449`): any two distinct centers `z₁, z₂`
logged in Step 2-b are at distance at least `3` apart in the final graph `H⁺`. -/
theorem partB_centers_dist_ge_three {V : Type*} (Δ : ℝ) (S₁ : SubroutineAlg V)
    (GC : OnlineGroupColoringAlg) {G : SimpleGraph V} {rStar : ℝ} {dStar : ℕ}
    (hg : ((dStar + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth)
    {es : List (SubroutineEvent V)} (hvalid : ValidSubroutineInput G rStar dStar es)
    {a b : ℕ} (ha : a < (partBRun Δ S₁ GC G es).step2bLog.length)
    (hb : b < (partBRun Δ S₁ GC G es).step2bLog.length) (hab : a ≠ b) :
    let st := partBRun Δ S₁ GC G es
    let H := HPlus st.bases.length st.yPrime G
    let za := (st.step2bLog[a]).1
    let zb := (st.step2bLog[b]).1
    za ≠ zb ∧ ¬ H.Adj za zb ∧ ∀ m : ℕ, ¬ (H.Adj za m ∧ H.Adj m zb) := by
  have hinv := partBInv_holds Δ S₁ GC hg es hvalid
  set st := partBRun Δ S₁ GC G es
  set H := HPlus st.bases.length st.yPrime G
  suffices hlt : ∀ {a b : ℕ} (ha : a < st.step2bLog.length) (hb : b < st.step2bLog.length),
      a < b → (st.step2bLog[a]).1 ≠ (st.step2bLog[b]).1 ∧
        ¬ H.Adj (st.step2bLog[a]).1 (st.step2bLog[b]).1 ∧
        ∀ m : ℕ, ¬ (H.Adj (st.step2bLog[a]).1 m ∧ H.Adj m (st.step2bLog[b]).1) by
    rcases lt_or_gt_of_ne hab with h | h
    · exact hlt ha hb h
    · obtain ⟨hne, hna, hn2⟩ := hlt hb ha h
      exact ⟨hne.symm, fun h' ↦ hna h'.symm, fun m ⟨h1, h2⟩ ↦ hn2 m ⟨h2.symm, h1.symm⟩⟩
  intro a b ha hb hlt
  have hnot := (List.pairwise_iff_getElem.mp hinv.log_pairwise) a b ha hb hlt
  have hs := hinv.log_spec _ (List.getElem_mem ha)
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    apply hnot
    rw [← heq]
    exact Finset.mem_union_left _ (Finset.mem_union_left _ (by rw [hs.D0_eq]; simp))
  · intro hadj
    apply hnot
    exact Finset.mem_union_left _ (Finset.mem_union_right _ (hs.nbr_z_mem _ hadj))
  · rintro m ⟨h1, h2⟩
    exact hnot (hs.nbr_D1_mem m (hs.nbr_z_mem m h1) _ h2)

/-- Generalized Lemma `lem:x2-size` (`main.tex:459-461`): for `0 < Δ`, at most `6 * r* / Δ` bases
are added to the inner subroutine `S₁`. -/
theorem partB_baseCount_le {V : Type*} {Δ : ℝ} (hΔ : 0 < Δ) (S₁ : SubroutineAlg V)
    (GC : OnlineGroupColoringAlg) {G : SimpleGraph V} {rStar : ℝ} {dStar : ℕ}
    (hg : ((dStar + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth)
    {es : List (SubroutineEvent V)} (hvalid : ValidSubroutineInput G rStar dStar es) :
    ((basesOf (partBRun Δ S₁ GC G es).subEvents).length : ℝ) ≤ 6 * rStar / Δ := by
  classical
  have hinv := partBInv_holds Δ S₁ GC hg es hvalid
  set st := partBRun Δ S₁ GC G es
  let L := st.step2bLog
  let f : Fin L.length → Finset ℕ := fun idx ↦ (L[idx.1]).2.2.1
  have hdisj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin L.length)) f := by
    intro idx₁ _ idx₂ _ hne
    change Disjoint (f idx₁) (f idx₂)
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    have hs₁ := hinv.log_spec _ (List.getElem_mem idx₁.2)
    have hs₂ := hinv.log_spec _ (List.getElem_mem idx₂.2)
    have hdist := partB_centers_dist_ge_three Δ S₁ GC hg hvalid idx₁.2 idx₂.2
      (Fin.val_ne_of_ne hne)
    exact hdist.2.2 m ⟨(hs₁.D1_sub m hm₁).2, (hs₂.D1_sub m hm₂).2.symm⟩
  have hsub_range : (Finset.univ : Finset (Fin L.length)).biUnion f ⊆
      Finset.range st.bases.length := by
    intro m hm
    rw [Finset.mem_biUnion] at hm
    obtain ⟨idx, _, hmf⟩ := hm
    have hs := hinv.log_spec _ (List.getElem_mem idx.2)
    exact Finset.mem_range.mpr (hs.D1_sub m hmf).1
  have hsum_le : ∑ idx : Fin L.length, (f idx).card ≤ st.bases.length := by
    rw [← Finset.card_biUnion hdisj]
    exact (Finset.card_le_card hsub_range).trans (by simp)
  have hsum_ge : (L.length : ℝ) * Δ ≤ ∑ idx : Fin L.length, ((f idx).card : ℝ) := by
    have hterm : ∀ idx : Fin L.length, Δ ≤ ((f idx).card : ℝ) := fun idx ↦
      le_of_lt (hinv.log_spec _ (List.getElem_mem idx.2)).D1_card_gt
    calc (L.length : ℝ) * Δ
        = ∑ _idx : Fin L.length, Δ := by simp
      _ ≤ ∑ idx : Fin L.length, ((f idx).card : ℝ) :=
          Finset.sum_le_sum fun idx _ ↦ hterm idx
  have hbase_le : (st.bases.length : ℝ) ≤ rStar := by
    rw [hinv.bases_eq]; exact hvalid.baseCount_le
  have hL_mul : (L.length : ℝ) * Δ ≤ rStar := by
    calc (L.length : ℝ) * Δ
        ≤ ∑ idx : Fin L.length, ((f idx).card : ℝ) := hsum_ge
      _ = ((∑ idx : Fin L.length, (f idx).card : ℕ) : ℝ) := by push_cast; rfl
      _ ≤ (st.bases.length : ℝ) := Nat.cast_le.mpr hsum_le
      _ ≤ rStar := hbase_le
  rw [hinv.sub_baseCount_eq, Nat.cast_mul, Nat.cast_ofNat, le_div_iff₀ hΔ]
  linarith

/-- Generalized Lemma `lem:special-valid` (`main.tex:467-469`): for `0 < Δ` and graphs with odd
girth at least `dStar + 5`, both the induced online group coloring instance and the induced
`(6 * rStar / Δ, 5 * dStar + 14)`-subroutine input are valid. -/
theorem partB_inputs_valid {V : Type*} {Δ : ℝ} (hΔ : 0 < Δ) (S₁ : SubroutineAlg V)
    (GC : OnlineGroupColoringAlg) {G : SimpleGraph V} {rStar : ℝ} {dStar : ℕ}
    (hg : ((dStar + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth)
    {es : List (SubroutineEvent V)} (hvalid : ValidSubroutineInput G rStar dStar es) :
    let st := partBRun Δ S₁ GC G es
    ValidGroupInstance (gcGraph st.gcList G) (gcGrp st.gcList) Δ ∧
      ValidSubroutineInput G (6 * rStar / Δ) (5 * dStar + 14) st.subEvents := by
  have hinv := partBInv_holds Δ S₁ GC hg es hvalid
  refine ⟨hinv.gc_valid, ?_⟩
  exact
    { baseCount_le := partB_baseCount_le hΔ S₁ GC hg hvalid
      base_evenDiam := hinv.sub_base_evenDiam
      queried_nodup := hinv.sub_queried_nodup
      query_adj := hinv.sub_query_adj }

/-- Correctness and color bound for `partBAlg Δ S₁ GC` given any valid inner solver `S₁` and valid
online group coloring algorithm `GC`. -/
theorem partBAlg_spec {V : Type*} (Δ : ℝ) (S₁ : SubroutineAlg V)
    (GC : OnlineGroupColoringAlg) {G : SimpleGraph V} {rStar : ℝ} {dStar : ℕ}
    (hg : ((dStar + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth)
    {es : List (SubroutineEvent V)} (hvalid : ValidSubroutineInput G rStar dStar es)
    (hS₁ : S₁.ValidOn G (partBRun Δ S₁ GC G es).subEvents)
    (hGC : GC.ValidOn (gcGraph (partBRun Δ S₁ GC G es).gcList G)
      (gcGrp (partBRun Δ S₁ GC G es).gcList)) :
    (partBAlg Δ S₁ GC).ValidOn G es ∧
      (partBAlg Δ S₁ GC).numColors G es ≤
        S₁.numColors G (partBRun Δ S₁ GC G es).subEvents +
          GC.numColors (gcGraph (partBRun Δ S₁ GC G es).gcList G)
            (gcGrp (partBRun Δ S₁ GC G es).gcList) := by
  classical
  have hinv := partBInv_holds Δ S₁ GC hg es hvalid
  set st := partBRun Δ S₁ GC G es
  constructor
  · rw [SubroutineAlg.validOn_iff]
    intro k₁ hk₁ k₂ hk₂ v₁ v₂ i₁ i₂ he₁ he₂ hadj heq
    rcases hinv.query_rec k₁ hk₁ v₁ i₁ he₁ with
      ⟨q₁, hq₁, b₁, hsq₁, hcol₁⟩ | ⟨g₁, hg₁, hgv₁, hcol₁⟩
    · rcases hinv.query_rec k₂ hk₂ v₂ i₂ he₂ with
        ⟨q₂, hq₂, b₂, hsq₂, hcol₂⟩ | ⟨g₂, hg₂, hgv₂, hcol₂⟩
      · rw [hcol₁, hcol₂] at heq
        have hc : S₁.color (st.subEvents.take q₁) v₁ b₁ G =
            S₁.color (st.subEvents.take q₂) v₂ b₂ G := by omega
        exact (SubroutineAlg.validOn_iff _ _ _).mp hS₁ q₁ hq₁ q₂ hq₂ v₁ v₂ b₁ b₂ hsq₁ hsq₂ hadj hc
      · rw [hcol₁, hcol₂] at heq; omega
    · rcases hinv.query_rec k₂ hk₂ v₂ i₂ he₂ with
        ⟨q₂, hq₂, b₂, hsq₂, hcol₂⟩ | ⟨g₂, hg₂, hgv₂, hcol₂⟩
      · rw [hcol₁, hcol₂] at heq; omega
      · rw [hcol₁, hcol₂] at heq
        have hc : GC.run (gcGraph st.gcList G) (gcGrp st.gcList) ⟨g₁, hg₁⟩ =
            GC.run (gcGraph st.gcList G) (gcGrp st.gcList) ⟨g₂, hg₂⟩ := by omega
        have hadj_gc : (gcGraph st.gcList G).Adj ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ := by
          simp only [gcGraph, hgv₁, hgv₂]; exact hadj
        exact (OnlineGroupColoringAlg.validOn_iff _ _ _).mp hGC ⟨g₁, hg₁⟩ ⟨g₂, hg₂⟩ hadj_gc hc
  · rw [SubroutineAlg.numColors_eq, SubroutineAlg.numColors_eq, OnlineGroupColoringAlg.numColors_eq]
    let sEven := (S₁.usedColorSet G st.subEvents).image (fun c ↦ 2 * c)
    let sOdd := (Finset.univ.image (GC.run (gcGraph st.gcList G) (gcGrp st.gcList))).image
      (fun c ↦ 2 * c + 1)
    have hsub : (partBAlg Δ S₁ GC).usedColorSet G es ⊆ sEven ∪ sOdd := by
      intro c hc
      rw [SubroutineAlg.mem_usedColorSet] at hc
      obtain ⟨k, hk, v, i, he, rfl⟩ := hc
      rw [Finset.mem_union]
      rcases hinv.query_rec k hk v i he with ⟨q, hq, bIdx, hsq, hcol⟩ | ⟨g, hg, _, hcol⟩
      · left
        rw [hcol, Finset.mem_image]
        refine ⟨S₁.color (st.subEvents.take q) v bIdx G, ?_, rfl⟩
        rw [SubroutineAlg.mem_usedColorSet]
        exact ⟨q, hq, v, bIdx, hsq, rfl⟩
      · right
        rw [hcol, Finset.mem_image]
        exact ⟨GC.run (gcGraph st.gcList G) (gcGrp st.gcList) ⟨g, hg⟩,
          Finset.mem_image_of_mem _ (Finset.mem_univ _), rfl⟩
    calc ((partBAlg Δ S₁ GC).usedColorSet G es).card
        ≤ (sEven ∪ sOdd).card := Finset.card_le_card hsub
      _ ≤ sEven.card + sOdd.card := Finset.card_union_le _ _
      _ ≤ (S₁.usedColorSet G st.subEvents).card +
            (Finset.univ.image (GC.run (gcGraph st.gcList G) (gcGrp st.gcList))).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le

/-- Lemma `lem:general-b` (`main.tex:509-511`): for any real parameter `Δ ≥ 1`, on graphs with odd
girth at least `dStar + 5`, the `(rStar, dStar)`-subroutine reduces deterministically to the
`(6 * rStar / Δ, 5 * dStar + 14)`-subroutine using at most `Δ ^ 2 + 2` extra colors. -/
theorem lem_general_b {V : Type*} {Δ : ℝ} (hΔ : 1 ≤ Δ) {rStar : ℝ} {dStar : ℕ}
    (S₁ : SubroutineAlg V) {B : ℝ}
    (hS₁ : ∀ (G : SimpleGraph V) (es : List (SubroutineEvent V)),
      ((dStar + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth →
      ValidSubroutineInput G (6 * rStar / Δ) (5 * dStar + 14) es →
      S₁.ValidOn G es ∧ (S₁.numColors G es : ℝ) ≤ B) :
    ∃ S₀ : SubroutineAlg V,
      ∀ (G : SimpleGraph V) (es : List (SubroutineEvent V)),
        ((dStar + 5 : ℕ) : ℕ∞) ≤ G.eoddGirth →
        ValidSubroutineInput G rStar dStar es →
        S₀.ValidOn G es ∧ (S₀.numColors G es : ℝ) ≤ B + (Δ ^ 2 + 2) := by
  have hΔ_pos : 0 < Δ := by linarith
  have hΔ_nonneg : 0 ≤ Δ := by linarith
  refine ⟨partBAlg Δ S₁ groupColorAlg, fun G es hg hvalid ↦ ?_⟩
  have ⟨hgc_valid, hsub_valid⟩ := partB_inputs_valid hΔ_pos S₁ groupColorAlg hg hvalid
  have ⟨hS₁_valid, hS₁_cols⟩ := hS₁ G _ hg hsub_valid
  have hGC_valid := groupColorAlg_valid hΔ_nonneg hgc_valid
  have hGC_cols := groupColorAlg_numColors_le hΔ_nonneg hgc_valid
  have ⟨hvalid_out, hcols_out⟩ :=
    partBAlg_spec Δ S₁ groupColorAlg hg hvalid hS₁_valid hGC_valid
  refine ⟨hvalid_out, ?_⟩
  have hcast : ((partBAlg Δ S₁ groupColorAlg).numColors G es : ℝ) ≤
      (S₁.numColors G (partBRun Δ S₁ groupColorAlg G es).subEvents : ℝ) +
        (groupColorAlg.numColors (gcGraph (partBRun Δ S₁ groupColorAlg G es).gcList G)
          (gcGrp (partBRun Δ S₁ groupColorAlg G es).gcList) : ℝ) := by
    exact_mod_cast hcols_out
  linarith

end Papers.arxiv_2604_27690
