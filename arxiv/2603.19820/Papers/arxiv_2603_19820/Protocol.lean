module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Elvio G. Amparore, "Range-Based Set
   Reconciliation via Range-Summarizable Order-Statistics Stores", arXiv:2603.19820,
   https://arxiv.org/abs/2603.19820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_19820.Model
import Mathlib.Tactic.Ring

/-!
# RBSR Step and Balanced Rank Splitting over RSOS

Formalization of Algorithms 1 (`alg:rbsr-step`) and 2 (`alg:split-by-rank`) from Section 4
(`sec:protocol`) of Elvio G. Amparore,
*"Range-Based Set Reconciliation via Range-Summarizable Order-Statistics Stores"*
(`arXiv:2603.19820`).

## Main definitions

- `normalizeCuts`, `normalizeCutsM`, `consecutiveRanges`: cut deduplication and child-range
  extraction.
- `splitByRank`, `splitByRankM`: balanced splitting by rank (Algorithm 2, `alg:split-by-rank`).
- `Response`, `respond`, `respondM`: responder step at a peer (Algorithm 1, `alg:rbsr-step`).

## Main results

- `rawCuts_eq_ofFn_canonicalBalancedPartition`, `splitByRank_spec`: `SplitByRank` computes the
  normalized balanced `b`-partition of `[l, u)`.
- `splitByRank_child_balanced`, `splitByRank_child_card_lt`: each child range has cardinality
  `⌊m/b⌋` or `⌈m/b⌉`, strictly smaller than `m` when `b ≥ 2` and `m ≥ 2`.
- `time_respondM_le_skip`, `time_respondM_le_idList`, `time_respondM_le_split`: generic
  single-step responder cost bounds in terms of the underlying RSOS operation times.
-/

public section

universe u v w

namespace Papers.arxiv_2603_19820

open Cslib.Algorithms.Lean

/-! ### Cut normalization and consecutive child ranges -/

section Cuts

variable {α : Type u}

/-- Remove consecutive duplicate cuts from a boundary list (`NormalizeCuts`, `main.tex:639-641`). -/
@[expose] def normalizeCuts [DecidableEq α] : List (Bound α) → List (Bound α)
  | [] => []
  | [a] => [a]
  | a :: b :: rest =>
    if a = b then normalizeCuts (b :: rest) else a :: normalizeCuts (b :: rest)

/-- `normalizeCuts` on the empty list. -/
theorem normalizeCuts_nil [DecidableEq α] :
    normalizeCuts ([] : List (Bound α)) = [] := rfl

/-- `normalizeCuts` on a singleton list. -/
theorem normalizeCuts_singleton [DecidableEq α] (a : Bound α) :
    normalizeCuts [a] = [a] := rfl

/-- `normalizeCuts` on a list of at least two cuts. -/
theorem normalizeCuts_cons_cons [DecidableEq α] (a b : Bound α) (rest : List (Bound α)) :
    normalizeCuts (a :: b :: rest) =
      if a = b then normalizeCuts (b :: rest) else a :: normalizeCuts (b :: rest) := rfl

/-- Cost-tracked cut normalization charging `1` tick per element inspected. -/
@[expose] def normalizeCutsM [DecidableEq α] : List (Bound α) → TimeM ℕ (List (Bound α))
  | [] => tickAdd 1 (pure [])
  | [a] => tickAdd 1 (pure [a])
  | a :: b :: rest =>
    tickAdd 1 <| Bind.bind (normalizeCutsM (b :: rest)) fun tail ↦
      pure (if a = b then tail else a :: tail)

/-- `normalizeCutsM` returns `normalizeCuts`. -/
@[simp] theorem ret_normalizeCutsM [DecidableEq α] (cs : List (Bound α)) :
    (normalizeCutsM cs).ret = normalizeCuts cs := by
  match cs with
  | [] => rfl
  | [_] => rfl
  | a :: b :: rest =>
    have ih := ret_normalizeCutsM (b :: rest)
    by_cases h : a = b <;> simp [normalizeCutsM, normalizeCuts, h, ih]

/-- `normalizeCutsM` charges at most `cs.length + 1` ticks. -/
theorem time_normalizeCutsM_le [DecidableEq α] (cs : List (Bound α)) :
    (normalizeCutsM cs).time ≤ cs.length + 1 := by
  match cs with
  | [] => simp [normalizeCutsM]
  | [_] => simp [normalizeCutsM]
  | a :: b :: rest =>
    have ih := time_normalizeCutsM_le (b :: rest)
    simp only [List.length_cons] at ih ⊢
    simp only [normalizeCutsM, time_tickAdd, TimeM.time_bind, TimeM.time_pure, add_zero]
    omega

/-- Length does not increase under `normalizeCuts`. -/
theorem length_normalizeCuts_le [DecidableEq α] (cs : List (Bound α)) :
    (normalizeCuts cs).length ≤ cs.length := by
  match cs with
  | [] => simp [normalizeCuts]
  | [_] => simp [normalizeCuts]
  | a :: b :: rest =>
    have ih := length_normalizeCuts_le (b :: rest)
    simp only [List.length_cons] at ih ⊢
    by_cases h : a = b <;> simp [normalizeCuts, h] <;> omega

/-- `normalizeCuts` preserves the first cut. -/
theorem head?_normalizeCuts [DecidableEq α] (cs : List (Bound α)) :
    (normalizeCuts cs).head? = cs.head? := by
  match cs with
  | [] => simp [normalizeCuts]
  | [_] => simp [normalizeCuts]
  | a :: b :: rest =>
    have ih := head?_normalizeCuts (b :: rest)
    by_cases h : a = b
    · subst h; simp [normalizeCuts, ih]
    · simp [normalizeCuts, h]

/-- `normalizeCuts` preserves the last cut. -/
theorem getLast?_normalizeCuts [DecidableEq α] (cs : List (Bound α)) :
    (normalizeCuts cs).getLast? = cs.getLast? := by
  match cs with
  | [] => simp [normalizeCuts]
  | [_] => simp [normalizeCuts]
  | a :: b :: rest =>
    have ih := getLast?_normalizeCuts (b :: rest)
    by_cases h : a = b
    · simp [normalizeCuts, h, ih]
    · have hne : normalizeCuts (b :: rest) ≠ [] := by
        intro hnil
        have := head?_normalizeCuts (b :: rest)
        simp [hnil] at this
      simp [normalizeCuts, h, List.getLast?_cons_of_ne_nil hne, ih]

/-- Membership is preserved by `normalizeCuts`. -/
theorem mem_normalizeCuts [DecidableEq α] {cs : List (Bound α)} {x : Bound α} :
    x ∈ normalizeCuts cs ↔ x ∈ cs := by
  match cs with
  | [] => simp [normalizeCuts]
  | [_] => simp [normalizeCuts]
  | a :: b :: rest =>
    have ih := mem_normalizeCuts (cs := b :: rest) (x := x)
    by_cases h : a = b
    · subst h; simp [normalizeCuts, ih]
    · simp [normalizeCuts, h, ih]

/-- Extract consecutive half-open child ranges `[(c₀, c₁), (c₁, c₂), ...]` from a cut list. -/
@[expose] def consecutiveRanges : List (Bound α) → List (Bound α × Bound α)
  | [] => []
  | [_] => []
  | a :: b :: rest => (a, b) :: consecutiveRanges (b :: rest)

/-- `consecutiveRanges` on the empty list. -/
theorem consecutiveRanges_nil :
    consecutiveRanges ([] : List (Bound α)) = [] := rfl

/-- `consecutiveRanges` on a singleton list. -/
theorem consecutiveRanges_singleton (a : Bound α) :
    consecutiveRanges [a] = [] := rfl

/-- `consecutiveRanges` on a list of at least two cuts. -/
theorem consecutiveRanges_cons_cons (a b : Bound α) (rest : List (Bound α)) :
    consecutiveRanges (a :: b :: rest) = (a, b) :: consecutiveRanges (b :: rest) := rfl

/-- The number of consecutive ranges is `cs.length - 1`. -/
@[simp] theorem length_consecutiveRanges (cs : List (Bound α)) :
    (consecutiveRanges cs).length = cs.length - 1 := by
  match cs with
  | [] => simp [consecutiveRanges]
  | [_] => simp [consecutiveRanges]
  | _ :: b :: rest =>
    have ih := length_consecutiveRanges (b :: rest)
    simp only [consecutiveRanges, List.length_cons, ih]
    omega

/-- Every range in `consecutiveRanges (normalizeCuts cs)` already appears in
`consecutiveRanges cs`. -/
theorem mem_consecutiveRanges_of_normalizeCuts [DecidableEq α]
    {cs : List (Bound α)} {p : Bound α × Bound α}
    (hp : p ∈ consecutiveRanges (normalizeCuts cs)) : p ∈ consecutiveRanges cs := by
  match cs with
  | [] => simp [normalizeCuts, consecutiveRanges] at hp
  | [_] => simp [normalizeCuts, consecutiveRanges] at hp
  | a :: b :: rest =>
    by_cases h : a = b
    · simp only [normalizeCuts, h, ↓reduceIte] at hp
      exact List.mem_cons_of_mem _ (mem_consecutiveRanges_of_normalizeCuts hp)
    · simp only [normalizeCuts, h, ↓reduceIte] at hp
      cases htail : normalizeCuts (b :: rest) with
      | nil =>
        have hhead := head?_normalizeCuts (b :: rest)
        simp [htail] at hhead
      | cons c tail =>
        have hhead := head?_normalizeCuts (b :: rest)
        rw [htail] at hhead
        have hcb : c = b := Option.some.inj hhead
        subst hcb
        rw [htail] at hp
        simp only [consecutiveRanges, List.mem_cons] at hp ⊢
        rcases hp with rfl | hp'
        · exact Or.inl rfl
        · rw [← htail] at hp'
          exact Or.inr (mem_consecutiveRanges_of_normalizeCuts hp')

section OrderCuts

variable [LinearOrder α]

/-- Normalizing a nondecreasing cut list produces a strictly increasing cut list. -/
theorem pairwise_lt_normalizeCuts {cs : List (Bound α)} (h : cs.Pairwise (· ≤ ·)) :
    (normalizeCuts cs).Pairwise (· < ·) := by
  match cs with
  | [] => simp [normalizeCuts]
  | [_] => simp [normalizeCuts]
  | a :: b :: rest =>
    rw [List.pairwise_cons] at h
    have ih := pairwise_lt_normalizeCuts h.2
    by_cases hab : a = b
    · simp [normalizeCuts, hab, ih]
    · simp only [normalizeCuts, hab, ↓reduceIte, List.pairwise_cons]
      refine ⟨fun y hy ↦ ?_, ih⟩
      rw [mem_normalizeCuts] at hy
      have hle : a ≤ b := h.1 b (List.mem_cons_self ..)
      have hlt : a < b := lt_of_le_of_ne hle hab
      rcases List.mem_cons.mp hy with rfl | hy'
      · exact hlt
      · have hby : b ≤ y := (List.pairwise_cons.mp h.2).1 y hy'
        exact lt_of_lt_of_le hlt hby

/-- Every range `(c₁, c₂)` of a strictly increasing cut list satisfies `c₁ < c₂`. -/
theorem lt_of_mem_consecutiveRanges {cs : List (Bound α)} (h : cs.Pairwise (· < ·))
    {p : Bound α × Bound α} (hp : p ∈ consecutiveRanges cs) : p.1 < p.2 := by
  match cs with
  | [] => simp [consecutiveRanges] at hp
  | [_] => simp [consecutiveRanges] at hp
  | a :: b :: rest =>
    rw [List.pairwise_cons] at h
    simp only [consecutiveRanges, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · exact h.1 b (List.mem_cons_self ..)
    · exact lt_of_mem_consecutiveRanges h.2 hp'

/-- Every range `(c₁, c₂)` of a nondecreasing cut list lies inside `[l, u]` when `head? = some l`
and `getLast? = some u`. -/
theorem bounds_of_mem_consecutiveRanges {cs : List (Bound α)} {l u : Bound α}
    (h : cs.Pairwise (· ≤ ·)) (hhead : cs.head? = some l) (hlast : cs.getLast? = some u)
    {p : Bound α × Bound α} (hp : p ∈ consecutiveRanges cs) :
    l ≤ p.1 ∧ p.1 ≤ p.2 ∧ p.2 ≤ u := by
  match cs with
  | [] => simp [consecutiveRanges] at hp
  | [_] => simp [consecutiveRanges] at hp
  | a :: b :: rest =>
    have ha : a = l := Option.some.inj hhead
    subst ha
    rw [List.pairwise_cons] at h
    have hab : a ≤ b := h.1 b (List.mem_cons_self ..)
    simp only [consecutiveRanges, List.mem_cons] at hp
    rcases hp with rfl | hp'
    · refine ⟨le_rfl, hab, ?_⟩
      cases rest with
      | nil =>
        have hbu : b = u := Option.some.inj hlast
        exact hbu.le
      | cons c rest' =>
        have hu_mem : u ∈ c :: rest' := by
          have : (c :: rest').getLast? = some u := by simpa using hlast
          exact List.mem_of_getLast? this
        exact (List.pairwise_cons.mp h.2).1 u hu_mem
    · have hlast' : (b :: rest).getLast? = some u := by simpa using hlast
      have ih := bounds_of_mem_consecutiveRanges h.2 rfl hlast' hp'
      exact ⟨hab.trans ih.1, ih.2.1, ih.2.2⟩

/-- Consecutive ranges of a nondecreasing cut list are ordered pairwise disjointly
(`p.2 ≤ q.1` for earlier `p` and later `q`). -/
theorem pairwise_consecutiveRanges {cs : List (Bound α)} (h : cs.Pairwise (· ≤ ·)) :
    (consecutiveRanges cs).Pairwise fun p q ↦ p.2 ≤ q.1 := by
  match cs with
  | [] => simp [consecutiveRanges]
  | [_] => simp [consecutiveRanges]
  | a :: b :: rest =>
    rw [List.pairwise_cons] at h
    simp only [consecutiveRanges, List.pairwise_cons]
    refine ⟨fun q hq ↦ ?_, pairwise_consecutiveRanges h.2⟩
    have hlast : ∃ u, (b :: rest).getLast? = some u :=
      Option.ne_none_iff_exists'.mp (mt List.getLast?_eq_none_iff.mp (List.cons_ne_nil _ _))
    obtain ⟨u, hu⟩ := hlast
    exact (bounds_of_mem_consecutiveRanges h.2 rfl hu hq).1

/-- The union of `rangeSlice Z c₁ c₂` over consecutive ranges of a nondecreasing cut list
from `l` to `u` equals `rangeSlice Z l u`. -/
theorem foldr_union_rangeSlice_consecutiveRanges (Z : Finset α) {cs : List (Bound α)}
    {l u : Bound α} (h : cs.Pairwise (· ≤ ·))
    (hhead : cs.head? = some l) (hlast : cs.getLast? = some u) (hlen : 2 ≤ cs.length) :
    (consecutiveRanges cs).foldr (fun r acc ↦ rangeSlice Z r.1 r.2 ∪ acc) ∅ =
      rangeSlice Z l u := by
  match cs with
  | [] => simp at hlen
  | [_] => simp at hlen
  | [a, b] =>
    have ha : a = l := Option.some.inj hhead
    have hb : b = u := Option.some.inj hlast
    subst ha; subst hb
    simp [consecutiveRanges]
  | a :: b :: c :: rest =>
    have ha : a = l := Option.some.inj hhead
    subst ha
    rw [List.pairwise_cons] at h
    have hab : a ≤ b := h.1 b (List.mem_cons_self ..)
    have hlast' : (b :: c :: rest).getLast? = some u := by simpa using hlast
    have hbu : b ≤ u := by
      have hu_mem : u ∈ c :: rest := by
        have : (c :: rest).getLast? = some u := by simpa using hlast'
        exact List.mem_of_getLast? this
      exact (List.pairwise_cons.mp h.2).1 u hu_mem
    have ih := foldr_union_rangeSlice_consecutiveRanges Z h.2 rfl hlast' (by simp)
    change rangeSlice Z a b ∪
      (consecutiveRanges (b :: c :: rest)).foldr (fun r acc ↦ rangeSlice Z r.1 r.2 ∪ acc) ∅ =
      rangeSlice Z a u
    rw [ih]
    exact rangeSlice_union_split Z hab hbu

/-- The union of `localSymmDiff X Y c₁ c₂` over consecutive ranges of a nondecreasing cut list
from `l` to `u` equals `localSymmDiff X Y l u`. -/
theorem foldr_union_localSymmDiff_consecutiveRanges (X Y : Finset α) {cs : List (Bound α)}
    {l u : Bound α} (h : cs.Pairwise (· ≤ ·))
    (hhead : cs.head? = some l) (hlast : cs.getLast? = some u) (hlen : 2 ≤ cs.length) :
    (consecutiveRanges cs).foldr (fun r acc ↦ localSymmDiff X Y r.1 r.2 ∪ acc) ∅ =
      localSymmDiff X Y l u := by
  simp only [localSymmDiff_eq_rangeSlice_symmDiff]
  exact foldr_union_rangeSlice_consecutiveRanges (symmDiff X Y) h hhead hlast hlen

end OrderCuts

end Cuts

/-! ### Algorithms 1 and 2: `SplitByRank` and `Respond` -/

section Algorithms

variable {α : Type u} {M : Type v} {F : Type w} [LinearOrder α] [AddMonoid M] {φ : α → M}

/-- Helper selecting interior quantile cut points `O.Select(r₀ + ⌊j m / b⌋)` for each `j` in `js`
(loop lines 8–10 of Algorithm 2, `alg:split-by-rank`). -/
@[expose] def selectInteriorCutsM (O : TimedRSOS α M φ) (s : O.State)
    (r₀ m b : ℕ) (u : Bound α) : List ℕ → TimeM ℕ (List (Bound α))
  | [] => pure []
  | j :: js =>
    tickAdd 1 <| Bind.bind (O.selectM s (r₀ + j * m / b)) fun opt ↦
      let cut := match opt with | some x => Bound.ofKey x | none => u
      Bind.bind (selectInteriorCutsM O s r₀ m b u js) fun rest ↦
        pure (cut :: rest)

/-- Pure version of `selectInteriorCutsM`. -/
@[expose] def selectInteriorCuts (O : RSOS α M φ) (s : O.State)
    (r₀ m b : ℕ) (u : Bound α) : List ℕ → List (Bound α)
  | [] => []
  | j :: js =>
    let cut := match O.select s (r₀ + j * m / b) with | some x => Bound.ofKey x | none => u
    cut :: selectInteriorCuts O s r₀ m b u js

/-- `selectInteriorCutsM` returns `selectInteriorCuts`. -/
@[simp] theorem ret_selectInteriorCutsM (O : TimedRSOS α M φ) (s : O.State)
    (r₀ m b : ℕ) (u : Bound α) (js : List ℕ) :
    (selectInteriorCutsM O s r₀ m b u js).ret =
      selectInteriorCuts O.toRSOS s r₀ m b u js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp [selectInteriorCutsM, selectInteriorCuts, ih]

/-- Time bound for `selectInteriorCutsM` when each `selectM` takes at most `T_sel`. -/
theorem time_selectInteriorCutsM_le (O : TimedRSOS α M φ) (s : O.State)
    (r₀ m b T_sel : ℕ) (u : Bound α) (js : List ℕ)
    (hsel : ∀ r, (O.selectM s r).time ≤ T_sel) :
    (selectInteriorCutsM O s r₀ m b u js).time ≤ js.length * (T_sel + 1) := by
  induction js with
  | nil => simp [selectInteriorCutsM]
  | cons j js ih =>
    have h1 := hsel (r₀ + j * m / b)
    simp only [selectInteriorCutsM, time_tickAdd, TimeM.time_bind, TimeM.time_pure, add_zero,
      List.length_cons, Nat.succ_mul]
    omega

/-- Universe-polymorphic sequential composition for `TimeM ℕ` computations across distinct value
universes. -/
@[expose] def bindM {α : Type u} {β : Type v} (m : TimeM ℕ α) (f : α → TimeM ℕ β) : TimeM ℕ β :=
  ⟨(f m.ret).ret, m.time + (f m.ret).time⟩

/-- Return value of `bindM`. -/
@[simp] theorem ret_bindM {α : Type u} {β : Type v} (m : TimeM ℕ α) (f : α → TimeM ℕ β) :
    (bindM m f).ret = (f m.ret).ret := rfl

/-- Time cost of `bindM`. -/
@[simp] theorem time_bindM {α : Type u} {β : Type v} (m : TimeM ℕ α) (f : α → TimeM ℕ β) :
    (bindM m f).time = m.time + (f m.ret).time := rfl

/-- Cost-tracked `SplitByRank(O, l, u, b)` (Algorithm 2, `alg:split-by-rank`). -/
def splitByRankM (O : TimedRSOS α M φ) (s : O.State) (l u : Bound α) (b : ℕ) :
    TimeM ℕ (List (Bound α)) :=
  bindM (O.aggregateM s l u) fun a ↦
    let m := a.count
    if m = 0 then
      tickAdd 1 (pure [l, u])
    else
      bindM (O.rankM s l) fun r₀ ↦
        bindM (selectInteriorCutsM O s r₀ m b u (List.range' 1 (b - 1))) fun interior ↦
          tickAdd 1 (normalizeCutsM (l :: interior ++ [u]))

/-- Pure `SplitByRank(O, l, u, b)` (Algorithm 2, `alg:split-by-rank`). -/
def splitByRank (O : RSOS α M φ) (s : O.State) (l u : Bound α) (b : ℕ) : List (Bound α) :=
  let m := (O.aggregate s l u).count
  if m = 0 then
    [l, u]
  else
    let r₀ := O.rank s l
    let interior := selectInteriorCuts O s r₀ m b u (List.range' 1 (b - 1))
    normalizeCuts (l :: interior ++ [u])

/-- `splitByRankM` returns `splitByRank`. -/
@[simp] theorem ret_splitByRankM (O : TimedRSOS α M φ) (s : O.State)
    (l u : Bound α) (b : ℕ) :
    (splitByRankM O s l u b).ret = splitByRank O.toRSOS s l u b := by
  unfold splitByRankM splitByRank
  by_cases hm : (O.aggregateM s l u).ret.count = 0 <;>
    simp [hm]

/-- Length of `selectInteriorCuts` equals `js.length`. -/
@[simp] theorem length_selectInteriorCuts (O : RSOS α M φ) (s : O.State)
    (r₀ m b : ℕ) (u : Bound α) (js : List ℕ) :
    (selectInteriorCuts O s r₀ m b u js).length = js.length := by
  induction js with
  | nil => simp [selectInteriorCuts]
  | cons _ _ ih => simp [selectInteriorCuts, ih]

/-- Time bound for `splitByRankM` in terms of per-operation oracle time bounds. -/
theorem time_splitByRankM_le (O : TimedRSOS α M φ) (s : O.State)
    (l u : Bound α) {b T_agg T_rank T_sel : ℕ}
    (hagg : (O.aggregateM s l u).time ≤ T_agg)
    (hrank : (O.rankM s l).time ≤ T_rank)
    (hsel : ∀ r, (O.selectM s r).time ≤ T_sel) :
    (splitByRankM O s l u b).time ≤
      T_agg + T_rank + (b - 1) * T_sel + 2 * b + 4 := by
  unfold splitByRankM
  by_cases hm : (O.aggregateM s l u).ret.count = 0
  · simp only [time_bindM, hm, ↓reduceIte, time_tickAdd, TimeM.time_pure, add_zero]
    omega
  · simp only [time_bindM, hm, ↓reduceIte, time_tickAdd]
    have h1 := time_selectInteriorCutsM_le O s (O.rankM s l).ret (O.aggregateM s l u).ret.count b
      T_sel u (List.range' 1 (b - 1)) hsel
    have h2 := time_normalizeCutsM_le
      (l :: (selectInteriorCutsM O s (O.rankM s l).ret (O.aggregateM s l u).ret.count b u
        (List.range' 1 (b - 1))).ret ++ [u])
    have hlen :
        ((selectInteriorCutsM O s (O.rankM s l).ret (O.aggregateM s l u).ret.count b u
          (List.range' 1 (b - 1))).ret).length = b - 1 := by
      rw [ret_selectInteriorCutsM]
      exact (length_selectInteriorCuts O.toRSOS s (O.rankM s l).ret
        (O.aggregateM s l u).ret.count b u (List.range' 1 (b - 1))).trans (List.length_range')
    rw [List.length_append, List.length_cons, hlen, List.length_singleton] at h2
    rw [List.length_range'] at h1
    have hmul : (b - 1) * (T_sel + 1) = (b - 1) * T_sel + (b - 1) := by
      rw [Nat.mul_add, Nat.mul_one]
    omega

/-- Raw (pre-normalization) cuts of `splitByRank` agree element-for-element with
`canonicalBalancedPartition`. -/
theorem rawCuts_eq_ofFn_canonicalBalancedPartition (O : RSOS α M φ) {s : O.State} (hs : O.Inv s)
    {l u : Bound α} (hlu : l ≤ u) {b : ℕ} (hb : 1 ≤ b)
    (hm : (rangeSlice (O.toFinset s) l u).card ≠ 0) :
    let m := (O.aggregate s l u).count
    let r₀ := O.rank s l
    l :: selectInteriorCuts O s r₀ m b u (List.range' 1 (b - 1)) ++ [u] =
      List.ofFn (canonicalBalancedPartition (O.toFinset s) hlu hb).cut := by
  intro m r₀
  have hm_eq : m = (rangeSlice (O.toFinset s) l u).card := by
    simp [m, O.aggregate_spec s hs l u]
  have hr₀_eq : r₀ = setRank (O.toFinset s) l := O.rank_spec s hs l
  apply List.ext_getElem
  · simp [List.length_range']; omega
  · intro i hi1 hi2
    have hlen : i < b + 1 := by simpa using hi2
    rw [List.getElem_ofFn]
    set P := canonicalBalancedPartition (O.toFinset s) hlu hb
    by_cases hi0 : i = 0
    · subst hi0
      simpa using P.cut_zero.symm
    · by_cases hib : i = b
      · have hlast : P.cut ⟨i, hlen⟩ = u := by
          have hfin : (⟨i, hlen⟩ : Fin (b + 1)) = Fin.last b := Fin.ext hib
          rw [hfin]
          exact P.cut_last
        have hlen_int : (selectInteriorCuts O s r₀ m b u (List.range' 1 (b - 1))).length = b - 1 :=
          by simp
        have hidx : (l :: selectInteriorCuts O s r₀ m b u (List.range' 1 (b - 1))).length = b := by
          simp [hlen_int]; omega
        rw [List.getElem_append_right (by omega)]
        simp only [List.getElem_singleton]
        exact hlast.symm
      · have hlen_int : (selectInteriorCuts O s r₀ m b u (List.range' 1 (b - 1))).length = b - 1 :=
          by simp
        rw [List.getElem_append_left (by simp [hlen_int]; omega)]
        obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi0
        rw [List.getElem_cons_succ]
        have hjs_get :
            ∀ (js : List ℕ) (k : ℕ) (hk : k < js.length),
              (selectInteriorCuts O s r₀ m b u js)[k]'(by simp [hk]) =
                match O.select s (r₀ + js[k] * m / b) with
                | some x => Bound.ofKey x
                | none => u := by
          intro js
          induction js with
          | nil => intro k hk; cases hk
          | cons a js' ih =>
            intro k hk
            cases k with
            | zero => simp [selectInteriorCuts]
            | succ k' => exact ih k' (Nat.lt_of_succ_lt_succ hk)
        rw [hjs_get (List.range' 1 (b - 1)) k (by simp; omega)]
        have hrange_k : (List.range' 1 (b - 1))[k]'(by simp; omega) = k + 1 := by
          simp [Nat.add_comm]
        rw [hrange_k, O.select_spec s hs, hm_eq, hr₀_eq]
        have hq : (k + 1) * (rangeSlice (O.toFinset s) l u).card / b <
            (rangeSlice (O.toFinset s) l u).card :=
          quantile_lt_card hb (by omega) hm
        have hsel := setSelect_add_setRank_mem_rangeSlice hlu hq
        rw [setSelect?_eq_some hsel.1]
        have hk0 : (⟨k + 1, hlen⟩ : Fin (b + 1)).val ≠ 0 := by simp
        have hkb : (⟨k + 1, hlen⟩ : Fin (b + 1)).val ≠ b := by simp; omega
        exact (canonicalBalancedPartition_cut_interior (O.toFinset s) hlu hb hm hk0 hkb).symm

/-- When `m = |X ∩ [l, u)| > 0`, `l < u`. -/
theorem lt_of_card_rangeSlice_pos {X : Finset α} {l u : Bound α}
    (hm : 0 < (rangeSlice X l u).card) : l < u := by
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hm
  rw [mem_rangeSlice] at hx
  exact lt_of_le_of_lt hx.2.1 hx.2.2

/-- `splitByRank` returns `normalizeCuts` of `canonicalBalancedPartition` whenever `m ≠ 0`. -/
theorem splitByRank_eq_normalizeCuts (O : RSOS α M φ) {s : O.State} (hs : O.Inv s)
    {l u : Bound α} (hlu : l ≤ u) {b : ℕ} (hb : 1 ≤ b)
    (hm : (rangeSlice (O.toFinset s) l u).card ≠ 0) :
    splitByRank O s l u b =
      normalizeCuts (List.ofFn (canonicalBalancedPartition (O.toFinset s) hlu hb).cut) := by
  have hm_agg : (O.aggregate s l u).count ≠ 0 := by
    simpa [O.aggregate_spec s hs l u] using hm
  simp only [splitByRank, hm_agg, ↓reduceIte]
  exact congrArg normalizeCuts (rawCuts_eq_ofFn_canonicalBalancedPartition O hs hlu hb hm)

/-- Properties of the cut list returned by `splitByRank` when `m > 0` and `b ≥ 1`:
strictly increasing, starting at `l`, ending at `u`, length between `2` and `b + 1`. -/
theorem splitByRank_spec (O : RSOS α M φ) {s : O.State} (hs : O.Inv s)
    {l u : Bound α} (hlu : l ≤ u) {b : ℕ} (hb : 1 ≤ b)
    (hm : (rangeSlice (O.toFinset s) l u).card ≠ 0) :
    let cuts := splitByRank O s l u b
    cuts.Pairwise (· < ·) ∧
      cuts.head? = some l ∧
      cuts.getLast? = some u ∧
      2 ≤ cuts.length ∧
      cuts.length ≤ b + 1 := by
  have hm_agg : (O.aggregate s l u).count ≠ 0 := by
    simpa [O.aggregate_spec s hs l u] using hm
  have hraw := rawCuts_eq_ofFn_canonicalBalancedPartition O hs hlu hb hm
  set P := canonicalBalancedPartition (O.toFinset s) hlu hb
  have hcuts_eq : splitByRank O s l u b = normalizeCuts (List.ofFn P.cut) := by
    simp only [splitByRank, hm_agg, ↓reduceIte]
    exact congrArg normalizeCuts hraw
  have hpair_le : (List.ofFn P.cut).Pairwise (· ≤ ·) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact P.mono (Fin.mk_le_mk.mpr hij.le)
  have hhead_raw : (List.ofFn P.cut).head? = some l := by
    rw [List.head?_eq_getElem?, List.getElem?_ofFn]
    simp [P.cut_zero]
  have hlast_raw : (List.ofFn P.cut).getLast? = some u := by
    rw [List.getLast?_eq_getElem?, List.length_ofFn, Nat.add_sub_cancel, List.getElem?_ofFn]
    simp only [Nat.lt_succ_self, ↓reduceDIte]
    exact congrArg some P.cut_last
  have hlt : l < u := lt_of_card_rangeSlice_pos (Nat.pos_of_ne_zero hm)
  rw [hcuts_eq]
  set norm := normalizeCuts (List.ofFn P.cut) with hnorm_def
  have hpw : norm.Pairwise (· < ·) := pairwise_lt_normalizeCuts hpair_le
  have hhd : norm.head? = some l := (head?_normalizeCuts _).trans hhead_raw
  have hlt_last : norm.getLast? = some u := (getLast?_normalizeCuts _).trans hlast_raw
  have hlen_le : norm.length ≤ b + 1 :=
    (length_normalizeCuts_le _).trans (by simp)
  have hlen_ge : 2 ≤ norm.length := by
    cases hc : norm with
    | nil => rw [hc] at hhd; simp at hhd
    | cons a tail =>
      cases tail with
      | nil =>
        rw [hc] at hhd hlt_last
        have hal : a = l := Option.some.inj hhd
        have hau : a = u := Option.some.inj hlt_last
        exact absurd (hal.symm.trans hau) hlt.ne
      | cons _ _ => simp
  exact ⟨hpw, hhd, hlt_last, hlen_ge, hlen_le⟩

omit [LinearOrder α] in
/-- Every entry of `consecutiveRanges cs` is `(cs[k], cs[k+1])` for some `k + 1 < cs.length`. -/
private theorem mem_consecutiveRanges_iff_exists_getElem (cs : List (Bound α))
    {q : Bound α × Bound α} :
    q ∈ consecutiveRanges cs ↔
      ∃ (k : ℕ) (hk : k + 1 < cs.length), q = (cs[k]'(by omega), cs[k + 1]'hk) := by
  match cs with
  | [] => simp [consecutiveRanges]
  | [_] => simp [consecutiveRanges]
  | a :: b :: rest =>
    simp only [consecutiveRanges, List.mem_cons,
      mem_consecutiveRanges_iff_exists_getElem (b :: rest)]
    constructor
    · rintro (rfl | ⟨k, hk, rfl⟩)
      · exact ⟨0, by simp, rfl⟩
      · exact ⟨k + 1, by simpa using Nat.succ_lt_succ hk, rfl⟩
    · rintro ⟨k, hk, rfl⟩
      cases k with
      | zero => exact Or.inl rfl
      | succ k' => exact Or.inr ⟨k', by simpa using Nat.lt_of_succ_lt_succ hk, rfl⟩

/-- Every child range returned by `splitByRank` has cardinality either `⌊m/b⌋` or `⌈m/b⌉`. -/
theorem splitByRank_child_balanced (O : RSOS α M φ) {s : O.State} (hs : O.Inv s)
    {l u : Bound α} (hlu : l ≤ u) {b : ℕ} (hb : 1 ≤ b)
    (hm : (rangeSlice (O.toFinset s) l u).card ≠ 0)
    {p : Bound α × Bound α} (hp : p ∈ consecutiveRanges (splitByRank O s l u b)) :
    let m := (rangeSlice (O.toFinset s) l u).card
    let k := (rangeSlice (O.toFinset s) p.1 p.2).card
    k = m / b ∨ k = (m + b - 1) / b := by
  have hm_agg : (O.aggregate s l u).count ≠ 0 := by
    simpa [O.aggregate_spec s hs l u] using hm
  have hraw := rawCuts_eq_ofFn_canonicalBalancedPartition O hs hlu hb hm
  set P := canonicalBalancedPartition (O.toFinset s) hlu hb
  have hcuts_eq : splitByRank O s l u b = normalizeCuts (List.ofFn P.cut) := by
    simp only [splitByRank, hm_agg, ↓reduceIte]
    exact congrArg normalizeCuts hraw
  rw [hcuts_eq] at hp
  have hp_raw : p ∈ consecutiveRanges (List.ofFn P.cut) :=
    mem_consecutiveRanges_of_normalizeCuts hp
  obtain ⟨k, hk, rfl⟩ := (mem_consecutiveRanges_iff_exists_getElem (List.ofFn P.cut)).mp hp_raw
  have hk_lt : k < b := by simp at hk; omega
  rw [List.getElem_ofFn, List.getElem_ofFn]
  exact P.balanced ⟨k, hk_lt⟩

/-- When `b ≥ 2` and `m ≥ 2`, every child range produced by `splitByRank` contains strictly fewer
elements of the responder's set than the parent range `[l, u)`. -/
theorem splitByRank_child_card_lt (O : RSOS α M φ) {s : O.State} (hs : O.Inv s)
    {l u : Bound α} (hlu : l ≤ u) {b : ℕ} (hb : 2 ≤ b)
    (hm : 2 ≤ (rangeSlice (O.toFinset s) l u).card)
    {p : Bound α × Bound α} (hp : p ∈ consecutiveRanges (splitByRank O s l u b)) :
    (rangeSlice (O.toFinset s) p.1 p.2).card < (rangeSlice (O.toFinset s) l u).card := by
  have hm0 : (rangeSlice (O.toFinset s) l u).card ≠ 0 := by omega
  have hbal := splitByRank_child_balanced O hs hlu (by omega) hm0 hp
  set m := (rangeSlice (O.toFinset s) l u).card
  have hfloor : m / b < m := Nat.div_lt_self (by omega) hb
  have hceil : (m + b - 1) / b < m := by
    rw [Nat.div_lt_iff_lt_mul (by omega)]
    have hmul : 2 * m ≤ m * b := by
      calc 2 * m = m * 2 := Nat.mul_comm 2 m
        _ ≤ m * b := Nat.mul_le_mul_left m hb
    have hmul2 : 2 * b ≤ m * b := Nat.mul_le_mul_right b hm
    omega
  rcases hbal with h1 | h2 <;> omega

/-- Response returned by one call to `Respond` (Algorithm 1, `alg:rbsr-step`). -/
inductive Response (α : Type u) (F : Type w) : Type (max u w) where
  /-- Comparison values matched; resolve the range immediately. -/
  | skip (l u : Bound α) : Response α F
  /-- Comparison values differed and local cardinality is `≤ t`; send explicit ordered items. -/
  | idList (l u : Bound α) (items : List α) : Response α F
  /-- Comparison values differed and local cardinality exceeds `t`; return child summaries. -/
  | split (children : List (Bound α × Bound α × F)) : Response α F
  deriving DecidableEq, Repr

/-- Helper computing comparison values for each child range in Algorithm 1 line 11. -/
@[expose] def summarizeRangesM (O : TimedRSOS α M φ) (s : O.State)
    (fp : RangeAggregate M → F) : List (Bound α × Bound α) → TimeM ℕ (List (Bound α × Bound α × F))
  | [] => pure []
  | (c₁, c₂) :: rs =>
    bindM (O.aggregateM s c₁ c₂) fun a ↦
      tickAdd 1 <| bindM (summarizeRangesM O s fp rs) fun tail ↦
        pure ((c₁, c₂, fp a) :: tail)

/-- Pure version of `summarizeRangesM`. -/
@[expose] def summarizeRanges (O : RSOS α M φ) (s : O.State)
    (fp : RangeAggregate M → F) : List (Bound α × Bound α) → List (Bound α × Bound α × F)
  | [] => []
  | (c₁, c₂) :: rs => (c₁, c₂, fp (O.aggregate s c₁ c₂)) :: summarizeRanges O s fp rs

/-- `summarizeRanges` on the empty list. -/
theorem summarizeRanges_nil (O : RSOS α M φ) (s : O.State)
    (fp : RangeAggregate M → F) :
    summarizeRanges O s fp [] = [] := rfl

/-- `summarizeRanges` on a nonempty range list. -/
theorem summarizeRanges_cons (O : RSOS α M φ) (s : O.State)
    (fp : RangeAggregate M → F) (c₁ c₂ : Bound α) (rs : List (Bound α × Bound α)) :
    summarizeRanges O s fp ((c₁, c₂) :: rs) =
      (c₁, c₂, fp (O.aggregate s c₁ c₂)) :: summarizeRanges O s fp rs := rfl

/-- `summarizeRangesM` returns `summarizeRanges`. -/
@[simp] theorem ret_summarizeRangesM (O : TimedRSOS α M φ) (s : O.State)
    (fp : RangeAggregate M → F) (rs : List (Bound α × Bound α)) :
    (summarizeRangesM O s fp rs).ret = summarizeRanges O.toRSOS s fp rs := by
  induction rs with
  | nil => rfl
  | cons p rs ih =>
    rcases p with ⟨c₁, c₂⟩
    simp [summarizeRangesM, summarizeRanges, ih]

/-- Time bound for `summarizeRangesM` when each `aggregateM` takes at most `T_agg`. -/
theorem time_summarizeRangesM_le (O : TimedRSOS α M φ) (s : O.State)
    (fp : RangeAggregate M → F) (T_agg : ℕ) (rs : List (Bound α × Bound α))
    (hagg : ∀ c₁ c₂, (O.aggregateM s c₁ c₂).time ≤ T_agg) :
    (summarizeRangesM O s fp rs).time ≤ rs.length * (T_agg + 1) := by
  induction rs with
  | nil => simp [summarizeRangesM]
  | cons p rs ih =>
    rcases p with ⟨c₁, c₂⟩
    have h1 := hagg c₁ c₂
    simp only [summarizeRangesM, time_tickAdd, time_bindM, TimeM.time_pure, add_zero,
      List.length_cons, Nat.succ_mul]
    omega

/-- Cost-tracked responder step `Respond(O_X, l, u, f_Y, b, t)` (Algorithm 1, `alg:rbsr-step`). -/
def respondM [DecidableEq F] (O : TimedRSOS α M φ) (s : O.State)
    (fp : RangeAggregate M → F) (l u : Bound α) (fY : F) (b t : ℕ) :
    TimeM ℕ (Response α F) :=
  bindM (O.aggregateM s l u) fun aX ↦
    tickAdd 1 <|
      if fp aX = fY then
        pure (Response.skip l u)
      else if aX.count ≤ t then
        bindM (O.enumerateM s l u) fun items ↦
          pure (Response.idList l u items)
      else
        bindM (splitByRankM O s l u b) fun cuts ↦
          bindM (summarizeRangesM O s fp (consecutiveRanges cuts)) fun children ↦
            pure (Response.split children)

/-- Pure responder step `Respond(O_X, l, u, f_Y, b, t)` (Algorithm 1, `alg:rbsr-step`). -/
def respond [DecidableEq F] (O : RSOS α M φ) (s : O.State)
    (fp : RangeAggregate M → F) (l u : Bound α) (fY : F) (b t : ℕ) :
    Response α F :=
  let aX := O.aggregate s l u
  let fX := fp aX
  if fX = fY then
    Response.skip l u
  else if aX.count ≤ t then
    Response.idList l u (O.enumerate s l u)
  else
    let cuts := splitByRank O s l u b
    Response.split (summarizeRanges O s fp (consecutiveRanges cuts))

/-- `respondM` returns `respond`. -/
@[simp] theorem ret_respondM [DecidableEq F] (O : TimedRSOS α M φ) (s : O.State)
    (fp : RangeAggregate M → F) (l u : Bound α) (fY : F) (b t : ℕ) :
    (respondM O s fp l u fY b t).ret = respond O.toRSOS s fp l u fY b t := by
  unfold respondM respond
  by_cases h1 : fp (O.aggregateM s l u).ret = fY
  · simp [h1]
  · by_cases h2 : (O.aggregateM s l u).ret.count ≤ t <;>
      simp [h1, h2]

/-- Extracting the range pairs from `summarizeRanges` recovers the original range list. -/
theorem map_ranges_summarizeRanges (O : RSOS α M φ) (s : O.State)
    (fp : RangeAggregate M → F) (rs : List (Bound α × Bound α)) :
    (summarizeRanges O s fp rs).map (fun r ↦ (r.1, r.2.1)) = rs := by
  induction rs with
  | nil => simp [summarizeRanges]
  | cons p rs ih =>
    rcases p with ⟨c₁, c₂⟩
    simp [summarizeRanges, ih]

/-- Length of `summarizeRanges` equals the length of the input range list. -/
@[simp] theorem length_summarizeRanges (O : RSOS α M φ) (s : O.State)
    (fp : RangeAggregate M → F) (rs : List (Bound α × Bound α)) :
    (summarizeRanges O s fp rs).length = rs.length := by
  have h := congrArg List.length (map_ranges_summarizeRanges O s fp rs)
  simpa using h

/-- A `Skip` response from `respond` carries the exact queried bounds `(l, u)`. -/
theorem respond_skip_bounds [DecidableEq F] (O : RSOS α M φ) (s : O.State)
    (fp : RangeAggregate M → F) (l u l' u' : Bound α) (fY : F) (b t : ℕ)
    (h : respond O s fp l u fY b t = Response.skip l' u') :
    respond O s fp l u fY b t = Response.skip l u := by
  unfold respond at h ⊢
  by_cases h1 : fp (O.aggregate s l u) = fY
  · simp [h1]
  · by_cases h2 : (O.aggregate s l u).count ≤ t <;> simp [h1, h2] at h

/-- An `IdList` response from `respond` carries the exact queried bounds `(l, u)`. -/
theorem respond_idList_bounds [DecidableEq F] (O : RSOS α M φ) (s : O.State)
    (fp : RangeAggregate M → F) (l u l' u' : Bound α) (fY : F) (b t : ℕ) (items : List α)
    (h : respond O s fp l u fY b t = Response.idList l' u' items) :
    respond O s fp l u fY b t = Response.idList l u items := by
  unfold respond at h ⊢
  by_cases h1 : fp (O.aggregate s l u) = fY
  · simp [h1] at h
  · by_cases h2 : (O.aggregate s l u).count ≤ t
    · simp only [h1, h2, ↓reduceIte, Response.idList.injEq] at h ⊢
      exact ⟨trivial, trivial, h.2.2⟩
    · simp [h1, h2] at h

/-- `respond` returns `Response.skip l u` whenever the comparison values agree. -/
theorem respond_eq_skip_of_fp_eq [DecidableEq F] (O : RSOS α M φ) (s : O.State)
    (fp : RangeAggregate M → F) (l u : Bound α) (fY : F) (b t : ℕ)
    (h : fp (O.aggregate s l u) = fY) :
    respond O s fp l u fY b t = Response.skip l u := by
  simp [respond, h]

/-- `respond` returns `Response.split` when the comparison values differ and cardinality exceeds
the threshold `t`. -/
theorem respond_eq_split_of_gt [DecidableEq F] (O : RSOS α M φ) (s : O.State)
    (fp : RangeAggregate M → F) (l u : Bound α) (fY : F) (b t : ℕ)
    (hne : fp (O.aggregate s l u) ≠ fY) (hgt : t < (O.aggregate s l u).count) :
    respond O s fp l u fY b t =
      Response.split (summarizeRanges O s fp (consecutiveRanges (splitByRank O s l u b))) := by
  have hle : ¬ (O.aggregate s l u).count ≤ t := by omega
  simp [respond, hne, hle]

/-- Extracting comparison equality from a `Skip` response of `respond`. -/
theorem respond_eq_skip_spec [DecidableEq F] (O : RSOS α M φ) (s : O.State)
    (fp : RangeAggregate M → F) (l u : Bound α) (fY : F) (b t : ℕ)
    (h : respond O s fp l u fY b t = Response.skip l u) :
    fp (O.aggregate s l u) = fY := by
  unfold respond at h
  by_cases h1 : fp (O.aggregate s l u) = fY
  · exact h1
  · by_cases h2 : (O.aggregate s l u).count ≤ t <;> simp [h1, h2] at h

/-- Extracting `items` from an `IdList` response of `respond`. -/
theorem respond_eq_idList_spec [DecidableEq F] (O : RSOS α M φ) {s : O.State} (hs : O.Inv s)
    (fp : RangeAggregate M → F) (l u : Bound α) (fY : F) (b t : ℕ) {items : List α}
    (h : respond O s fp l u fY b t = Response.idList l u items) :
    items = (rangeSlice (O.toFinset s) l u).sort (· ≤ ·) ∧
      (rangeSlice (O.toFinset s) l u).card ≤ t := by
  unfold respond at h
  by_cases h1 : fp (O.aggregate s l u) = fY
  · simp [h1] at h
  · by_cases h2 : (O.aggregate s l u).count ≤ t
    · simp only [h1, h2, ↓reduceIte, Response.idList.injEq] at h
      have hcnt : (O.aggregate s l u).count = (rangeSlice (O.toFinset s) l u).card := by
        simp [O.aggregate_spec s hs l u]
      refine ⟨?_, by omega⟩
      rw [← h.2.2, O.enumerate_spec s hs l u]
    · simp [h1, h2] at h

/-- Extracting the child summaries from a `Split` response of `respond`. -/
theorem respond_eq_split_spec [DecidableEq F] (O : RSOS α M φ) {s : O.State} (hs : O.Inv s)
    (fp : RangeAggregate M → F) (l u : Bound α) (fY : F) (b t : ℕ)
    {childSummaries : List (Bound α × Bound α × F)}
    (h : respond O s fp l u fY b t = Response.split childSummaries) :
    childSummaries = summarizeRanges O s fp (consecutiveRanges (splitByRank O s l u b)) ∧
      t < (rangeSlice (O.toFinset s) l u).card := by
  unfold respond at h
  by_cases h1 : fp (O.aggregate s l u) = fY
  · simp [h1] at h
  · by_cases h2 : (O.aggregate s l u).count ≤ t
    · simp [h1, h2] at h
    · simp only [h1, h2, ↓reduceIte, Response.split.injEq] at h
      have hcnt : (O.aggregate s l u).count = (rangeSlice (O.toFinset s) l u).card := by
        simp [O.aggregate_spec s hs l u]
      exact ⟨h.symm, by omega⟩

/-- Generic single-step cost bound for `respondM` in the `Skip` case. -/
theorem time_respondM_le_skip [DecidableEq F] (O : TimedRSOS α M φ) (s : O.State)
    (fp : RangeAggregate M → F) (l u : Bound α) (fY : F) (b t T_agg : ℕ)
    (hskip : (respondM O s fp l u fY b t).ret = Response.skip l u)
    (hagg : (O.aggregateM s l u).time ≤ T_agg) :
    (respondM O s fp l u fY b t).time ≤ T_agg + 1 := by
  unfold respondM at hskip ⊢
  by_cases h1 : fp (O.aggregateM s l u).ret = fY
  · simp only [time_bindM, TimeM.time_pure, time_tickAdd, h1, ↓reduceIte, add_zero]
    omega
  · by_cases h2 : (O.aggregateM s l u).ret.count ≤ t <;>
      simp [h1, h2] at hskip

/-- Generic single-step cost bound for `respondM` in the `IdList` case. -/
theorem time_respondM_le_idList [DecidableEq F] (O : TimedRSOS α M φ) (s : O.State)
    (fp : RangeAggregate M → F) (l u : Bound α) (fY : F) (b t T_agg T_enum : ℕ)
    {items : List α}
    (hid : (respondM O s fp l u fY b t).ret = Response.idList l u items)
    (hagg : (O.aggregateM s l u).time ≤ T_agg)
    (henum : (O.enumerateM s l u).time ≤ T_enum) :
    (respondM O s fp l u fY b t).time ≤ T_agg + T_enum + 1 := by
  unfold respondM at hid ⊢
  by_cases h1 : fp (O.aggregateM s l u).ret = fY
  · simp [h1] at hid
  · by_cases h2 : (O.aggregateM s l u).ret.count ≤ t
    · simp only [time_bindM, TimeM.time_pure, time_tickAdd, h1, h2, ↓reduceIte, add_zero]
      omega
    · simp [h1, h2] at hid

/-- Generic single-step cost bound for `respondM` in the `Split` case. -/
theorem time_respondM_le_split [DecidableEq F] (O : TimedRSOS α M φ) {s : O.State} (hs : O.Inv s)
    (fp : RangeAggregate M → F) {l u : Bound α} (hlu : l ≤ u) (fY : F)
    {b t T_agg T_rank T_sel : ℕ} (hb : 1 ≤ b)
    {children : List (Bound α × Bound α × F)}
    (hsplit : (respondM O s fp l u fY b t).ret = Response.split children)
    (hagg : ∀ c₁ c₂, (O.aggregateM s c₁ c₂).time ≤ T_agg)
    (hrank : (O.rankM s l).time ≤ T_rank)
    (hsel : ∀ r, (O.selectM s r).time ≤ T_sel) :
    (respondM O s fp l u fY b t).time ≤
      (b + 2) * T_agg + T_rank + (b - 1) * T_sel + 3 * b + 5 := by
  unfold respondM at hsplit ⊢
  by_cases h1 : fp (O.aggregateM s l u).ret = fY
  · simp [h1] at hsplit
  · by_cases h2 : (O.aggregateM s l u).ret.count ≤ t
    · simp [h1, h2] at hsplit
    · have hm0 : (rangeSlice (O.toFinset s) l u).card ≠ 0 := by
        have hcnt : (O.aggregateM s l u).ret.count = (rangeSlice (O.toFinset s) l u).card := by
          simp [O.aggregate_spec s hs l u]
        omega
      have hspec := splitByRank_spec O.toRSOS hs hlu hb hm0
      have hcuts_len : (consecutiveRanges (splitByRankM O s l u b).ret).length ≤ b := by
        rw [ret_splitByRankM, length_consecutiveRanges]
        have := hspec.2.2.2.2
        omega
      have htsplit := time_splitByRankM_le O s l u (b := b) (hagg l u) hrank hsel
      have htsum := time_summarizeRangesM_le O s fp T_agg
        (consecutiveRanges (splitByRankM O s l u b).ret) hagg
      have hmul_le :
          (consecutiveRanges (splitByRankM O s l u b).ret).length * (T_agg + 1) ≤
            b * (T_agg + 1) := Nat.mul_le_mul_right _ hcuts_len
      have hagg0 := hagg l u
      simp only [time_bindM, TimeM.time_pure, time_tickAdd, h1, h2, ↓reduceIte, add_zero]
      have hring : (b + 2) * T_agg = T_agg + T_agg + b * T_agg := by ring
      have hring2 : b * (T_agg + 1) = b * T_agg + b := by ring
      omega

end Algorithms

end Papers.arxiv_2603_19820
