module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Bertschinger, Henry Förster, Fabian
   Klute, Irene Parada, Patrick Schnider, Birgit Vogtenhuber, "Bowties and Hourglasses:
   Intersections of Double-Wedges (or Stabbing and Avoiding Line Segments)", arXiv:2604.23330,
   https://arxiv.org/abs/2604.23330. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_23330.Defs
public import Papers.arxiv_2604_23330.GeomAlgoBase
public import Papers.arxiv_2604_23330.LowerEnv
public import Papers.arxiv_2604_23330.BowtieSlabs

import Mathlib.Data.List.Perm.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# `O(n log n)` Intersection Algorithm When Not All Slopes Are Covered (Theorem 4.1)

This module formalizes Section 4.1 (`sec:algoNoHourglass`, `main.tex:397-422`) of
`arXiv:2604.23330`:

* `findUncoveredSlopeM` and `coversAllSlopesM`: `O(n log n)` slope-sweep algorithm finding an
  uncovered slope `a ∈ ℝ ∪ {∞}` (or deciding that `𝒟` covers all slopes, `main.tex:410-421`).
* `shearPt`, `shearBowtieDataM`, `pullbackRegionM`: exact orientation-preserving linear shear
  `Φ_a(x, y) = (y - a * x, -x)` transforming any arrangement not covering slope `a` into a pure
  bowtie arrangement using only rational field operations.
* `lowerEnvLeftRaysM`: divide-and-conquer `O(m log m)` lower envelope of `m` left-infinite rays,
  with `≤ 2 * m + 1` output pieces via Davenport–Schinzel `ds2_length_le`.
* `bowtieSlabsM` and `bowtieIntersectionM`: `O(n log n)` exact intersection of `n` bowties via
  four half-ray envelopes (`U⁻, U⁺, L⁻, L⁺`) merged into `≤ 8 * n + 1` sorted vertical slabs.
* `thm_algoSpecialCase`: **Theorem 4.1** (`thm:algoSpecialCase`, `main.tex:404-407`).

## Main definitions

* `findUncoveredSlopeM`, `coversAllSlopesM`: slope-sweep decision and witness finder.
* `AffineData`, `BowtieSlab`, `bowtieSlabsM`, `bowtieIntersectionM`: exact `O(n log n)` bowtie
  intersection outputting sorted slabs and explicit half-plane regions.
* `algoSpecialCaseM`: full `O(n log n)` algorithm for double-wedges not covering all slopes.

## Main results

* `eval_findUncoveredSlopeM`, `countQueries_findUncoveredSlopeM_le`: exact slope-sweep
  correctness and `O(n log n)` bound (`main.tex:410-421`).
* `eval_bowtieSlabsM`, `countQueries_bowtieSlabsM_le`: exact bowtie slab decomposition in
  `O(n log n)`.
* `thm_algoSpecialCase`: Theorem 4.1 (`thm:algoSpecialCase`, `main.tex:404-407`).
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

/-! ### Part 1: `O(n log n)` slope sweep (`main.tex:410-421`) -/

/-- A slope-sweep event at slope `s` changing the active covering count by `delta ∈ {-1, +1}`. -/
structure SlopeEvent (R : Type) where
  /-- Event slope coordinate. -/
  s : R
  /-- Change (`+1` or `-1`) in the number of active covering wedges. -/
  delta : ℤ

private def countHourglassesM {R : Type} : List (DoubleWedgeData R) → GeomM R ℕ
  | [] => pure 0
  | d :: ds => do
    let _ ← gTick
    let rest ← countHourglassesM ds
    pure (if d.kind == .hourglass then rest + 1 else rest)

private theorem eval_countHourglassesM (D : List DoubleWedge) :
    (countHourglassesM (D.map DoubleWedge.toData)).eval realGeomOracle =
      (D.filter fun d ↦ d.kind == .hourglass).length := by
  induction D with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, countHourglassesM, eval_bind, eval_pure, ih,
      List.filter_cons, DoubleWedge.toData_kind]
    cases d.kind <;> simp

private theorem countQueries_countHourglassesM (D : List (DoubleWedgeData ℝ)) :
    (countHourglassesM D).countQueries realGeomOracle = D.length := by
  induction D with
  | nil => rfl
  | cons d ds ih => simp [countHourglassesM, ih]; omega

private def buildSlopeEventsM {R : Type} :
    List (DoubleWedgeData R) → GeomM R (List (SlopeEvent R))
  | [] => pure []
  | d :: ds => do
    let _ ← gTick
    let b ← gLt d.a₁ d.a₂
    let sLo := if b then d.a₁ else d.a₂
    let sHi := if b then d.a₂ else d.a₁
    let rest ← buildSlopeEventsM ds
    match d.kind with
    | .bowtie => pure (⟨sLo, 1⟩ :: ⟨sHi, -1⟩ :: rest)
    | .hourglass => pure (⟨sLo, -1⟩ :: ⟨sHi, 1⟩ :: rest)

private def dwSlopeEvents (d : DoubleWedge) : List (SlopeEvent ℝ) :=
  let sLo := min d.line₁.slope d.line₂.slope
  let sHi := max d.line₁.slope d.line₂.slope
  match d.kind with
  | .bowtie => [⟨sLo, 1⟩, ⟨sHi, -1⟩]
  | .hourglass => [⟨sLo, -1⟩, ⟨sHi, 1⟩]

private theorem eval_buildSlopeEventsM (D : List DoubleWedge) :
    (buildSlopeEventsM (D.map DoubleWedge.toData)).eval realGeomOracle =
      D.flatMap dwSlopeEvents := by
  induction D with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.map_cons, buildSlopeEventsM, eval_bind, ih, List.flatMap_cons,
      dwSlopeEvents, DoubleWedge.toData_a₁, DoubleWedge.toData_a₂, DoubleWedge.toData_kind]
    by_cases hlt : d.line₁.slope < d.line₂.slope
    · have ht : (gLt d.line₁.slope d.line₂.slope).eval realGeomOracle = true :=
        (eval_gLt_eq_true _ _).2 hlt
      rw [ht, min_eq_left hlt.le, max_eq_right hlt.le]
      cases d.kind <;> simp
    · have hf : (gLt d.line₁.slope d.line₂.slope).eval realGeomOracle = false :=
        (eval_gLt_eq_false _ _).2 hlt
      have hle : d.line₂.slope ≤ d.line₁.slope := le_of_not_gt hlt
      rw [hf, min_eq_right hle, max_eq_left hle]
      cases d.kind <;> simp

private theorem eval_buildSlopeEventsM_length (D : List DoubleWedge) :
    ((buildSlopeEventsM (D.map DoubleWedge.toData)).eval realGeomOracle).length = 2 * D.length := by
  rw [eval_buildSlopeEventsM]
  induction D with
  | nil => rfl
  | cons d ds ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, ih]
    have h2 : (dwSlopeEvents d).length = 2 := by dsimp [dwSlopeEvents]; cases d.kind <;> rfl
    omega

private theorem countQueries_buildSlopeEventsM (D : List (DoubleWedgeData ℝ)) :
    (buildSlopeEventsM D).countQueries realGeomOracle = 2 * D.length := by
  induction D with
  | nil => rfl
  | cons d ds ih =>
    simp only [buildSlopeEventsM, countQueries_bind, countQueries_gTick, countQueries_gLt, ih,
      List.length_cons]
    cases d.kind <;> simp <;> omega

/-- Linear sweep through sorted slope events: processes all events at the current slope `cur`
before checking whether `acc = 0` on the open gap `(cur, next)`. -/
private def sweepEventsAuxM {R : Type} (cur : R) (acc : ℤ) :
    List (SlopeEvent R) → GeomM R (Option R)
  | [] => pure none
  | e :: rest => do
    let _ ← gTick
    let same ← gEq cur e.s
    if same then
      sweepEventsAuxM cur (acc + e.delta) rest
    else if acc == 0 then
      let sum ← gAdd cur e.s
      let two ← gConst 2
      let mid ← gDiv sum two
      pure (some mid)
    else
      sweepEventsAuxM e.s (acc + e.delta) rest

private theorem countQueries_sweepEventsAuxM_le (cur : ℝ) (acc : ℤ) (evs : List (SlopeEvent ℝ)) :
    (sweepEventsAuxM cur acc evs).countQueries realGeomOracle ≤ 2 * evs.length + 3 := by
  induction evs generalizing cur acc with
  | nil => simp [sweepEventsAuxM]
  | cons e rest ih =>
    simp only [sweepEventsAuxM, countQueries_bind, countQueries_gTick, countQueries_gEq,
      List.length_cons]
    by_cases hsame : cur = e.s
    · have ht : (gEq cur e.s).eval realGeomOracle = true := (eval_gEq_eq_true _ _).2 hsame
      rw [ht]; simp only [↓reduceIte]; have := ih cur (acc + e.delta); omega
    · have hf : (gEq cur e.s).eval realGeomOracle = false := (eval_gEq_eq_false _ _).2 hsame
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      split_ifs
      · simp
      · have := ih e.s (acc + e.delta); omega

/-- `O(n log n)` slope-sweep algorithm (`main.tex:410-421`):
* returns `some none` when `⊤` (vertical slope) is uncovered (zero hourglasses);
* returns `some (some a)` when `⊤` is covered and finite slope `a ∈ ℝ` is uncovered;
* returns `none` iff `D` covers every slope in `ℝ ∪ {∞}`. -/
def findUncoveredSlopeM {R : Type} (D : List (DoubleWedgeData R)) :
    GeomM R (Option (Option R)) := do
  let h0 ← countHourglassesM D
  if h0 == 0 then
    pure (some none)
  else
    let evs ← buildSlopeEventsM D
    let sorted ← mergeSortByKeyM (·.s) evs
    match sorted with
    | [] => pure (some none)
    | e :: rest =>
      let res ← sweepEventsAuxM e.s ((h0 : ℤ) + e.delta) rest
      pure (res.map some)

/-- `O(n log n)` decision procedure checking whether `D` covers all slopes (`main.tex:421`). -/
def coversAllSlopesM {R : Type} (D : List (DoubleWedgeData R)) : GeomM R Bool := do
  let res ← findUncoveredSlopeM D
  pure res.isNone

private theorem slope_cover_count_eq (D : List DoubleWedge) (m : ℝ)
    (hnot_ev : ∀ e ∈ D.flatMap dwSlopeEvents, e.s ≠ m) :
    ((D.filter fun d ↦ d.kind == .hourglass).length : ℤ) +
      (((D.flatMap dwSlopeEvents).filter fun e ↦ @decide (e.s ≤ m)
        (Classical.propDecidable _)).map (·.delta)).sum =
    ((D.filter fun d ↦ @decide (d.CoversSlope (m : WithTop ℝ))
        (Classical.propDecidable _)).length : ℤ) := by
  induction D with
  | nil => simp
  | cons d ds ih =>
    have hnot_d : ∀ e ∈ dwSlopeEvents d, e.s ≠ m := fun e he ↦
      hnot_ev e (List.mem_flatMap.2 ⟨d, List.mem_cons_self, he⟩)
    have hnot_ds : ∀ e ∈ ds.flatMap dwSlopeEvents, e.s ≠ m := fun e he ↦
      hnot_ev e (by rw [List.flatMap_cons]; exact List.mem_append_right _ he)
    have ih' := ih hnot_ds
    simp only [List.flatMap_cons, List.filter_append, List.map_append, List.sum_append,
      List.filter_cons]
    set sLo := min d.line₁.slope d.line₂.slope
    set sHi := max d.line₁.slope d.line₂.slope
    have hsLo_lt : sLo < sHi := by
      rcases lt_or_gt_of_ne d.hslope with h | h
      · rw [show sLo = d.line₁.slope from min_eq_left h.le,
          show sHi = d.line₂.slope from max_eq_right h.le]; exact h
      · rw [show sLo = d.line₂.slope from min_eq_right h.le,
          show sHi = d.line₁.slope from max_eq_left h.le]; exact h
    cases hk : d.kind
    · have hneLo : sLo ≠ m := hnot_d ⟨sLo, 1⟩ (by simp [dwSlopeEvents, hk, sLo])
      have hneHi : sHi ≠ m := hnot_d ⟨sHi, -1⟩ (by simp [dwSlopeEvents, hk, sHi])
      have hcov : d.CoversSlope (m : WithTop ℝ) ↔ sLo ≤ m ∧ m ≤ sHi := by
        rw [d.coversSlope_bowtie_iff hk]; simp [sLo, sHi]
      have hev_d : dwSlopeEvents d = [⟨sLo, 1⟩, ⟨sHi, -1⟩] := by simp [dwSlopeEvents, hk, sLo, sHi]
      rw [hev_d, show (WedgeKind.bowtie == WedgeKind.hourglass) = false from rfl]
      simp only [Bool.false_eq_true, ↓reduceIte, List.filter_cons, List.filter_nil, hcov]
      by_cases h1 : sLo ≤ m <;> by_cases h2 : sHi ≤ m
      · have hnot_le : ¬(m ≤ sHi) := fun h ↦ hneHi (le_antisymm h2 h)
        simp only [h1, h2, hnot_le, and_false, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      · have hle : m ≤ sHi := le_of_not_ge h2
        simp only [h1, h2, hle, and_self, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.length_cons,
          Nat.cast_add, Nat.cast_one]
        omega
      · exfalso; linarith
      · simp only [h1, h2, false_and, decide_false, Bool.false_eq_true, ↓reduceIte,
          List.map_nil, List.sum_nil]
        omega
    · have hneLo : sLo ≠ m := hnot_d ⟨sLo, -1⟩ (by simp [dwSlopeEvents, hk, sLo])
      have hneHi : sHi ≠ m := hnot_d ⟨sHi, 1⟩ (by simp [dwSlopeEvents, hk, sHi])
      have hcov : d.CoversSlope (m : WithTop ℝ) ↔ m ≤ sLo ∨ sHi ≤ m := by
        rw [d.coversSlope_hourglass_iff hk]; simp [sLo, sHi]
      have hev_d : dwSlopeEvents d = [⟨sLo, -1⟩, ⟨sHi, 1⟩] := by simp [dwSlopeEvents, hk, sLo, sHi]
      rw [hev_d, show (WedgeKind.hourglass == WedgeKind.hourglass) = true from rfl]
      simp only [↓reduceIte, List.length_cons, List.filter_cons, List.filter_nil, hcov,
        Nat.cast_add, Nat.cast_one]
      by_cases h1 : sLo ≤ m <;> by_cases h2 : sHi ≤ m
      · simp only [h1, h2, or_true, decide_true, ↓reduceIte, List.map_cons, List.map_nil,
          List.sum_cons, List.sum_nil, List.length_cons, Nat.cast_add, Nat.cast_one]
        omega
      · have hnot_le : ¬(m ≤ sLo) := fun h ↦ hneLo (le_antisymm h1 h)
        simp only [h1, h2, hnot_le, or_self, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
        omega
      · exfalso; linarith
      · have hle : m ≤ sLo := le_of_not_ge h1
        simp only [h1, h2, hle, true_or, decide_true, decide_false, Bool.false_eq_true,
          ↓reduceIte, List.map_nil, List.sum_nil, List.length_cons, Nat.cast_add, Nat.cast_one]
        omega

/-- Exactness of `sweepEventsAuxM` on a sorted event list `pref ++ rest`. -/
private theorem eval_sweepEventsAuxM (h0 : ℤ) (pref rest : List (SlopeEvent ℝ))
    (cur : ℝ) (hcur_pref : ∀ e ∈ pref, e.s ≤ cur) (hcur_rest : ∀ e ∈ rest, cur ≤ e.s)
    (hsort : rest.Pairwise (fun a b ↦ a.s ≤ b.s)) :
    match (sweepEventsAuxM cur (h0 + (pref.map (·.delta)).sum) rest).eval realGeomOracle with
    | some mid =>
      (∀ e ∈ pref ++ rest, e.s ≠ mid) ∧
      h0 + (((pref ++ rest).filter fun e ↦ @decide (e.s ≤ mid)
          (Classical.propDecidable _)).map (·.delta)).sum = 0
    | none =>
      ∀ mid : ℝ, cur < mid → (∃ e ∈ rest, mid < e.s) →
        (∀ e ∈ pref ++ rest, e.s ≠ mid) →
        h0 + (((pref ++ rest).filter fun e ↦ @decide (e.s ≤ mid)
            (Classical.propDecidable _)).map (·.delta)).sum ≠ 0 := by
  induction rest generalizing pref cur with
  | nil =>
    simp only [sweepEventsAuxM, eval_pure]
    intro mid _ ⟨e, he, _⟩ _; cases he
  | cons e rs ih =>
    have hpe : ∀ x ∈ rs, e.s ≤ x.s := (List.pairwise_cons.1 hsort).1
    have hrs : rs.Pairwise (fun a b ↦ a.s ≤ b.s) := (List.pairwise_cons.1 hsort).2
    have hce : cur ≤ e.s := hcur_rest e List.mem_cons_self
    simp only [sweepEventsAuxM, eval_bind]
    by_cases hsame : cur = e.s
    · have ht : (gEq cur e.s).eval realGeomOracle = true := (eval_gEq_eq_true _ _).2 hsame
      rw [ht]; simp only [↓reduceIte]
      have hacc : h0 + (pref.map (·.delta)).sum + e.delta =
          h0 + ((pref ++ [e]).map (·.delta)).sum := by simp [add_assoc]
      rw [hacc]
      have hres := ih (pref ++ [e]) cur
        (fun x hx ↦ by
          rcases List.mem_append.1 hx with h | h
          · exact hcur_pref x h
          · simp only [List.mem_singleton] at h; rw [h, hsame])
        (fun x hx ↦ hsame ▸ hpe x hx) hrs
      have hperm : (pref ++ [e]) ++ rs = pref ++ e :: rs := by simp
      rw [hperm] at hres
      cases hval : (sweepEventsAuxM cur (h0 + ((pref ++ [e]).map (·.delta)).sum) rs).eval
          realGeomOracle with
      | some mid => rw [hval] at hres; exact hres
      | none =>
        rw [hval] at hres
        intro mid hcm ⟨e', he', hlt⟩ hne
        apply hres mid hcm _ hne
        rcases List.mem_cons.1 he' with rfl | hmem
        · linarith
        · exact ⟨e', hmem, hlt⟩
    · have hf : (gEq cur e.s).eval realGeomOracle = false := (eval_gEq_eq_false _ _).2 hsame
      have hlt_ce : cur < e.s := lt_of_le_of_ne hce hsame
      rw [hf]; simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hzero : h0 + (pref.map (·.delta)).sum = 0
      · simp only [hzero, beq_self_eq_true, ↓reduceIte, eval_bind, eval_gAdd, eval_gConst,
          Rat.cast_ofNat, eval_gDiv, eval_pure]
        set mid : ℝ := (cur + e.s) / 2
        have hcm : cur < mid := by dsimp [mid]; linarith
        have hme : mid < e.s := by dsimp [mid]; linarith
        have hne : ∀ x ∈ pref ++ e :: rs, x.s ≠ mid := by
          intro x hx
          rcases List.mem_append.1 hx with h | h
          · have := hcur_pref x h; linarith
          · have := (List.mem_cons.1 h).elim (fun h1 ↦ h1 ▸ le_rfl) (fun h2 ↦ hpe x h2)
            linarith
        have hfilt_pref : pref.filter (fun x ↦ @decide (x.s ≤ mid) (Classical.propDecidable _)) =
            pref := List.filter_eq_self.2 fun x hx ↦ by
          simp only [decide_eq_true_eq]; linarith [hcur_pref x hx]
        have hfilt_rest : (e :: rs).filter
            (fun x ↦ @decide (x.s ≤ mid) (Classical.propDecidable _)) = [] :=
          List.filter_eq_nil_iff.2 fun x hx ↦ by
            simp only [decide_eq_true_eq]
            have hge : e.s ≤ x.s :=
              (List.mem_cons.1 hx).elim (fun h1 ↦ h1 ▸ le_rfl) (fun h2 ↦ hpe x h2)
            linarith
        refine ⟨hne, ?_⟩
        rw [List.filter_append, hfilt_pref, hfilt_rest, List.append_nil]
        exact hzero
      · have hbf : ((h0 + (pref.map (·.delta)).sum) == 0) = false := beq_false_of_ne hzero
        simp only [hbf, Bool.false_eq_true, ↓reduceIte]
        have hacc : h0 + (pref.map (·.delta)).sum + e.delta =
            h0 + ((pref ++ [e]).map (·.delta)).sum := by simp [add_assoc]
        rw [hacc]
        have hres := ih (pref ++ [e]) e.s
          (fun x hx ↦ by
            rcases List.mem_append.1 hx with h | h
            · exact (hcur_pref x h).trans hce
            · simp only [List.mem_singleton] at h; rw [h])
          hpe hrs
        have hperm : (pref ++ [e]) ++ rs = pref ++ e :: rs := by simp
        rw [hperm] at hres
        cases hval : (sweepEventsAuxM e.s (h0 + ((pref ++ [e]).map (·.delta)).sum) rs).eval
            realGeomOracle with
        | some mid => rw [hval] at hres; exact hres
        | none =>
          rw [hval] at hres
          intro mid hcm ⟨e', he', hlt⟩ hne
          by_cases hlt_e : mid < e.s
          · have hfilt_pref : pref.filter
                (fun x ↦ @decide (x.s ≤ mid) (Classical.propDecidable _)) = pref :=
              List.filter_eq_self.2 fun x hx ↦ by
                simp only [decide_eq_true_eq]; linarith [hcur_pref x hx]
            have hfilt_rest : (e :: rs).filter
                (fun x ↦ @decide (x.s ≤ mid) (Classical.propDecidable _)) = [] :=
              List.filter_eq_nil_iff.2 fun x hx ↦ by
                simp only [decide_eq_true_eq]
                have hge : e.s ≤ x.s :=
                  (List.mem_cons.1 hx).elim (fun h1 ↦ h1 ▸ le_rfl) (fun h2 ↦ hpe x h2)
                linarith
            rw [List.filter_append, hfilt_pref, hfilt_rest, List.append_nil]
            exact hzero
          · have hgt_e : e.s < mid :=
              lt_of_le_of_ne (le_of_not_gt hlt_e)
                (hne e (List.mem_append_right _ List.mem_cons_self))
            apply hres mid hgt_e _ hne
            rcases List.mem_cons.1 he' with rfl | hmem
            · linarith
            · exact ⟨e', hmem, hlt⟩

/-- **Exact correctness of `findUncoveredSlopeM`** (`main.tex:410-421`). -/
theorem eval_findUncoveredSlopeM (D : List DoubleWedge) :
    match (findUncoveredSlopeM (D.map DoubleWedge.toData)).eval realGeomOracle with
    | some none => ∀ d ∈ D, ¬d.CoversSlope ⊤
    | some (some a) => (∃ d ∈ D, d.CoversSlope ⊤) ∧ ∀ d ∈ D, ¬d.CoversSlope (a : WithTop ℝ)
    | none => ∀ s : WithTop ℝ, ∃ d ∈ D, d.CoversSlope s := by
  simp only [findUncoveredSlopeM, eval_bind, eval_countHourglassesM]
  set h0 := (D.filter fun d ↦ d.kind == .hourglass).length
  by_cases hh0 : h0 = 0
  · simp only [hh0, beq_self_eq_true, ↓reduceIte, eval_pure]
    intro d hd hcov
    cases hk : d.kind
    · exact ((d.coversSlope_bowtie_iff hk ⊤).1 hcov).elim fun _ ⟨hc, _⟩ ↦ WithTop.top_ne_coe hc
    · have hmem : d ∈ D.filter (fun x ↦ x.kind == .hourglass) :=
        List.mem_filter.2 ⟨hd, by simp [hk]⟩
      have : 0 < h0 := List.length_pos_of_mem hmem
      omega
  · have hbf : (h0 == 0) = false := beq_false_of_ne hh0
    have hcov_top : ∃ d ∈ D, d.CoversSlope ⊤ := by
      have hne : (D.filter fun d ↦ d.kind == .hourglass) ≠ [] := by
        intro h; exact hh0 (by simp [h0, h])
      obtain ⟨d, hd⟩ := List.exists_mem_of_ne_nil _ hne
      have hd' := List.mem_filter.1 hd
      have hk : d.kind = .hourglass := by cases h : d.kind <;> simp [h] at hd' ⊢
      exact ⟨d, hd'.1, (d.coversSlope_hourglass_iff hk ⊤).2 (Or.inl rfl)⟩
    simp only [hbf, Bool.false_eq_true, ↓reduceIte, eval_bind, eval_buildSlopeEventsM]
    set sorted := (mergeSortByKeyM (·.s) (D.flatMap dwSlopeEvents)).eval realGeomOracle
    have hperm : sorted.Perm (D.flatMap dwSlopeEvents) := eval_mergeSortByKeyM_perm _ _
    have hpw : sorted.Pairwise (fun a b ↦ a.s ≤ b.s) := eval_mergeSortByKeyM_pairwise _ _
    cases hsorted : sorted with
    | nil =>
      exfalso
      obtain ⟨d, hd, -⟩ := hcov_top
      have hnil : D.flatMap dwSlopeEvents = [] := by
        rw [hsorted] at hperm; exact hperm.symm.eq_nil
      have : (dwSlopeEvents d) ≠ [] := by dsimp [dwSlopeEvents]; cases d.kind <;> simp
      obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ this
      have : e ∈ D.flatMap dwSlopeEvents := List.mem_flatMap.2 ⟨d, hd, he⟩
      rw [hnil] at this; cases this
    | cons e rs =>
      rw [hsorted] at hperm hpw
      have he_le : ∀ x ∈ rs, e.s ≤ x.s := (List.pairwise_cons.1 hpw).1
      have hrs_pw : rs.Pairwise (fun a b ↦ a.s ≤ b.s) := (List.pairwise_cons.1 hpw).2
      have hsweep := eval_sweepEventsAuxM (h0 : ℤ) [e] rs e.s
        (fun x hx ↦ by simp only [List.mem_singleton] at hx; rw [hx]) he_le hrs_pw
      have hacc_eq : (h0 : ℤ) + ([e].map (·.delta)).sum = (h0 : ℤ) + e.delta := by simp
      rw [hacc_eq] at hsweep
      simp only [eval_bind, eval_pure]
      have hsum_perm : ∀ mid : ℝ,
          (((e :: rs).filter fun x ↦ @decide (x.s ≤ mid) (Classical.propDecidable _)).map
            (·.delta)).sum =
          (((D.flatMap dwSlopeEvents).filter fun x ↦ @decide (x.s ≤ mid)
            (Classical.propDecidable _)).map (·.delta)).sum := fun mid ↦
        ((hperm.filter _).map _).sum_eq
      cases hval : (sweepEventsAuxM e.s ((h0 : ℤ) + e.delta) rs).eval realGeomOracle with
      | some mid =>
        rw [hval] at hsweep
        simp only [Option.map_some]
        refine ⟨hcov_top, fun d hd hcov ↦ ?_⟩
        have hnot_ev : ∀ x ∈ D.flatMap dwSlopeEvents, x.s ≠ mid := fun x hx ↦
          hsweep.1 x (hperm.mem_iff.2 hx)
        have hcnt := slope_cover_count_eq D mid hnot_ev
        have hsum0 : (h0 : ℤ) + (((D.flatMap dwSlopeEvents).filter fun x ↦
            @decide (x.s ≤ mid) (Classical.propDecidable _)).map (·.delta)).sum = 0 := by
          rw [← hsum_perm mid]; simpa using hsweep.2
        have hlen0 : (D.filter fun d ↦ @decide (d.CoversSlope (mid : WithTop ℝ))
            (Classical.propDecidable _)).length = 0 := by omega
        have hmem : d ∈ D.filter fun d ↦ @decide (d.CoversSlope (mid : WithTop ℝ))
            (Classical.propDecidable _) := List.mem_filter.2 ⟨hd, by simp [hcov]⟩
        have := List.length_pos_of_mem hmem
        omega
      | none =>
        rw [hval] at hsweep
        simp only [Option.map_none]
        intro s
        cases s with
        | top => exact hcov_top
        | coe mid =>
          by_contra hnone; push Not at hnone
          -- `mid` is not any event slope (every event slope is covered by its own double-wedge!)
          have hnot_ev : ∀ x ∈ D.flatMap dwSlopeEvents, x.s ≠ mid := by
            intro x hx heq
            obtain ⟨d, hd, hxd⟩ := List.mem_flatMap.1 hx
            apply hnone d hd
            cases hk : d.kind
            · rw [d.coversSlope_bowtie_iff hk]
              simp only [dwSlopeEvents, hk, List.mem_cons, List.not_mem_nil, or_false] at hxd
              rcases hxd with rfl | rfl <;> exact ⟨mid, rfl, by simp [← heq], by simp [← heq]⟩
            · rw [d.coversSlope_hourglass_iff hk]
              right
              simp only [dwSlopeEvents, hk, List.mem_cons, List.not_mem_nil, or_false] at hxd
              rcases hxd with rfl | rfl <;> exact ⟨mid, rfl, by simp [← heq]⟩
          -- Because `h0 > 0`, some hourglass `d_h ∈ D` has `sLo < mid < sHi`, so `e.s < mid`
          -- and `∃ e' ∈ rs, mid < e'.s`!
          obtain ⟨dh, hdh, hdh_top⟩ := hcov_top
          have hdh_hk : dh.kind = .hourglass := by
            cases hk : dh.kind
            · exfalso
              obtain ⟨_, hc, -⟩ := (dh.coversSlope_bowtie_iff hk ⊤).1 hdh_top
              exact WithTop.top_ne_coe hc
            · rfl
          have hdh_not := hnone dh hdh
          rw [dh.coversSlope_hourglass_iff hdh_hk] at hdh_not
          push Not at hdh_not
          have hdh_mid : min dh.line₁.slope dh.line₂.slope < mid ∧
              mid < max dh.line₁.slope dh.line₂.slope := by
            have := hdh_not.2 mid rfl; exact ⟨this.1, this.2⟩
          have hmem_lo : ⟨min dh.line₁.slope dh.line₂.slope, -1⟩ ∈ e :: rs :=
            hperm.mem_iff.2 (List.mem_flatMap.2 ⟨dh, hdh, by simp [dwSlopeEvents, hdh_hk]⟩)
          have hmem_hi : ⟨max dh.line₁.slope dh.line₂.slope, 1⟩ ∈ e :: rs :=
            hperm.mem_iff.2 (List.mem_flatMap.2 ⟨dh, hdh, by simp [dwSlopeEvents, hdh_hk]⟩)
          have he_lt_mid : e.s < mid := by
            rcases List.mem_cons.1 hmem_lo with h | h
            · rw [← h]; exact hdh_mid.1
            · exact lt_of_le_of_lt (he_le _ h) hdh_mid.1
          have hex_gt : ∃ e' ∈ rs, mid < e'.s := by
            rcases List.mem_cons.1 hmem_hi with h | h
            · exfalso; have : e.s = max dh.line₁.slope dh.line₂.slope := by rw [← h]
              linarith [hdh_mid.2]
            · exact ⟨_, h, hdh_mid.2⟩
          have hne_sorted : ∀ x ∈ [e] ++ rs, x.s ≠ mid := fun x hx ↦
            hnot_ev x (hperm.mem_iff.1 hx)
          have hnonzero := hsweep mid he_lt_mid hex_gt hne_sorted
          have hcnt := slope_cover_count_eq D mid hnot_ev
          have hfilt_nil : (D.filter fun d ↦ @decide (d.CoversSlope (mid : WithTop ℝ))
              (Classical.propDecidable _)) = [] :=
            List.filter_eq_nil_iff.2 fun d hd ↦ by simp [hnone d hd]
          rw [hfilt_nil] at hcnt
          rw [List.singleton_append, hsum_perm mid] at hnonzero
          exact hnonzero (by simpa [h0] using hcnt)

theorem countQueries_findUncoveredSlopeM_le (D : List DoubleWedge) :
    (findUncoveredSlopeM (D.map DoubleWedge.toData)).countQueries realGeomOracle ≤
      2 * D.length * Nat.clog 2 (2 * D.length) + 7 * D.length + 3 := by
  simp only [findUncoveredSlopeM, countQueries_bind, countQueries_countHourglassesM,
    List.length_map, eval_countHourglassesM]
  split_ifs
  · simp; omega
  · simp only [countQueries_bind, countQueries_buildSlopeEventsM, List.length_map]
    set evs := (buildSlopeEventsM (D.map DoubleWedge.toData)).eval realGeomOracle
    have hevs_len : evs.length = 2 * D.length := eval_buildSlopeEventsM_length D
    have hsort_c : (mergeSortByKeyM (·.s) evs).countQueries realGeomOracle ≤
        2 * D.length * Nat.clog 2 (2 * D.length) := by
      simpa [hevs_len] using countQueries_mergeSortByKeyM_le (·.s) evs
    have hperm : ((mergeSortByKeyM (·.s) evs).eval realGeomOracle).Perm evs :=
      eval_mergeSortByKeyM_perm _ _
    cases hsorted : (mergeSortByKeyM (·.s) evs).eval realGeomOracle with
    | nil => simp only [countQueries_pure]; omega
    | cons e rs =>
      simp only [countQueries_bind, countQueries_pure, add_zero]
      have hrs_len : rs.length + 1 = 2 * D.length := by
        have := hperm.length_eq; rw [hsorted, List.length_cons, hevs_len] at this; exact this
      have hsw := countQueries_sweepEventsAuxM_le e.s
        (((D.filter fun d ↦ d.kind == .hourglass).length : ℤ) + e.delta) rs
      omega

/-- **Decidability remark (`main.tex:421`)**: checking whether `D` covers all slopes takes
`O(n log n)` operations. -/
theorem coversAllSlopesM_spec (D : List DoubleWedge) :
    ((coversAllSlopesM (D.map DoubleWedge.toData)).eval realGeomOracle = true ↔
      ∀ s : WithTop ℝ, ∃ d ∈ D, d.CoversSlope s) ∧
    (coversAllSlopesM (D.map DoubleWedge.toData)).countQueries realGeomOracle ≤
      2 * D.length * Nat.clog 2 (2 * D.length) + 7 * D.length + 3 := by
  have hev := eval_findUncoveredSlopeM D
  have hcq := countQueries_findUncoveredSlopeM_le D
  constructor
  · simp only [coversAllSlopesM, eval_bind, eval_pure]
    cases h : (findUncoveredSlopeM (D.map DoubleWedge.toData)).eval realGeomOracle with
    | none => rw [h] at hev; simp [hev]
    | some opt =>
      rw [h] at hev; simp only [Option.isNone_some, Bool.false_eq_true, false_iff, not_forall,
        not_exists]
      cases opt with
      | none => exact ⟨⊤, fun d ⟨hd, hcov⟩ ↦ hev d hd hcov⟩
      | some a => exact ⟨(a : WithTop ℝ), fun d ⟨hd, hcov⟩ ↦ hev.2 d hd hcov⟩
  · simpa [coversAllSlopesM, countQueries_bind, countQueries_pure] using hcq

/-! ### Part 2: Exact orientation-preserving linear shear `Φ_a` -/

/-- Exact linear shear `Φ_a(x, y) = (y - a * x, -x)` sending slope-`a` lines to verticals. -/
@[expose] def shearPt (a : ℝ) (p : Pt) : Pt := mkPt (p 1 - a * p 0) (-p 0)

/-- Inverse shear `Φ_a⁻¹(u, v) = (-v, u - a * v)`. -/
@[expose] def unshearPt (a : ℝ) (q : Pt) : Pt := mkPt (-q 1) (q 0 - a * q 1)

theorem shearPt_unshearPt (a : ℝ) (q : Pt) : shearPt a (unshearPt a q) = q := by
  apply pt_ext <;> simp only [shearPt, unshearPt, mkPt_zero, mkPt_one] <;> ring

theorem unshearPt_shearPt (a : ℝ) (p : Pt) : unshearPt a (shearPt a p) = p := by
  apply pt_ext <;> simp only [shearPt, unshearPt, mkPt_zero, mkPt_one] <;> ring

/-- Transform a double-wedge data record (not covering slope `a`) into a sheared bowtie record. -/
def shearBowtieDataM {R : Type} (a : R) (d : DoubleWedgeData R) : GeomM R (DoubleWedgeData R) := do
  let one ← gConst 1
  let d1 ← gSub a d.a₁
  let m1' ← gDiv one d1
  let nd1 ← gNeg d1
  let b1' ← gDiv d.b₁ nd1
  let d2 ← gSub a d.a₂
  let m2' ← gDiv one d2
  let nd2 ← gNeg d2
  let b2' ← gDiv d.b₂ nd2
  pure ⟨m1', b1', m2', b2', .bowtie⟩

private theorem countQueries_shearBowtieDataM (a : ℝ) (d : DoubleWedgeData ℝ) :
    (shearBowtieDataM a d).countQueries realGeomOracle = 9 := by
  simp [shearBowtieDataM]

/-- Exact sheared bowtie as a canonical `DoubleWedge` when `¬d.CoversSlope a`. -/
noncomputable def shearToBowtie (a : ℝ) (d : DoubleWedge)
    (huncov : ¬d.CoversSlope (a : WithTop ℝ)) : DoubleWedge where
  line₁ := ⟨1 / (a - d.line₁.slope), d.line₁.intercept / (d.line₁.slope - a)⟩
  line₂ := ⟨1 / (a - d.line₂.slope), d.line₂.intercept / (d.line₂.slope - a)⟩
  hslope := by
    have h1 : a ≠ d.line₁.slope := by
      intro heq; apply huncov
      cases hk : d.kind
      · rw [d.coversSlope_bowtie_iff hk]
        exact ⟨a, rfl, heq ▸ min_le_left _ _, heq ▸ le_max_left _ _⟩
      · rw [d.coversSlope_hourglass_iff hk]; right
        rcases le_total d.line₁.slope d.line₂.slope with h | h
        · exact ⟨a, rfl, Or.inl (by simp [heq, min_eq_left h])⟩
        · exact ⟨a, rfl, Or.inr (by simp [heq, max_eq_left h])⟩
    have h2 : a ≠ d.line₂.slope := by
      intro heq; apply huncov
      cases hk : d.kind
      · rw [d.coversSlope_bowtie_iff hk]
        exact ⟨a, rfl, heq ▸ min_le_right _ _, heq ▸ le_max_right _ _⟩
      · rw [d.coversSlope_hourglass_iff hk]; right
        rcases le_total d.line₁.slope d.line₂.slope with h | h
        · exact ⟨a, rfl, Or.inr (by simp [heq, max_eq_right h])⟩
        · exact ⟨a, rfl, Or.inl (by simp [heq, min_eq_right h])⟩
    intro h
    have hsub1 : a - d.line₁.slope ≠ 0 := sub_ne_zero.mpr h1
    have hsub2 : a - d.line₂.slope ≠ 0 := sub_ne_zero.mpr h2
    have heq : a - d.line₁.slope = a - d.line₂.slope :=
      inv_inj.mp (by simpa [one_div] using h)
    exact d.hslope (by linarith)
  kind := .bowtie

private theorem eval_shearBowtieDataM (a : ℝ) (d : DoubleWedge)
    (huncov : ¬d.CoversSlope (a : WithTop ℝ)) :
    (shearBowtieDataM a d.toData).eval realGeomOracle = (shearToBowtie a d huncov).toData := by
  cases h : (shearToBowtie a d huncov).toData
  have ha1 := congrArg DoubleWedgeData.a₁ h
  have hb1 := congrArg DoubleWedgeData.b₁ h
  have ha2 := congrArg DoubleWedgeData.a₂ h
  have hb2 := congrArg DoubleWedgeData.b₂ h
  have hk := congrArg DoubleWedgeData.kind h
  simp only [DoubleWedge.toData_a₁, DoubleWedge.toData_b₁, DoubleWedge.toData_a₂,
    DoubleWedge.toData_b₂, DoubleWedge.toData_kind, shearToBowtie] at ha1 hb1 ha2 hb2 hk
  simp only [shearBowtieDataM, eval_bind, eval_gConst, Rat.cast_one, eval_gSub, eval_gDiv,
    eval_gNeg, eval_pure, DoubleWedge.toData_a₁, DoubleWedge.toData_b₁, DoubleWedge.toData_a₂,
    DoubleWedge.toData_b₂]
  rw [← ha1, ← hb1, ← ha2, ← hb2, ← hk]
  congr 1 <;> ring_nf

/-- Membership invariance under the exact linear shear `Φ_a`:
`p ∈ d.toSet ↔ shearPt a p ∈ (shearToBowtie a d huncov).toSet`. -/
theorem mem_shearToBowtie_iff (a : ℝ) (d : DoubleWedge)
    (huncov : ¬d.CoversSlope (a : WithTop ℝ)) (p : Pt) :
    p ∈ d.toSet ↔ shearPt a p ∈ (shearToBowtie a d huncov).toSet := by
  have h1 : d.line₁.slope - a ≠ 0 := by
    intro h; apply huncov
    have heq : d.line₁.slope = a := sub_eq_zero.1 h
    cases hk : d.kind
    · rw [d.coversSlope_bowtie_iff hk]; exact ⟨a, rfl, heq ▸ min_le_left _ _, heq ▸ le_max_left _ _⟩
    · rw [d.coversSlope_hourglass_iff hk]; right
      rcases le_total d.line₁.slope d.line₂.slope with hle | hle
      · exact ⟨a, rfl, Or.inl (by simp [← heq, min_eq_left hle])⟩
      · exact ⟨a, rfl, Or.inr (by simp [← heq, max_eq_left hle])⟩
  have h2 : d.line₂.slope - a ≠ 0 := by
    intro h; apply huncov
    have heq : d.line₂.slope = a := sub_eq_zero.1 h
    cases hk : d.kind
    · rw [d.coversSlope_bowtie_iff hk]
      exact ⟨a, rfl, heq ▸ min_le_right _ _, heq ▸ le_max_right _ _⟩
    · rw [d.coversSlope_hourglass_iff hk]; right
      rcases le_total d.line₁.slope d.line₂.slope with hle | hle
      · exact ⟨a, rfl, Or.inr (by simp [← heq, max_eq_right hle])⟩
      · exact ⟨a, rfl, Or.inl (by simp [← heq, min_eq_right hle])⟩
  have hlin : ∀ (m b : ℝ), m - a ≠ 0 →
      p 1 - (m * p 0 + b) =
        (m - a) * (-p 0 - (1 / (a - m) * (p 1 - a * p 0) + b / (m - a))) := by
    intro m b hma
    have ham : a - m ≠ 0 := fun h ↦ hma (by linarith)
    field_simp [hma, ham]; ring
  have hprod : (p 1 - d.line₁.eval (p 0)) * (p 1 - d.line₂.eval (p 0)) =
      (d.line₁.slope - a) * (d.line₂.slope - a) *
        ((shearPt a p 1 - (shearToBowtie a d huncov).line₁.eval (shearPt a p 0)) *
         (shearPt a p 1 - (shearToBowtie a d huncov).line₂.eval (shearPt a p 0))) := by
    simp only [NonVerticalLine.eval_coords, shearPt, shearToBowtie, mkPt_zero, mkPt_one]
    rw [hlin d.line₁.slope d.line₁.intercept h1, hlin d.line₂.slope d.line₂.intercept h2]
    ring
  have hbowtie_iff : ∀ (w : DoubleWedge), w.kind = .bowtie → ∀ q : Pt,
      q ∈ w.toSet ↔ (q 1 - w.line₁.eval (q 0)) * (q 1 - w.line₂.eval (q 0)) ≤ 0 := by
    intro w hwk q
    rw [w.mem_toSet_bowtie_iff hwk]
    simp only [DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max]
    constructor
    · rintro ⟨hlo, hhi⟩
      rcases le_total (w.line₁.eval (q 0)) (w.line₂.eval (q 0)) with h | h
      · rw [min_eq_left h] at hlo; rw [max_eq_right h] at hhi; nlinarith
      · rw [min_eq_right h] at hlo; rw [max_eq_left h] at hhi; nlinarith
    · intro hp
      rcases le_total (w.line₁.eval (q 0)) (w.line₂.eval (q 0)) with h | h
      · rw [min_eq_left h, max_eq_right h]
        constructor <;> by_contra hc <;> push Not at hc <;> nlinarith
      · rw [min_eq_right h, max_eq_left h]
        constructor <;> by_contra hc <;> push Not at hc <;> nlinarith
  have hhour_iff : ∀ (w : DoubleWedge), w.kind = .hourglass → ∀ q : Pt,
      q ∈ w.toSet ↔ 0 ≤ (q 1 - w.line₁.eval (q 0)) * (q 1 - w.line₂.eval (q 0)) := by
    intro w hwk q
    rw [w.mem_toSet_hourglass_iff hwk]
    simp only [DoubleWedge.lowerVal_eq_min, DoubleWedge.upperVal_eq_max]
    constructor
    · rintro (hhi | hlo)
      · rcases le_total (w.line₁.eval (q 0)) (w.line₂.eval (q 0)) with h | h
        · rw [max_eq_right h] at hhi; nlinarith
        · rw [max_eq_left h] at hhi; nlinarith
      · rcases le_total (w.line₁.eval (q 0)) (w.line₂.eval (q 0)) with h | h
        · rw [min_eq_left h] at hlo; nlinarith
        · rw [min_eq_right h] at hlo; nlinarith
    · intro hp
      rcases le_total (w.line₁.eval (q 0)) (w.line₂.eval (q 0)) with h | h
      · rw [min_eq_left h, max_eq_right h]
        by_contra hc; push Not at hc; nlinarith
      · rw [min_eq_right h, max_eq_left h]
        by_contra hc; push Not at hc; nlinarith
  rw [hbowtie_iff (shearToBowtie a d huncov) rfl]
  cases hk : d.kind
  · rw [hbowtie_iff d hk, hprod]
    have hpos : 0 < (d.line₁.slope - a) * (d.line₂.slope - a) := by
      rw [d.coversSlope_bowtie_iff hk] at huncov
      push Not at huncov
      have hnot := huncov a rfl
      rcases lt_or_gt_of_ne (sub_ne_zero.1 h1) with hlt1 | hgt1
      · have hlt2 : d.line₂.slope < a := by
          by_contra hge; push Not at hge
          have hmin : min d.line₁.slope d.line₂.slope ≤ a := (min_le_left _ _).trans hlt1.le
          have hmax : a ≤ max d.line₁.slope d.line₂.slope := hge.trans (le_max_right _ _)
          exact absurd hmax (not_le.2 (hnot hmin))
        nlinarith
      · have hgt2 : a < d.line₂.slope := by
          by_contra hle; push Not at hle
          have hmin : min d.line₁.slope d.line₂.slope ≤ a := (min_le_right _ _).trans hle
          have hmax : a ≤ max d.line₁.slope d.line₂.slope := hgt1.le.trans (le_max_left _ _)
          exact absurd hmax (not_le.2 (hnot hmin))
        nlinarith
    exact ⟨fun h ↦ nonpos_of_mul_nonpos_right h hpos,
      fun h ↦ mul_nonpos_of_nonneg_of_nonpos hpos.le h⟩
  · rw [hhour_iff d hk, hprod]
    have hneg : (d.line₁.slope - a) * (d.line₂.slope - a) < 0 := by
      rw [d.coversSlope_hourglass_iff hk] at huncov
      push Not at huncov
      obtain ⟨hlo, hhi⟩ := huncov.2 a rfl
      rcases le_total d.line₁.slope d.line₂.slope with hle | hle
      · rw [min_eq_left hle] at hlo; rw [max_eq_right hle] at hhi; nlinarith
      · rw [min_eq_right hle] at hlo; rw [max_eq_left hle] at hhi; nlinarith
    exact ⟨fun h ↦ nonpos_of_mul_nonneg_right h hneg,
      fun h ↦ mul_nonneg_of_nonpos_of_nonpos hneg.le h⟩

/-- Pull back a half-plane `A * u + B * v ≤ C` along `Φ_a(x, y) = (y - a * x, -x)`. -/
def pullbackHalfPlaneM {R : Type} (a : R) (h : HalfPlaneData R) : GeomM R (HalfPlaneData R) := do
  let aa ← gMul h.a a
  let naa ← gNeg aa
  let a' ← gSub naa h.b
  pure ⟨a', h.a, h.c⟩

private theorem mem_pullbackHalfPlane_iff (a : ℝ) (h : HalfPlaneData ℝ) (p : Pt) :
    p ∈ ((pullbackHalfPlaneM a h).eval realGeomOracle).toSet ↔ shearPt a p ∈ h.toSet := by
  simp only [pullbackHalfPlaneM, eval_bind, eval_gMul, eval_gNeg, eval_gSub, eval_pure,
    mem_halfPlaneData_toSet, shearPt, mkPt_zero, mkPt_one]
  constructor <;> intro hc <;> linarith

private def pullbackConvexM {R : Type} (a : R) :
    ConvexRegionData R → GeomM R (ConvexRegionData R)
  | [] => pure []
  | h :: hs => do
    let h' ← pullbackHalfPlaneM a h
    let hs' ← pullbackConvexM a hs
    pure (h' :: hs')

private def pullbackRegionM {R : Type} (a : R) :
    PlanarRegionData R → GeomM R (PlanarRegionData R)
  | [] => pure []
  | P :: Ps => do
    let _ ← gTick
    let P' ← pullbackConvexM a P
    let Ps' ← pullbackRegionM a Ps
    pure (P' :: Ps')

private theorem mem_pullbackConvex_iff (a : ℝ) (P : ConvexRegionData ℝ) (p : Pt) :
    p ∈ ((pullbackConvexM a P).eval realGeomOracle).toSet ↔ shearPt a p ∈ P.toSet := by
  induction P with
  | nil => simp [pullbackConvexM]
  | cons h hs ih =>
    simp only [pullbackConvexM, eval_bind, eval_pure, mem_convexRegionData_toSet, List.mem_cons,
      forall_eq_or_imp] at ih ⊢
    exact and_congr (mem_pullbackHalfPlane_iff a h p) ih

private theorem mem_pullbackRegion_iff (a : ℝ) (R : PlanarRegionData ℝ) (p : Pt) :
    p ∈ ((pullbackRegionM a R).eval realGeomOracle).toSet ↔ shearPt a p ∈ R.toSet := by
  induction R with
  | nil => simp [pullbackRegionM]
  | cons P Ps ih =>
    simp only [pullbackRegionM, eval_bind, eval_pure, mem_planarRegionData_toSet,
      List.mem_cons, exists_eq_or_imp] at ih ⊢
    exact or_congr (mem_pullbackConvex_iff a P p) ih

private theorem countQueries_pullbackConvexM (a : ℝ) (P : ConvexRegionData ℝ) :
    (pullbackConvexM a P).countQueries realGeomOracle = 3 * P.length := by
  induction P with
  | nil => rfl
  | cons h hs ih => simp [pullbackConvexM, pullbackHalfPlaneM, ih]; omega

private theorem countQueries_pullbackRegionM_le (a : ℝ) (R : PlanarRegionData ℝ)
    (hsize : ∀ P ∈ R, P.length ≤ 4) :
    (pullbackRegionM a R).countQueries realGeomOracle ≤ 13 * R.length := by
  induction R with
  | nil => simp [pullbackRegionM]
  | cons P Ps ih =>
    have hP := hsize P List.mem_cons_self
    have hPs := ih fun Q hQ ↦ hsize Q (List.mem_cons_of_mem P hQ)
    simp only [pullbackRegionM, countQueries_bind, countQueries_gTick,
      countQueries_pullbackConvexM, countQueries_pure, List.length_cons]
    omega

/-! ### Part 3: Full `O(n log n)` algorithm (`thm:algoSpecialCase`, Theorem 4.1) -/

private def shearListM {R : Type} (a : R) :
    List (DoubleWedgeData R) → GeomM R (List (DoubleWedgeData R))
  | [] => pure []
  | d :: ds => do
    let d' ← shearBowtieDataM a d
    let ds' ← shearListM a ds
    pure (d' :: ds')

private theorem countQueries_shearListM (a : ℝ) (D : List (DoubleWedgeData ℝ)) :
    (shearListM a D).countQueries realGeomOracle = 9 * D.length := by
  induction D with
  | nil => simp [shearListM]
  | cons d ds ih =>
    simp only [shearListM, countQueries_bind, countQueries_shearBowtieDataM, countQueries_pure,
      List.length_cons, ih]
    omega

private theorem eval_shearListM (a : ℝ) (D : List DoubleWedge)
    (huncov : ∀ d ∈ D, ¬d.CoversSlope (a : WithTop ℝ)) :
    ∃ B : List DoubleWedge,
      B.length = D.length ∧
      (∀ b ∈ B, b.kind = .bowtie) ∧
      (shearListM a (D.map DoubleWedge.toData)).eval realGeomOracle = B.map DoubleWedge.toData ∧
      (∀ p : Pt, (∀ d ∈ D, p ∈ d.toSet) ↔ (∀ b ∈ B, shearPt a p ∈ b.toSet)) := by
  induction D with
  | nil => exact ⟨[], rfl, fun _ h ↦ (by cases h), rfl, fun _ ↦ by simp⟩
  | cons d ds ih =>
    have hd : ¬d.CoversSlope (a : WithTop ℝ) := huncov d List.mem_cons_self
    obtain ⟨Bs, hlen, hbow, hev, hmem⟩ :=
      ih fun w hw ↦ huncov w (List.mem_cons_of_mem d hw)
    refine ⟨shearToBowtie a d hd :: Bs, by simp [hlen], ?_, ?_, ?_⟩
    · intro b hb
      rcases List.mem_cons.1 hb with rfl | hb'
      · rfl
      · exact hbow b hb'
    · simp only [List.map_cons, shearListM, eval_bind, eval_shearBowtieDataM a d hd, hev, eval_pure]
    · intro p
      simp only [List.mem_cons, forall_eq_or_imp]
      exact and_congr (mem_shearToBowtie_iff a d hd p) (hmem p)

/-- **Algorithm of Theorem 4.1 (`thm:algoSpecialCase`, `main.tex:404-417`)**:
finds an uncovered slope `a ∈ ℝ ∪ {∞}` in `O(n log n)` operations, shears to a pure bowtie
arrangement if `a` is finite, intersects the bowties via `bowtieIntersectionM` in `O(n log n)`,
and pulls the resulting `≤ 16 * n + 8` convex regions back to the original coordinates. -/
def algoSpecialCaseM {R : Type} (D : List (DoubleWedgeData R)) : GeomM R (PlanarRegionData R) := do
  let optSlope ← findUncoveredSlopeM D
  match optSlope with
  | none => pure []
  | some none => bowtieIntersectionM D
  | some (some a) => do
    let sheared ← shearListM a D
    let reg ← bowtieIntersectionM sheared
    pullbackRegionM a reg

/-- **Theorem 4.1 (`thm:algoSpecialCase`, `main.tex:404-407`)**:
If an arrangement `D` of `n` double-wedges does not cover all slopes in `ℝ ∪ {∞}`, then
`algoSpecialCaseM` computes the exact intersection `⋂ d ∈ D, d.toSet` in `O(n log n)` geometric
operations, outputting at most `16 * n + 8` convex regions (each with at most `4` half-planes). -/
theorem thm_algoSpecialCase (D : List DoubleWedge)
    (hnotAll : ∃ s : WithTop ℝ, ∀ d ∈ D, ¬d.CoversSlope s) :
    let out := (algoSpecialCaseM (D.map DoubleWedge.toData)).eval realGeomOracle
    out.toSet = (⋂ d ∈ D, d.toSet) ∧
    out.length ≤ 16 * D.length + 8 ∧
    (algoSpecialCaseM (D.map DoubleWedge.toData)).countQueries realGeomOracle ≤
      362 * (D.length * Nat.clog 2 D.length) + 560 * D.length + 265 := by
  have hfind := eval_findUncoveredSlopeM D
  have hqFind := countQueries_findUncoveredSlopeM_le D
  have hclog2 : 2 * D.length * Nat.clog 2 (2 * D.length) ≤
      2 * (D.length * Nat.clog 2 D.length) + 2 * D.length := by
    by_cases h0 : D.length = 0
    · simp [h0]
    · have hle : Nat.clog 2 (2 * D.length) ≤ Nat.clog 2 D.length + 1 := by
        have h1 : 1 ≤ D.length := Nat.pos_of_ne_zero h0
        have heq := Nat.clog_of_one_lt Nat.one_lt_two (by omega : 1 < 2 * D.length)
        have hdiv : (2 * D.length + 2 - 1) / 2 = D.length := by omega
        rw [heq, hdiv]
      calc 2 * D.length * Nat.clog 2 (2 * D.length)
          ≤ 2 * D.length * (Nat.clog 2 D.length + 1) := Nat.mul_le_mul_left _ hle
        _ = 2 * (D.length * Nat.clog 2 D.length) + 2 * D.length := by ring
  cases hres : (findUncoveredSlopeM (D.map DoubleWedge.toData)).eval realGeomOracle with
  | none =>
    rw [hres] at hfind
    obtain ⟨s, hs⟩ := hnotAll
    obtain ⟨d, hd, hcov⟩ := hfind s
    exact absurd hcov (hs d hd)
  | some opt =>
    cases opt with
    | none =>
      rw [hres] at hfind
      have hbow : ∀ d ∈ D, d.kind = .bowtie := by
        intro d hd
        cases hk : d.kind with
        | bowtie => rfl
        | hourglass =>
          exfalso
          exact hfind d hd ((d.coversSlope_hourglass_iff hk ⊤).2 (Or.inl rfl))
      obtain ⟨hset, hlen, -⟩ := eval_bowtieIntersectionM D hbow
      have hqBow := countQueries_bowtieIntersectionM_le D
      have hmap_eq : (fun x : DoubleWedge ↦ x.toData) = DoubleWedge.toData := rfl
      rw [hmap_eq] at hset hlen hqBow
      simp only [algoSpecialCaseM, eval_bind, countQueries_bind, hres]
      exact ⟨hset, hlen, by omega⟩
    | some a =>
      rw [hres] at hfind
      obtain ⟨B, hBlen, hBbow, hBshear, hBmem⟩ := eval_shearListM a D hfind.2
      obtain ⟨hBset, hBregLen, hBreg4⟩ := eval_bowtieIntersectionM B hBbow
      have hqShear := countQueries_shearListM a (D.map DoubleWedge.toData)
      have hqBow := countQueries_bowtieIntersectionM_le B
      have hmap_eq : (fun x : DoubleWedge ↦ x.toData) = DoubleWedge.toData := rfl
      rw [hmap_eq] at hBset hBregLen hBreg4 hqBow
      have hqPull := countQueries_pullbackRegionM_le a
        ((bowtieIntersectionM (B.map DoubleWedge.toData)).eval realGeomOracle) hBreg4
      have hPullLen : ∀ (R : PlanarRegionData ℝ),
          ((pullbackRegionM a R).eval realGeomOracle).length = R.length := by
        intro R
        induction R with
        | nil => rfl
        | cons P Ps ih => simp [pullbackRegionM, ih]
      simp only [algoSpecialCaseM, eval_bind, countQueries_bind, hres, hBshear]
      refine ⟨?_, ?_, ?_⟩
      · ext p
        rw [mem_pullbackRegion_iff, hBset]
        simp only [Set.mem_iInter]
        exact (hBmem p).symm
      · rw [hPullLen]; omega
      · rw [List.length_map] at hqShear
        rw [hBlen] at hqBow hBregLen
        omega

end Papers.arxiv_2604_23330

end
