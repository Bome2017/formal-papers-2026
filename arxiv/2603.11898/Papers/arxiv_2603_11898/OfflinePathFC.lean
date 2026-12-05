module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erwin Glazenburg, Frank Staals, "On
   strictly output sensitive color frequency reporting", arXiv:2603.11898,
   https://arxiv.org/abs/2603.11898, DOI: https://doi.org/10.46298/dmtcs.17715. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_11898.TwoDimDominance

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 6 Support: Streaming Working Space, Color Compression, and Top-Down Path Cascading

Provides the operational streaming primitives and top-down stride-4 path fractional cascading used
in both Section 6 offline theorems (`lem:dominanceOfflineSweep` for `d = 2` and the 2D 3-sided
offline theorem, `main.tex:910-998`):

* **`StreamRun` & `OfflineCorrect`**: explicitly tracks operational step count (`steps`) and peak
  live working memory (`peakSpace`) while streaming answers one query at a time (never buffering
  all `K` output entries simultaneously).
* **`compressColorsTimed`**: compresses the colors appearing in `P` to `Fin n'` with `n' ≤ n` in
  `O(n log n)` time and `O(n)` working space, ensuring `ColorAcc n' W` genuinely uses `O(n)`
  space even when `φ ≫ n`.
* **Top-down stride-4 path fractional cascading (`PathEntry`, `buildPathCatTimed`,
  `locatePathCat`, `stepUpPathCat`, `queryActivePath2D`)**: promotes indices `3, 7, 11, ...`
  (exact count `parent.size / 4`, zero `+ 1` blowup) from each parent catalog into its binary
  children so that:
  1. Moving to a sibling never rebuilds ancestors,
  2. Live catalog sizes along any active root-to-leaf path sum to `≤ 2 ∑ |A_u| ≤ 4 n`,
  3. Total catalog work across all nodes of a binary tree is `≤ 2 ∑ |A_u| = O(n s log_s n)`,
  4. A query does ONE binary search at the leaf catalog (`O(log n)`) and walks bottom-up to the
     root in `4` steps per edge (`O(log n + k log_s n)` total).

## Main definitions

* `StreamRun`, `OfflineCorrect`, `CompressedPointSet`, `compressColorsTimed`.
* `PathEntry`, `sampleEvery4`, `mergePathCat`, `buildPathCatTimed`, `locatePathCat`,
  `stepUpPathCat`, `PathFrame`, `queryActivePath2D`.

## Main results

* `compressColorsTimed_spec`, `buildPathCatTimed_spec`, `locatePathCat_spec`,
  `stepUpPathCat_spec`, `queryActivePath2D_spec`.
-/

public section

namespace Papers.arxiv_2603_11898

/-! ### Streaming Execution Model (`StreamRun`) and Color Compression -/

/-- Operational result of a streaming offline algorithm: records the mathematical stream trace
`trace` (emitted query-by-query, never buffered simultaneously), total step count `steps`, and
peak live working memory `peakSpace` (excluding the write-only output stream). -/
@[ext]
public structure StreamRun (β : Type*) where
  /-- Mathematical trace of streamed outputs. -/
  trace : β
  /-- Total operational time steps. -/
  steps : ℕ
  /-- Peak live working memory in words (excluding the write-only output stream). -/
  peakSpace : ℕ

/-- Correctness of a streamed offline answer trace `trace : List (ℕ × List (Fin φ × W))` against a
query list `Qs` (each tagged by its `0`-based index in `Qs`): every query index `i < Qs.length`
appears exactly once with a `CorrectReport` for `P` on `pred Qs[i]`. -/
public structure OfflineCorrect {d φ : ℕ} {α W γ : Type*} [AddCommMonoid W] [DecidableEq W]
    (P : PointSet d φ α W) (pred : γ → (Fin d → α) → Prop) [∀ q, DecidablePred (pred q)]
    (Qs : List γ) (trace : List (ℕ × List (Fin φ × W))) : Prop where
  /-- Exactly one streamed answer record per input query. -/
  length_eq : trace.length = Qs.length
  /-- Distinct query indices (no query answered twice). -/
  nodup_ids : (trace.map Prod.fst).Nodup
  /-- Every query `i` appears with a `CorrectReport` for `pred Qs[i]`. -/
  complete : ∀ i : Fin Qs.length,
    ∃ out, (i.val, out) ∈ trace ∧ CorrectReport P (pred Qs[i]) out

/-- Result of compressing the colors of a `PointSet d φ α W` into `Fin numColors` with
`numColors ≤ P.length`. -/
public structure CompressedPointSet (d φ : ℕ) (α W : Type*) where
  /-- Number of distinct colors actually occurring in `P` (`≤ P.length`). -/
  numColors : ℕ
  /-- Injective lookup table mapping each compressed color back to its original `Fin φ`. -/
  origColor : Array (Fin φ)
  /-- Compressed point set over `Fin numColors` (same coordinates and weights as `P`). -/
  points : PointSet d numColors α W

/-- Re-tag points from grouped color runs `groups` into compressed colors `Fin numColors`. -/
private def retagColorRuns {d φ : ℕ} {α W : Type*} (numColors : ℕ) :
    (idx : ℕ) → List (KeyRun (Fin φ) (ColoredPoint d φ α W)) →
      Timed (PointSet d numColors α W)
  | _, [] => ⟨[], 1⟩
  | idx, run :: rest =>
    let rRest := retagColorRuns numColors (idx + 1) rest
    if hlt : idx < numColors then
      let cNew : Fin numColors := ⟨idx, hlt⟩
      let tagged := run.items.map fun p ↦ ⟨p.coord, cNew, p.weight⟩
      ⟨tagged ++ rRest.val, run.items.length + rRest.steps + 1⟩
    else ⟨rRest.val, rRest.steps + 1⟩

/-- Compress the colors appearing in `P` to `Fin n'` with `n' ≤ P.length` in `O(n log n)` time and
`O(n)` working space. -/
public def compressColorsTimed {d φ : ℕ} {α W : Type*} (P : PointSet d φ α W) :
    Timed (CompressedPointSet d φ α W) :=
  let rSort := mergeSortTimed (fun p : ColoredPoint d φ α W ↦ p.color) P
  let rGrp := groupByKey (fun p : ColoredPoint d φ α W ↦ p.color) rSort.val
  let groups := rGrp.val
  let n' := groups.length
  let origColor := (groups.map KeyRun.key).toArray
  let rRetag := retagColorRuns n' 0 groups
  ⟨⟨n', origColor, rRetag.val⟩, rSort.steps + rGrp.steps + rRetag.steps + n' + 1⟩

/-- Map a compressed-color report back to original colors `Fin φ` in `out.length` steps. -/
public def decompressReport {φ n' : ℕ} {W : Type*} (origColor : Array (Fin φ))
    (out : List (Fin n' × W)) : Timed (List (Fin φ × W)) :=
  ⟨out.filterMap fun (c, w) ↦ (origColor[c.val]?).map fun c0 ↦ (c0, w), out.length + 1⟩

/-- Decompressing the empty report yields the empty report. -/
public theorem decompressReport_nil {φ n' : ℕ} {W : Type*} (origColor : Array (Fin φ)) :
    (decompressReport origColor ([] : List (Fin n' × W))).val = [] := by
  simp [decompressReport]

private lemma retagColorRuns_spec {d φ : ℕ} {α W : Type*} [AddCommMonoid W]
    (numColors : ℕ) :
    ∀ (idx : ℕ) (groups : List (KeyRun (Fin φ) (ColoredPoint d φ α W)))
      (hlen : idx + groups.length = numColors),
      groups.Pairwise (fun a b ↦ a.key < b.key) →
      (∀ run ∈ groups, ∀ p ∈ run.items, p.color = run.key) →
      let r := retagColorRuns numColors idx groups
      r.val.length = (flattenRuns groups).length ∧
        r.steps ≤ (flattenRuns groups).length + groups.length + 1 ∧
        ∀ (inQ : (Fin d → α) → Prop) [DecidablePred inQ],
          (∀ j : Fin groups.length,
            colorWeight r.val inQ ⟨idx + j.val, by have := j.isLt; omega⟩ =
              colorWeight (flattenRuns groups) inQ groups[j].key) ∧
          (∀ c : Fin numColors, c.val < idx → colorWeight r.val inQ c = 0) ∧
          (∀ c0 : Fin φ, (∀ run ∈ groups, run.key ≠ c0) →
            colorWeight (flattenRuns groups) inQ c0 = 0) := by
  intro idx groups
  induction groups generalizing idx with
  | nil =>
    intro _ _ _
    refine ⟨rfl, by simp [retagColorRuns], fun inQ _ ↦ ⟨fun j ↦ j.elim0, ?_, ?_⟩⟩
    · intro c _; simp [retagColorRuns, colorWeight_nil]
    · intro c0 _; simp [colorWeight_nil]
  | cons run rest ih =>
    intro hlen hpw hall
    have hlt : idx < numColors := by simp only [List.length_cons] at hlen; omega
    obtain ⟨ih_len, ih_st, ih_cw⟩ := ih (idx + 1) (by simp at hlen; omega)
      (List.pairwise_cons.mp hpw).2 (fun u hu ↦ hall u (List.mem_cons_of_mem run hu))
    have hcons_def : retagColorRuns numColors idx (run :: rest) =
        ⟨(run.items.map fun p ↦ ⟨p.coord, ⟨idx, hlt⟩, p.weight⟩) ++
          (retagColorRuns numColors (idx + 1) rest).val,
         run.items.length + (retagColorRuns numColors (idx + 1) rest).steps + 1⟩ := by
      simp [retagColorRuns, hlt]
    have hflat_cons : flattenRuns (run :: rest) = run.items ++ flattenRuns rest :=
      flattenRuns_cons run rest
    refine ⟨?_, ?_, ?_⟩
    · rw [hcons_def, hflat_cons, List.length_append, List.length_map, List.length_append, ih_len]
    · have hst := ih_st
      rw [hcons_def, hflat_cons, List.length_append, List.length_cons]
      dsimp only at hst ⊢; omega
    · intro inQ _
      obtain ⟨ih_match, ih_lt, ih_absent⟩ := ih_cw inQ
      have hcw_tag : ∀ c : Fin numColors,
          colorWeight (run.items.map fun p ↦ ⟨p.coord, ⟨idx, hlt⟩, p.weight⟩) inQ c =
            if c.val = idx then colorWeight run.items inQ run.key else 0 := by
        intro c
        have haux : ∀ L : List (ColoredPoint d φ α W),
            (∀ p ∈ L, p.color = run.key) →
            colorWeight (L.map fun p ↦
                (⟨p.coord, ⟨idx, hlt⟩, p.weight⟩ : ColoredPoint d numColors α W)) inQ c =
              if c.val = idx then colorWeight L inQ run.key else 0 := by
          intro L
          induction L with
          | nil => intro _; simp [colorWeight_nil]
          | cons p ps ihp =>
            intro hcol
            have hcons1 :
                ((⟨p.coord, ⟨idx, hlt⟩, p.weight⟩ : ColoredPoint d numColors α W) ::
                  ps.map fun u ↦
                    (⟨u.coord, ⟨idx, hlt⟩, u.weight⟩ : ColoredPoint d numColors α W)) =
                [(⟨p.coord, ⟨idx, hlt⟩, p.weight⟩ : ColoredPoint d numColors α W)] ++
                  ps.map fun u ↦
                    (⟨u.coord, ⟨idx, hlt⟩, u.weight⟩ : ColoredPoint d numColors α W) := rfl
            have hcons2 : p :: ps = [p] ++ ps := rfl
            rw [List.map_cons, hcons1, colorWeight_append, colorWeight_singleton,
              ihp (fun u hu ↦ hcol u (List.mem_cons_of_mem p hu))]
            have hp_col : p.color = run.key := hcol p List.mem_cons_self
            by_cases hc : c.val = idx
            · have hc_eq : (⟨idx, hlt⟩ : Fin numColors) = c := Fin.ext hc.symm
              rw [hcons2, colorWeight_append, colorWeight_singleton]
              simp [hc, hc_eq, hp_col]
            · have hc_ne : (⟨idx, hlt⟩ : Fin numColors) ≠ c :=
                fun h ↦ hc (congrArg Fin.val h).symm
              simp [hc, hc_ne]
        exact haux run.items (hall run List.mem_cons_self)
      have hcw_run_ne : ∀ c0 : Fin φ, run.key ≠ c0 → colorWeight run.items inQ c0 = 0 := by
        intro c0 hne
        have haux : ∀ L : List (ColoredPoint d φ α W),
            (∀ p ∈ L, p.color = run.key) → colorWeight L inQ c0 = 0 := by
          intro L
          induction L with
          | nil => intro _; simp [colorWeight_nil]
          | cons p ps ihp =>
            intro hcol
            have hcons2 : p :: ps = [p] ++ ps := rfl
            rw [hcons2, colorWeight_append, colorWeight_singleton,
              ihp (fun u hu ↦ hcol u (List.mem_cons_of_mem p hu))]
            have hp_col : p.color = run.key := hcol p List.mem_cons_self
            simp [hp_col, hne]
        exact haux run.items (hall run List.mem_cons_self)
      refine ⟨?_, ?_, ?_⟩
      · intro j
        rw [hcons_def, colorWeight_append, hflat_cons, colorWeight_append]
        rcases j with ⟨jv, hjv⟩
        cases jv with
        | zero =>
          have hget0 : (run :: rest)[(⟨0, hjv⟩ : Fin (run :: rest).length)] = run := rfl
          rw [hget0]
          simp only [add_zero]
          rw [hcw_tag ⟨idx, hlt⟩]
          simp only [↓reduceIte]
          have h1 : colorWeight (retagColorRuns numColors (idx + 1) rest).val inQ ⟨idx, hlt⟩ = 0 :=
            ih_lt ⟨idx, hlt⟩ (Nat.lt_succ_self idx)
          have h2 : colorWeight (flattenRuns rest) inQ run.key = 0 :=
            ih_absent run.key fun u hu ↦ ne_of_gt ((List.pairwise_cons.mp hpw).1 u hu)
          simp only [h1, h2, add_zero]
        | succ jv' =>
          have hjv' : jv' < rest.length := by simpa using hjv
          have hlen' : idx + (rest.length + 1) = numColors := by simpa using hlen
          have hgets : (run :: rest)[(⟨jv' + 1, hjv⟩ : Fin (run :: rest).length)] = rest[jv'] :=
            rfl
          rw [hgets]
          have hne_idx : ¬ idx + (jv' + 1) = idx := by omega
          rw [hcw_tag ⟨idx + (jv' + 1), by omega⟩]
          simp only [hne_idx, ↓reduceIte, zero_add]
          have hne_key : run.key ≠ rest[jv'].key :=
            ne_of_lt ((List.pairwise_cons.mp hpw).1 rest[jv'] (List.getElem_mem hjv'))
          rw [hcw_run_ne rest[jv'].key hne_key, zero_add]
          have hfin : (⟨idx + (jv' + 1), by omega⟩ : Fin numColors) =
              ⟨(idx + 1) + jv', by omega⟩ := Fin.ext (by dsimp only; omega)
          rw [hfin]
          exact ih_match ⟨jv', hjv'⟩
      · intro c hc
        rw [hcons_def, colorWeight_append, hcw_tag c]
        simp only [ne_of_lt hc, ↓reduceIte, zero_add]
        exact ih_lt c (by omega)
      · intro c0 hne
        rw [hflat_cons, colorWeight_append]
        rw [hcw_run_ne c0 (hne run List.mem_cons_self),
          ih_absent c0 (fun u hu ↦ hne u (List.mem_cons_of_mem run hu)), add_zero]

/-- Full specification of `compressColorsTimed` and `decompressReport`: compresses colors to
`Fin n'` with `n' ≤ P.length` in `O(n log n)` steps, preserving exact `colorWeight`,
`outputComplexity`, and `CorrectReport` for every query predicate `inQ`. -/
public theorem compressColorsTimed_spec {d φ : ℕ} {α W : Type*} [AddCommMonoid W] [DecidableEq W]
    (P : PointSet d φ α W) :
    let r := compressColorsTimed P
    let cp := r.val
    cp.numColors ≤ P.length ∧
      cp.origColor.size = cp.numColors ∧
      cp.points.length = P.length ∧
      r.steps ≤ 2 * P.length * Nat.clog 2 P.length + 7 * P.length + 7 ∧
      ∀ (inQ : (Fin d → α) → Prop) [DecidablePred inQ],
        outputComplexity cp.points inQ = outputComplexity P inQ ∧
        ∀ out : List (Fin cp.numColors × W),
          CorrectReport cp.points inQ out →
          CorrectReport P inQ (decompressReport cp.origColor out).val ∧
          (decompressReport cp.origColor out).steps = outputComplexity P inQ + 1 := by
  dsimp only [compressColorsTimed]
  have hsort := mergeSortTimed_spec (fun p : ColoredPoint d φ α W ↦ p.color) P
  set sorted := (mergeSortTimed (fun p : ColoredPoint d φ α W ↦ p.color) P).val
  obtain ⟨hflat, hpw, hall, hlen_g, hst_g⟩ :=
    groupByKey_spec (fun p : ColoredPoint d φ α W ↦ p.color) sorted hsort.2.1
  set groups := (groupByKey (fun p : ColoredPoint d φ α W ↦ p.color) sorted).val
  obtain ⟨hrt_len, hrt_st, hrt_cw⟩ :=
    retagColorRuns_spec groups.length 0 groups (zero_add _) hpw (fun run hr ↦ (hall run hr).2)
  have hflat_len : (flattenRuns groups).length = P.length := by
    rw [hflat]; exact hsort.1.length_eq
  have hsorted_len : sorted.length = P.length := hsort.1.length_eq
  have hn'_le : groups.length ≤ P.length := hsorted_len ▸ hlen_g
  refine ⟨hn'_le, by simp, by rw [hrt_len, hflat_len], ?_, ?_⟩
  · have hsort_st := hsort.2.2
    omega
  · intro inQ _
    obtain ⟨hmatch, _, habsent⟩ := hrt_cw inQ
    have hcw_P : ∀ c0 : Fin φ, colorWeight (flattenRuns groups) inQ c0 = colorWeight P inQ c0 :=
      fun c0 ↦ by rw [hflat]; exact colorWeight_perm hsort.1 inQ c0
    have horig_inj : ∀ i j : Fin groups.length, groups[i].key = groups[j].key → i = j := by
      intro i j hij
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · exact ne_of_lt ((List.pairwise_iff_getElem.mp hpw) i.val j.val i.isLt j.isLt hlt) hij
      · exact ne_of_gt ((List.pairwise_iff_getElem.mp hpw) j.val i.val j.isLt i.isLt hgt) hij
    -- Prove `CorrectReport` transfer first, then deduce `outputComplexity` equality via
    -- `CorrectReport.length_eq` on the canonical report.
    have hdecomp : ∀ out : List (Fin groups.length × W),
        CorrectReport (retagColorRuns groups.length 0 groups).val inQ out →
        CorrectReport P inQ
          (decompressReport (groups.map KeyRun.key).toArray out).val := by
      intro out hout
      have hmap_eq : (decompressReport (groups.map KeyRun.key).toArray out).val =
          out.map fun p ↦ (groups[p.1].key, p.2) := by
        unfold decompressReport
        clear hout
        induction out with
        | nil => rfl
        | cons a tl ih =>
          rcases a with ⟨c, w⟩
          have hlt_a : c.val < (groups.map KeyRun.key).toArray.size := by simp [c.isLt]
          dsimp only at ih ⊢
          rw [List.filterMap_cons, List.map_cons, Array.getElem?_eq_getElem hlt_a]
          simp only [Option.map_some, List.getElem_toArray, List.getElem_map, Fin.getElem_fin]
          exact congrArg _ ih
      rw [hmap_eq]
      refine ⟨?_, ?_, ?_⟩
      · have h1 : ((out.map fun p ↦ (groups[p.1].key, p.2)).map Prod.fst) =
            (out.map Prod.fst).map fun j : Fin groups.length ↦ groups[j].key := by
          simp [List.map_map, Function.comp_def]
        rw [h1]
        exact hout.nodup_colors.map fun i j hij ↦ horig_inj i j hij
      · intro c0 w hmem
        obtain ⟨⟨j, w'⟩, hm_out, heq⟩ := List.mem_map.mp hmem
        injection heq with hc0 hw
        subst hc0; subst hw
        obtain ⟨h1, h2⟩ := hout.sound j w' hm_out
        have hm := hmatch j
        simp only [zero_add, Fin.eta] at hm
        rw [hm, hcw_P] at h1
        exact ⟨h1, h2⟩
      · intro c0 hne
        have hmem_g : ∃ run ∈ groups, run.key = c0 := by
          by_contra hnot; push Not at hnot
          exact hne ((hcw_P c0).symm.trans (habsent c0 hnot))
        obtain ⟨run, hrun, hrk⟩ := hmem_g
        obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hrun
        let j : Fin groups.length := ⟨idx, hidx⟩
        have hjk : groups[j].key = c0 := hget.symm ▸ hrk
        have hm := hmatch j
        simp only [zero_add, Fin.eta] at hm
        have hcw_eq : colorWeight (retagColorRuns groups.length 0 groups).val inQ j =
            colorWeight P inQ c0 := by rw [hm, hjk, hcw_P]
        have hmem_out : (j, colorWeight (retagColorRuns groups.length 0 groups).val inQ j) ∈ out :=
          hout.complete j (hcw_eq.symm ▸ hne)
        exact List.mem_map.mpr ⟨(j, colorWeight (retagColorRuns groups.length 0 groups).val inQ j),
          hmem_out, Prod.ext hjk hcw_eq⟩
    -- Build a canonical `CorrectReport` for compressed points to deduce `outputComplexity`.
    let canonOut : List (Fin groups.length × W) :=
      ((List.finRange groups.length).filter fun j ↦
        decide (colorWeight (retagColorRuns groups.length 0 groups).val inQ j ≠ 0)).map
        fun j ↦ (j, colorWeight (retagColorRuns groups.length 0 groups).val inQ j)
    have hcanon : CorrectReport (retagColorRuns groups.length 0 groups).val inQ canonOut := by
      refine ⟨?_, ?_, ?_⟩
      · have h1 : canonOut.map Prod.fst = (List.finRange groups.length).filter fun j ↦
            decide (colorWeight (retagColorRuns groups.length 0 groups).val inQ j ≠ 0) := by
          simp [canonOut, List.map_map, Function.comp_def]
        rw [h1]; exact (List.nodup_finRange _).filter _
      · intro c w hmem
        obtain ⟨j, hj, heq⟩ := List.mem_map.mp hmem
        injection heq with hc hw; subst hc; subst hw
        exact ⟨rfl, of_decide_eq_true (List.mem_filter.mp hj).2⟩
      · intro c hne
        exact List.mem_map.mpr
          ⟨c, List.mem_filter.mpr ⟨List.mem_finRange c, decide_eq_true hne⟩, rfl⟩
    have hlen_decomp : ∀ out : List (Fin groups.length × W),
        (decompressReport (groups.map KeyRun.key).toArray out).val.length = out.length := by
      intro out
      unfold decompressReport
      induction out with
      | nil => rfl
      | cons a tl ih =>
        simp only [List.filterMap_cons, List.length_cons, Array.getElem?_eq_getElem
          (by simp [a.1.isLt] : a.1.val < (groups.map KeyRun.key).toArray.size),
          Option.map_some, ih]
    have hcomp_eq : outputComplexity (retagColorRuns groups.length 0 groups).val inQ =
        outputComplexity P inQ := by
      rw [← hcanon.length_eq, ← (hdecomp canonOut hcanon).length_eq, hlen_decomp]
    refine ⟨hcomp_eq, fun out hout ↦ ⟨hdecomp out hout, ?_⟩⟩
    simp only [decompressReport, hout.length_eq, hcomp_eq]

/-! ### Top-Down Stride-4 Path Fractional Cascading -/

/-- An entry in a top-down stride-4 cascaded path catalog. -/
public structure PathEntry (α : Type*) where
  /-- Sorted search key (`y`-coordinate). -/
  key : α
  /-- Exact 1D hive-graph predecessor entry in this node's own catalog for keys `≤ key`. -/
  origPred : Option ℕ
  /-- Index in the parent catalog of the rightmost promoted parent entry with `≤ key`
  (`none` if strictly before index `3` of the parent catalog). -/
  upBase : Option ℕ

/-- Extract indices `3, 7, 11, ..., 4j + 3 < arr.size` from a sorted `PathEntry` array in
`arr.size / 4 + 1` steps, producing an exact list of length `arr.size / 4`. -/
private def sampleEvery4Aux {α : Type*} (arr : Array (PathEntry α)) (j : ℕ) :
    Timed (List (α × ℕ)) :=
  if h : 4 * j + 3 < arr.size then
    let rest := sampleEvery4Aux arr (j + 1)
    ⟨(arr[4 * j + 3].key, 4 * j + 3) :: rest.val, rest.steps + 1⟩
  else ⟨[], 1⟩
termination_by arr.size - 4 * j
decreasing_by omega

/-- Promote every 4th entry (`3, 7, 11, ...`) of `parent`. -/
public def sampleEvery4 {α : Type*} (parent : Array (PathEntry α)) : Timed (List (α × ℕ)) :=
  sampleEvery4Aux parent 0

private lemma sampleEvery4Aux_spec {α : Type*} [LinearOrder α] (arr : Array (PathEntry α))
    (hpw : (arr.toList.map PathEntry.key).Pairwise (· < ·)) :
    ∀ (d j : ℕ), arr.size - 4 * j = d →
      let r := sampleEvery4Aux arr j
      r.val.length = (arr.size - 4 * j) / 4 ∧
        r.steps = (arr.size - 4 * j) / 4 + 1 ∧
        r.val.Pairwise (fun a b ↦ a.1 < b.1) ∧
        (∀ p ∈ r.val, ∃ (m : ℕ) (hm_lt : 4 * m + 3 < arr.size), j ≤ m ∧
          p = (arr[4 * m + 3].key, 4 * m + 3)) ∧
        (∀ m, j ≤ m → (h : 4 * m + 3 < arr.size) →
          (arr[4 * m + 3].key, 4 * m + 3) ∈ r.val) := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro j hd
    unfold sampleEvery4Aux
    by_cases h : 4 * j + 3 < arr.size
    · simp only [h, ↓reduceDIte]
      obtain ⟨hlen, hst, hpw_r, hmem_of, hmem_to⟩ :=
        ih (arr.size - 4 * (j + 1)) (by omega) (j + 1) rfl
      have hdiv : (arr.size - 4 * j) / 4 = (arr.size - 4 * (j + 1)) / 4 + 1 := by omega
      refine ⟨by simp [hlen, hdiv], by simp [hst, hdiv], ?_, ?_, ?_⟩
      · rw [List.pairwise_cons]
        refine ⟨fun p hp ↦ ?_, hpw_r⟩
        obtain ⟨m, hm_lt, hm, rfl⟩ := hmem_of p hp
        have hlt := (List.pairwise_iff_getElem.mp hpw) (4 * j + 3) (4 * m + 3)
          (by simp [h]) (by simp [hm_lt]) (by omega)
        simpa using hlt
      · intro p hp
        rcases List.mem_cons.mp hp with rfl | htl
        · exact ⟨j, h, le_rfl, rfl⟩
        · obtain ⟨m, hm_lt, hm, hpeq⟩ := hmem_of p htl
          exact ⟨m, hm_lt, by omega, hpeq⟩
      · intro m hm hm_lt
        rcases eq_or_lt_of_le hm with rfl | hgt
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hmem_to m (by omega) hm_lt)
    · simp only [h, ↓reduceDIte]
      have hdiv : (arr.size - 4 * j) / 4 = 0 := by omega
      refine ⟨by simp [hdiv], by simp [hdiv], List.Pairwise.nil, by simp, fun m hm hm_lt ↦ by omega⟩

/-- Linear-time merge of a node's sorted 1D catalog `orig` with promoted parent entries `prom`,
tracking running `lastOrig` and `lastUp` pointers. -/
public def mergePathCat {α : Type*} [LinearOrder α] :
    Option ℕ → Option ℕ → List (α × Option ℕ) → List (α × ℕ) → Timed (List (PathEntry α))
  | _, _, [], [] => ⟨[], 1⟩
  | _, lastUp, (k, e) :: orig, [] =>
    let r := mergePathCat e lastUp orig []
    ⟨⟨k, e, lastUp⟩ :: r.val, r.steps + 1⟩
  | lastOrig, _, [], (k, idx) :: prom =>
    let r := mergePathCat lastOrig (some idx) [] prom
    ⟨⟨k, lastOrig, some idx⟩ :: r.val, r.steps + 1⟩
  | lastOrig, lastUp, (k1, e1) :: orig, (k2, idx2) :: prom =>
    if k1 < k2 then
      let r := mergePathCat e1 lastUp orig ((k2, idx2) :: prom)
      ⟨⟨k1, e1, lastUp⟩ :: r.val, r.steps + 1⟩
    else if k2 < k1 then
      let r := mergePathCat lastOrig (some idx2) ((k1, e1) :: orig) prom
      ⟨⟨k2, lastOrig, some idx2⟩ :: r.val, r.steps + 1⟩
    else
      let r := mergePathCat e1 (some idx2) orig prom
      ⟨⟨k1, e1, some idx2⟩ :: r.val, r.steps + 1⟩

/-- Build a child `PathEntry` array from its own sorted catalog `orig` and parent `parent`. -/
public def buildPathCatTimed {α : Type*} [LinearOrder α]
    (orig : List (α × Option ℕ)) (parent : Array (PathEntry α)) : Timed (Array (PathEntry α)) :=
  let rSamp := sampleEvery4 parent
  let rMerge := mergePathCat none none orig rSamp.val
  ⟨rMerge.val.toArray, rSamp.steps + rMerge.steps⟩

private lemma getLast?_cons_elim {α β : Type*} (x : α) (l : List α) (d : β) (f : α → β) :
    (x :: l).getLast?.elim d f = l.getLast?.elim (f x) f := by
  cases l with
  | nil => rfl
  | cons a tl =>
    rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast (List.cons_ne_nil a tl)]
    rfl

private lemma mergePathCat_spec {α : Type*} [LinearOrder α] :
    ∀ (orig : List (α × Option ℕ)) (prom : List (α × ℕ))
      (lastOrig lastUp : Option ℕ),
      orig.Pairwise (fun a b ↦ a.1 < b.1) →
      prom.Pairwise (fun a b ↦ a.1 < b.1) →
      let r := mergePathCat lastOrig lastUp orig prom
      r.val.length ≤ orig.length + prom.length ∧
        r.steps ≤ orig.length + prom.length + 1 ∧
        (r.val.map PathEntry.key).Pairwise (· < ·) ∧
        (∀ x ∈ r.val, (∃ p ∈ orig, p.1 = x.key) ∨ (∃ p ∈ prom, p.1 = x.key)) ∧
        (∀ p ∈ orig, ∃ x ∈ r.val, x.key = p.1) ∧
        (∀ p ∈ prom, ∃ x ∈ r.val, x.key = p.1) ∧
        (∀ x ∈ r.val,
          x.origPred = ((orig.filter fun p ↦ decide (p.1 ≤ x.key)).getLast?.elim lastOrig
            Prod.snd) ∧
          x.upBase = ((prom.filter fun p ↦ decide (p.1 ≤ x.key)).getLast?.elim lastUp
            (some ∘ Prod.snd))) := by
  intro orig prom
  generalize hN : orig.length + prom.length = N
  induction N using Nat.strong_induction_on generalizing orig prom with
  | _ N ih =>
    intro lastOrig lastUp hpwO hpwP
    cases orig with
    | nil =>
      cases prom with
      | nil => simp [mergePathCat]
      | cons p2 prom' =>
        rcases p2 with ⟨k2, idx2⟩
        have hpwP' := List.pairwise_cons.mp hpwP
        obtain ⟨hlen, hst, hpwR, hsub, _, hcovP, hvals⟩ :=
          ih prom'.length (by simp at hN; omega) [] prom' (by simp) lastOrig (some idx2)
            List.Pairwise.nil hpwP'.2
        have hdef : mergePathCat lastOrig lastUp [] ((k2, idx2) :: prom') =
            ⟨⟨k2, lastOrig, some idx2⟩ :: (mergePathCat lastOrig (some idx2) [] prom').val,
              (mergePathCat lastOrig (some idx2) [] prom').steps + 1⟩ := by
          simp [mergePathCat]
        rw [hdef]
        refine ⟨by simp only [List.length_cons, List.length_nil] at *; omega,
          by simp only [List.length_cons, List.length_nil] at *; omega, ?_, ?_, by simp, ?_, ?_⟩
        · simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun k hk ↦ ?_, hpwR⟩
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
          rcases hsub x hx with ⟨_, hm, _⟩ | ⟨q, hq, hqk⟩
          · cases hm
          · exact hqk ▸ hpwP'.1 q hq
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · exact Or.inr ⟨(k2, idx2), List.mem_cons_self, rfl⟩
          · rcases hsub x htl with ⟨_, hm, _⟩ | ⟨q, hq, hqk⟩
            · cases hm
            · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqk⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | htl
          · exact ⟨⟨k2, lastOrig, some idx2⟩, List.mem_cons_self, rfl⟩
          · obtain ⟨x, hx, hxk⟩ := hcovP p htl
            exact ⟨x, List.mem_cons_of_mem _ hx, hxk⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · have hnil : (prom'.filter fun p ↦ decide (p.1 ≤ k2)) = [] := by
              rw [List.filter_eq_nil_iff]; intro p hp
              simp [not_le.mpr (hpwP'.1 p hp)]
            simp [hnil]
          · obtain ⟨ho, hu⟩ := hvals x htl
            have hx_gt : k2 < x.key := by
              rcases hsub x htl with ⟨_, hm, _⟩ | ⟨q, hq, hqk⟩
              · cases hm
              · exact hqk ▸ hpwP'.1 q hq
            refine ⟨ho, ?_⟩
            rw [hu, List.filter_cons, decide_eq_true (le_of_lt hx_gt)]
            simp only [↓reduceIte]
            exact (getLast?_cons_elim (k2, idx2) _ lastUp (some ∘ Prod.snd)).symm
    | cons p1 orig' =>
      rcases p1 with ⟨k1, e1⟩
      have hpwO' := List.pairwise_cons.mp hpwO
      cases prom with
      | nil =>
        obtain ⟨hlen, hst, hpwR, hsub, hcovO, _, hvals⟩ :=
          ih orig'.length (by simp at hN; omega) orig' [] (by simp) e1 lastUp hpwO'.2
            List.Pairwise.nil
        have hdef : mergePathCat lastOrig lastUp ((k1, e1) :: orig') [] =
            ⟨⟨k1, e1, lastUp⟩ :: (mergePathCat e1 lastUp orig' []).val,
              (mergePathCat e1 lastUp orig' []).steps + 1⟩ := by
          simp [mergePathCat]
        rw [hdef]
        refine ⟨by simp only [List.length_cons, List.length_nil] at *; omega,
          by simp only [List.length_cons, List.length_nil] at *; omega, ?_, ?_, ?_, by simp, ?_⟩
        · simp only [List.map_cons, List.pairwise_cons]
          refine ⟨fun k hk ↦ ?_, hpwR⟩
          obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
          rcases hsub x hx with ⟨q, hq, hqk⟩ | ⟨_, hm, _⟩
          · exact hqk ▸ hpwO'.1 q hq
          · cases hm
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · exact Or.inl ⟨(k1, e1), List.mem_cons_self, rfl⟩
          · rcases hsub x htl with ⟨q, hq, hqk⟩ | ⟨_, hm, _⟩
            · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, hqk⟩
            · cases hm
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | htl
          · exact ⟨⟨k1, e1, lastUp⟩, List.mem_cons_self, rfl⟩
          · obtain ⟨x, hx, hxk⟩ := hcovO p htl
            exact ⟨x, List.mem_cons_of_mem _ hx, hxk⟩
        · intro x hx
          rcases List.mem_cons.mp hx with rfl | htl
          · have hnil : (orig'.filter fun p ↦ decide (p.1 ≤ k1)) = [] := by
              rw [List.filter_eq_nil_iff]; intro p hp
              simp [not_le.mpr (hpwO'.1 p hp)]
            simp [hnil]
          · obtain ⟨ho, hu⟩ := hvals x htl
            have hx_gt : k1 < x.key := by
              rcases hsub x htl with ⟨q, hq, hqk⟩ | ⟨_, hm, _⟩
              · exact hqk ▸ hpwO'.1 q hq
              · cases hm
            refine ⟨?_, hu⟩
            rw [ho, List.filter_cons, decide_eq_true (le_of_lt hx_gt)]
            simp only [↓reduceIte]
            exact (getLast?_cons_elim (k1, e1) _ lastOrig Prod.snd).symm
      | cons p2 prom' =>
        rcases p2 with ⟨k2, idx2⟩
        have hpwP' := List.pairwise_cons.mp hpwP
        by_cases hlt12 : k1 < k2
        · obtain ⟨hlen, hst, hpwR, hsub, hcovO, hcovP, hvals⟩ :=
            ih (orig'.length + (prom'.length + 1)) (by simp at hN; omega)
              orig' ((k2, idx2) :: prom') (by simp) e1 lastUp hpwO'.2 hpwP
          have hdef : mergePathCat lastOrig lastUp ((k1, e1) :: orig') ((k2, idx2) :: prom') =
              ⟨⟨k1, e1, lastUp⟩ :: (mergePathCat e1 lastUp orig' ((k2, idx2) :: prom')).val,
                (mergePathCat e1 lastUp orig' ((k2, idx2) :: prom')).steps + 1⟩ := by
            simp [mergePathCat, hlt12]
          rw [hdef]
          refine ⟨by simp only [List.length_cons] at *; omega,
            by simp only [List.length_cons] at *; omega, ?_, ?_, ?_, ?_, ?_⟩
          · rw [List.map_cons, List.pairwise_cons]
            refine ⟨fun k hk ↦ ?_, hpwR⟩
            obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
            rcases hsub x hx with ⟨q, hq, hqk⟩ | ⟨q, hq, hqk⟩
            · exact hqk ▸ hpwO'.1 q hq
            · rcases List.mem_cons.mp hq with rfl | hqt
              · exact hqk ▸ hlt12
              · exact hqk ▸ lt_trans hlt12 (hpwP'.1 q hqt)
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | htl
            · exact Or.inl ⟨(k1, e1), List.mem_cons_self, rfl⟩
            · rcases hsub x htl with ⟨q, hq, hqk⟩ | ⟨q, hq, hqk⟩
              · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, hqk⟩
              · exact Or.inr ⟨q, hq, hqk⟩
          · intro p hp
            rcases List.mem_cons.mp hp with rfl | htl
            · exact ⟨⟨k1, e1, lastUp⟩, List.mem_cons_self, rfl⟩
            · obtain ⟨x, hx, hxk⟩ := hcovO p htl
              exact ⟨x, List.mem_cons_of_mem _ hx, hxk⟩
          · intro p hp
            obtain ⟨x, hx, hxk⟩ := hcovP p hp
            exact ⟨x, List.mem_cons_of_mem _ hx, hxk⟩
          · intro x hx
            rcases List.mem_cons.mp hx with rfl | htl
            · have hnilO : (orig'.filter fun p ↦ decide (p.1 ≤ k1)) = [] := by
                rw [List.filter_eq_nil_iff]; intro p hp; simp [not_le.mpr (hpwO'.1 p hp)]
              have hnilP : (((k2, idx2) :: prom').filter fun p ↦ decide (p.1 ≤ k1)) = [] := by
                rw [List.filter_eq_nil_iff]; intro p hp
                rcases List.mem_cons.mp hp with rfl | hqt
                · simp [not_le.mpr hlt12]
                · simp [not_le.mpr (lt_trans hlt12 (hpwP'.1 p hqt))]
              simp [hnilO, hnilP]
            · obtain ⟨ho, hu⟩ := hvals x htl
              have hx_gt : k1 < x.key := by
                rcases hsub x htl with ⟨q, hq, hqk⟩ | ⟨q, hq, hqk⟩
                · exact hqk ▸ hpwO'.1 q hq
                · rcases List.mem_cons.mp hq with rfl | hqt
                  · exact hqk ▸ hlt12
                  · exact hqk ▸ lt_trans hlt12 (hpwP'.1 q hqt)
              refine ⟨?_, hu⟩
              rw [ho, List.filter_cons, decide_eq_true (le_of_lt hx_gt)]
              simp only [↓reduceIte]
              exact (getLast?_cons_elim (k1, e1) _ lastOrig Prod.snd).symm
        · by_cases hlt21 : k2 < k1
          · obtain ⟨hlen, hst, hpwR, hsub, hcovO, hcovP, hvals⟩ :=
              ih ((orig'.length + 1) + prom'.length) (by simp at hN; omega)
                ((k1, e1) :: orig') prom' (by simp) lastOrig (some idx2) hpwO hpwP'.2
            have hdef : mergePathCat lastOrig lastUp ((k1, e1) :: orig') ((k2, idx2) :: prom') =
                ⟨⟨k2, lastOrig, some idx2⟩ ::
                    (mergePathCat lastOrig (some idx2) ((k1, e1) :: orig') prom').val,
                  (mergePathCat lastOrig (some idx2) ((k1, e1) :: orig') prom').steps + 1⟩ := by
              simp [mergePathCat, hlt12, hlt21]
            rw [hdef]
            refine ⟨by simp only [List.length_cons] at *; omega,
              by simp only [List.length_cons] at *; omega, ?_, ?_, ?_, ?_, ?_⟩
            · rw [List.map_cons, List.pairwise_cons]
              refine ⟨fun k hk ↦ ?_, hpwR⟩
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
              rcases hsub x hx with ⟨q, hq, hqk⟩ | ⟨q, hq, hqk⟩
              · rcases List.mem_cons.mp hq with rfl | hqt
                · exact hqk ▸ hlt21
                · exact hqk ▸ lt_trans hlt21 (hpwO'.1 q hqt)
              · exact hqk ▸ hpwP'.1 q hq
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | htl
              · exact Or.inr ⟨(k2, idx2), List.mem_cons_self, rfl⟩
              · rcases hsub x htl with ⟨q, hq, hqk⟩ | ⟨q, hq, hqk⟩
                · exact Or.inl ⟨q, hq, hqk⟩
                · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqk⟩
            · intro p hp
              obtain ⟨x, hx, hxk⟩ := hcovO p hp
              exact ⟨x, List.mem_cons_of_mem _ hx, hxk⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | htl
              · exact ⟨⟨k2, lastOrig, some idx2⟩, List.mem_cons_self, rfl⟩
              · obtain ⟨x, hx, hxk⟩ := hcovP p htl
                exact ⟨x, List.mem_cons_of_mem _ hx, hxk⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | htl
              · have hnilP : (prom'.filter fun p ↦ decide (p.1 ≤ k2)) = [] := by
                  rw [List.filter_eq_nil_iff]; intro p hp; simp [not_le.mpr (hpwP'.1 p hp)]
                have hnilO : (((k1, e1) :: orig').filter fun p ↦ decide (p.1 ≤ k2)) = [] := by
                  rw [List.filter_eq_nil_iff]; intro p hp
                  rcases List.mem_cons.mp hp with rfl | hqt
                  · simp [not_le.mpr hlt21]
                  · simp [not_le.mpr (lt_trans hlt21 (hpwO'.1 p hqt))]
                simp [hnilO, hnilP]
              · obtain ⟨ho, hu⟩ := hvals x htl
                have hx_gt : k2 < x.key := by
                  rcases hsub x htl with ⟨q, hq, hqk⟩ | ⟨q, hq, hqk⟩
                  · rcases List.mem_cons.mp hq with rfl | hqt
                    · exact hqk ▸ hlt21
                    · exact hqk ▸ lt_trans hlt21 (hpwO'.1 q hqt)
                  · exact hqk ▸ hpwP'.1 q hq
                refine ⟨ho, ?_⟩
                rw [hu, List.filter_cons, decide_eq_true (le_of_lt hx_gt)]
                simp only [↓reduceIte]
                exact (getLast?_cons_elim (k2, idx2) _ lastUp (some ∘ Prod.snd)).symm
          · have heq : k1 = k2 := le_antisymm (le_of_not_gt hlt21) (le_of_not_gt hlt12)
            subst heq
            obtain ⟨hlen, hst, hpwR, hsub, hcovO, hcovP, hvals⟩ :=
              ih (orig'.length + prom'.length) (by simp at hN; omega)
                orig' prom' rfl e1 (some idx2) hpwO'.2 hpwP'.2
            have hdef : mergePathCat lastOrig lastUp ((k1, e1) :: orig') ((k1, idx2) :: prom') =
                ⟨⟨k1, e1, some idx2⟩ :: (mergePathCat e1 (some idx2) orig' prom').val,
                  (mergePathCat e1 (some idx2) orig' prom').steps + 1⟩ := by
              simp [mergePathCat]
            rw [hdef]
            refine ⟨by simp only [List.length_cons] at *; omega,
              by simp only [List.length_cons] at *; omega, ?_, ?_, ?_, ?_, ?_⟩
            · rw [List.map_cons, List.pairwise_cons]
              refine ⟨fun k hk ↦ ?_, hpwR⟩
              obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hk
              rcases hsub x hx with ⟨q, hq, hqk⟩ | ⟨q, hq, hqk⟩
              · exact hqk ▸ hpwO'.1 q hq
              · exact hqk ▸ hpwP'.1 q hq
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | htl
              · exact Or.inl ⟨(k1, e1), List.mem_cons_self, rfl⟩
              · rcases hsub x htl with ⟨q, hq, hqk⟩ | ⟨q, hq, hqk⟩
                · exact Or.inl ⟨q, List.mem_cons_of_mem _ hq, hqk⟩
                · exact Or.inr ⟨q, List.mem_cons_of_mem _ hq, hqk⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | htl
              · exact ⟨⟨k1, e1, some idx2⟩, List.mem_cons_self, rfl⟩
              · obtain ⟨x, hx, hxk⟩ := hcovO p htl
                exact ⟨x, List.mem_cons_of_mem _ hx, hxk⟩
            · intro p hp
              rcases List.mem_cons.mp hp with rfl | htl
              · exact ⟨⟨k1, e1, some idx2⟩, List.mem_cons_self, rfl⟩
              · obtain ⟨x, hx, hxk⟩ := hcovP p htl
                exact ⟨x, List.mem_cons_of_mem _ hx, hxk⟩
            · intro x hx
              rcases List.mem_cons.mp hx with rfl | htl
              · have hnilO : (orig'.filter fun p ↦ decide (p.1 ≤ k1)) = [] := by
                  rw [List.filter_eq_nil_iff]; intro p hp; simp [not_le.mpr (hpwO'.1 p hp)]
                have hnilP : (prom'.filter fun p ↦ decide (p.1 ≤ k1)) = [] := by
                  rw [List.filter_eq_nil_iff]; intro p hp; simp [not_le.mpr (hpwP'.1 p hp)]
                simp [hnilO, hnilP]
              · obtain ⟨ho, hu⟩ := hvals x htl
                have hx_gt : k1 < x.key := by
                  rcases hsub x htl with ⟨q, hq, hqk⟩ | ⟨q, hq, hqk⟩
                  · exact hqk ▸ hpwO'.1 q hq
                  · exact hqk ▸ hpwP'.1 q hq
                refine ⟨?_, ?_⟩
                · rw [ho, List.filter_cons, decide_eq_true (le_of_lt hx_gt)]
                  simp only [↓reduceIte]
                  exact (getLast?_cons_elim (k1, e1) _ lastOrig Prod.snd).symm
                · rw [hu, List.filter_cons, decide_eq_true (le_of_lt hx_gt)]
                  simp only [↓reduceIte]
                  exact (getLast?_cons_elim (k1, idx2) _ lastUp (some ∘ Prod.snd)).symm

/-- Exact predecessor index invariant for a sorted `PathEntry` array. -/
public def IsPathPred {α : Type*} [LinearOrder α] (arr : Array (PathEntry α)) (qy : α) :
    Option ℕ → Prop
  | none => ∀ i : Fin arr.size, qy < arr[i].key
  | some p => ∃ hp : p < arr.size,
      arr[p].key ≤ qy ∧ ∀ j : Fin arr.size, p < j.val → qy < arr[j].key

/-- Binary search locating the exact predecessor index of `qy` in a sorted `PathEntry` array in
`≤ Nat.clog 2 (arr.size + 1) + 1` steps. -/
private def locatePathCatAux {α : Type*} [LinearOrder α] (arr : Array (PathEntry α)) (qy : α)
    (lo hi : ℕ) : Timed ℕ :=
  if _h : lo < hi then
    let mid := lo + (hi - lo) / 2
    let goRight : Bool :=
      match arr[mid]? with
      | some e => decide (e.key ≤ qy)
      | none => false
    if goRight then
      let r := locatePathCatAux arr qy (mid + 1) hi
      ⟨r.val, r.steps + 1⟩
    else
      let r := locatePathCatAux arr qy lo mid
      ⟨r.val, r.steps + 1⟩
  else ⟨lo, 1⟩
termination_by hi - lo
decreasing_by
  all_goals simp_wf; omega

/-- Locate the exact predecessor index of `qy` in a sorted `PathEntry` array. -/
public def locatePathCat {α : Type*} [LinearOrder α] (arr : Array (PathEntry α)) (qy : α) :
    Timed (Option ℕ) :=
  let r := locatePathCatAux arr qy 0 arr.size
  ⟨if r.val = 0 then none else some (r.val - 1), r.steps⟩

private lemma clog_half_le {d : ℕ} (hd : 1 ≤ d) :
    Nat.clog 2 (d / 2 + 1) + 1 ≤ Nat.clog 2 (d + 1) := by
  have h1 : 1 ≤ Nat.clog 2 (d + 1) := by
    have h2 := Nat.clog_mono_right 2 (show 2 ≤ d + 1 by omega)
    have h2eq : Nat.clog 2 2 = 1 := by decide
    omega
  have hpow : d + 1 ≤ 2 ^ Nat.clog 2 (d + 1) := Nat.le_pow_clog (b := 2) (by decide) (d + 1)
  have hpow' : 2 ^ Nat.clog 2 (d + 1) = 2 * 2 ^ (Nat.clog 2 (d + 1) - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel h1, pow_succ']
  have hc := (Nat.clog_le_iff_le_pow (by decide)).mpr
    (show d / 2 + 1 ≤ 2 ^ (Nat.clog 2 (d + 1) - 1) by omega)
  omega

/-- Full specification of `locatePathCat`: returns `IsPathPred arr qy` in at most
`Nat.clog 2 (arr.size + 1) + 1` steps. -/
public theorem locatePathCat_spec {α : Type*} [LinearOrder α] (arr : Array (PathEntry α))
    (hpw : (arr.toList.map PathEntry.key).Pairwise (· < ·)) (qy : α) :
    IsPathPred arr qy (locatePathCat arr qy).val ∧
      (locatePathCat arr qy).steps ≤ Nat.clog 2 (arr.size + 1) + 1 := by
  have hmono : ∀ i j : Fin arr.size, i.val ≤ j.val → arr[i].key ≤ arr[j].key := by
    intro i j hij
    rcases eq_or_lt_of_le hij with heq | hlt
    · have : i = j := Fin.ext heq; subst this; exact le_rfl
    · have h := (List.pairwise_iff_getElem.mp hpw) i.val j.val
        (by simp [i.isLt]) (by simp [j.isLt]) hlt
      exact le_of_lt (by simpa using h)
  have haux : ∀ (d lo hi : ℕ), hi - lo = d → lo ≤ hi → hi ≤ arr.size →
      (∀ i : Fin arr.size, i.val < lo → arr[i].key ≤ qy) →
      (∀ i : Fin arr.size, hi ≤ i.val → qy < arr[i].key) →
      let r := locatePathCatAux arr qy lo hi
      lo ≤ r.val ∧ r.val ≤ hi ∧
        (∀ i : Fin arr.size, i.val < r.val → arr[i].key ≤ qy) ∧
        (∀ i : Fin arr.size, r.val ≤ i.val → qy < arr[i].key) ∧
        r.steps ≤ Nat.clog 2 (d + 1) + 1 := by
    intro d
    induction d using Nat.strong_induction_on with
    | _ d ih =>
      intro lo hi hd hlo hhi hL hR
      unfold locatePathCatAux
      by_cases hlt : lo < hi
      · simp only [hlt, ↓reduceDIte]
        set mid := lo + (hi - lo) / 2
        have hmid_lt : mid < arr.size := by omega
        have hget : arr[mid]? = some arr[mid] := Array.getElem?_eq_getElem hmid_lt
        rw [hget]; dsimp only
        by_cases hle : arr[mid].key ≤ qy
        · simp only [decide_eq_true hle, ↓reduceIte]
          have hL' : ∀ i : Fin arr.size, i.val < mid + 1 → arr[i].key ≤ qy := fun i hi' ↦
            le_trans (hmono i ⟨mid, hmid_lt⟩ (by dsimp only; omega)) hle
          obtain ⟨rlo, rhi, rL, rR, rst⟩ :=
            ih (hi - (mid + 1)) (by omega) (mid + 1) hi rfl (by omega) hhi hL' hR
          have hclog : Nat.clog 2 (hi - (mid + 1) + 1) + 1 ≤ Nat.clog 2 (d + 1) :=
            le_trans (Nat.add_le_add_right (Nat.clog_mono_right 2 (by omega)) 1)
              (clog_half_le (by omega))
          exact ⟨by omega, rhi, rL, rR, by omega⟩
        · simp only [decide_eq_false hle, Bool.false_eq_true, ↓reduceIte]
          have hR' : ∀ i : Fin arr.size, mid ≤ i.val → qy < arr[i].key := fun i hi' ↦
            lt_of_lt_of_le (lt_of_not_ge hle) (hmono ⟨mid, hmid_lt⟩ i hi')
          obtain ⟨rlo, rhi, rL, rR, rst⟩ :=
            ih (mid - lo) (by omega) lo mid rfl (by omega) (by omega) hL hR'
          have hclog : Nat.clog 2 (mid - lo + 1) + 1 ≤ Nat.clog 2 (d + 1) := by
            have : mid - lo = d / 2 := by omega
            rw [this]; exact clog_half_le (by omega)
          exact ⟨rlo, by omega, rL, rR, by omega⟩
      · simp only [hlt, ↓reduceDIte]
        have heq : lo = hi := by omega
        subst heq
        exact ⟨le_rfl, le_rfl, hL, hR, by omega⟩
  obtain ⟨rlo, rhi, rL, rR, rst⟩ :=
    haux arr.size 0 arr.size (Nat.sub_zero _) (Nat.zero_le _) le_rfl
      (fun _ h ↦ by omega) (fun i h ↦ by have := i.isLt; omega)
  dsimp only [locatePathCat]
  split_ifs with h0
  · exact ⟨fun i ↦ rR i (by omega), rst⟩
  · refine ⟨⟨by omega,
      rL ⟨(locatePathCatAux arr qy 0 arr.size).val - 1, by omega⟩ (by dsimp only; omega),
      fun j hj ↦ rR j (by omega)⟩, rst⟩

/-- Constant-time (`≤ 4` steps) upward stride-4 bridge scan in `parent` from `upBase`. -/
public def scanUp3 {α : Type*} [LinearOrder α] (parent : Array (PathEntry α)) (qy : α) :
    Option ℕ → Option ℕ
  | none =>
    if h2 : 2 < parent.size then
      if parent[2].key ≤ qy then some 2
      else if parent[1].key ≤ qy then some 1
      else if parent[0].key ≤ qy then some 0
      else none
    else if h1 : 1 < parent.size then
      if parent[1].key ≤ qy then some 1
      else if parent[0].key ≤ qy then some 0
      else none
    else if h0 : 0 < parent.size then
      if parent[0].key ≤ qy then some 0 else none
    else none
  | some j =>
    if h3 : j + 3 < parent.size then
      if parent[j + 3].key ≤ qy then some (j + 3)
      else if parent[j + 2].key ≤ qy then some (j + 2)
      else if parent[j + 1].key ≤ qy then some (j + 1)
      else some j
    else if h2 : j + 2 < parent.size then
      if parent[j + 2].key ≤ qy then some (j + 2)
      else if parent[j + 1].key ≤ qy then some (j + 1)
      else some j
    else if h1 : j + 1 < parent.size then
      if parent[j + 1].key ≤ qy then some (j + 1)
      else some j
    else some j

/-- Step one edge UPWARD from child catalog `child` at predecessor position `pos` to parent
catalog `parent` in `4` steps. -/
public def stepUpPathCat {α : Type*} [LinearOrder α] (child parent : Array (PathEntry α))
    (pos : Option ℕ) (qy : α) : Timed (Option ℕ) :=
  let upBase := match pos with
    | none => none
    | some p => (child[p]?).bind PathEntry.upBase
  ⟨scanUp3 parent qy upBase, 4⟩

/-- Full specification of `buildPathCatTimed` + `stepUpPathCat`:
1. `child.size ≤ orig.length + parent.size / 4` (zero `+ 1` blowup!),
2. Build time `≤ orig.length + 2 * (parent.size / 4) + 2`,
3. `child` is strictly sorted by `.key`,
4. At any `IsPathPred child qy pos`:
   - `origPred` equals the exact 1D catalog predecessor
     `((orig.filter (·.1 ≤ qy)).getLast?).bind Prod.snd`,
   - `(stepUpPathCat child parent pos qy).val` satisfies `IsPathPred parent qy` in `4` steps! -/
public theorem buildPathCatTimed_spec {α : Type*} [LinearOrder α]
    (orig : List (α × Option ℕ)) (parent : Array (PathEntry α))
    (hpwO : orig.Pairwise (fun a b ↦ a.1 < b.1))
    (hpwP : (parent.toList.map PathEntry.key).Pairwise (· < ·)) :
    let r := buildPathCatTimed orig parent
    let child := r.val
    child.size ≤ orig.length + parent.size / 4 ∧
      r.steps ≤ orig.length + 2 * (parent.size / 4) + 2 ∧
      (child.toList.map PathEntry.key).Pairwise (· < ·) ∧
      ∀ (qy : α) (pos : Option ℕ), IsPathPred child qy pos →
        ((pos.bind fun p ↦ child[p]?).bind PathEntry.origPred) =
          ((orig.filter fun e ↦ decide (e.1 ≤ qy)).getLast?.bind Prod.snd) ∧
        IsPathPred parent qy (stepUpPathCat child parent pos qy).val ∧
        (stepUpPathCat child parent pos qy).steps = 4 := by
  dsimp only [buildPathCatTimed]
  obtain ⟨hs_len, hs_st, hs_pw, hs_of, hs_to⟩ :=
    sampleEvery4Aux_spec parent hpwP parent.size 0 (Nat.sub_zero _)
  simp only [Nat.mul_zero, Nat.sub_zero] at hs_len hs_st
  set prom := (sampleEvery4 parent).val
  obtain ⟨hm_len, hm_st, hm_pw, hm_sub, hm_covO, hm_covP, hm_vals⟩ :=
    mergePathCat_spec orig prom none none hpwO hs_pw
  set childL := (mergePathCat none none orig prom).val
  set child := childL.toArray
  have hP_mono : ∀ i j : Fin parent.size, i.val ≤ j.val → parent[i].key ≤ parent[j].key := by
    intro i j hij
    rcases eq_or_lt_of_le hij with heq | hlt
    · have : i = j := Fin.ext heq; subst this; exact le_rfl
    · have h := (List.pairwise_iff_getElem.mp hpwP) i.val j.val
        (by simp [i.isLt]) (by simp [j.isLt]) hlt
      exact le_of_lt (by simpa using h)
  have hC_mono : ∀ i j : Fin child.size, i.val ≤ j.val → child[i].key ≤ child[j].key := by
    intro i j hij
    rcases eq_or_lt_of_le hij with heq | hlt
    · have : i = j := Fin.ext heq; subst this; exact le_rfl
    · have hi : i.val < childL.length := by simpa [child] using i.isLt
      have hj : j.val < childL.length := by simpa [child] using j.isLt
      have h := (List.pairwise_iff_getElem.mp hm_pw) i.val j.val
        (by simp [hi]) (by simp [hj]) hlt
      exact le_of_lt (by simpa [child] using h)
  have hsz_le : child.size ≤ orig.length + parent.size / 4 := by
    have h1 : child.size = childL.length := by simp [child]
    have h2 : prom.length = parent.size / 4 := hs_len
    dsimp only [childL] at h1 hm_len
    omega
  have hst_le : (sampleEvery4 parent).steps + (mergePathCat none none orig prom).steps ≤
      orig.length + 2 * (parent.size / 4) + 2 := by
    have h2 : prom.length = parent.size / 4 := hs_len
    dsimp only [sampleEvery4] at hs_st ⊢
    omega
  refine ⟨hsz_le, hst_le, by simpa [child] using hm_pw, ?_⟩
  intro qy pos hpos
  -- Any element `p ∈ orig` (or `prom`) with `p.1 ≤ qy` also has `p.1 ≤ child[pos].key`.
  have hfilter_eq : ∀ {β : Type} (l : List (α × β))
      (hcov : ∀ p ∈ l, ∃ x ∈ childL, x.key = p.1),
      match pos with
      | none => (l.filter fun p ↦ decide (p.1 ≤ qy)) = []
      | some p => ∀ (hp : p < child.size),
          (l.filter fun e ↦ decide (e.1 ≤ child[p].key)) =
            (l.filter fun e ↦ decide (e.1 ≤ qy)) := by
    intro β l hcov
    cases pos with
    | none =>
      rw [List.filter_eq_nil_iff]
      intro e he
      obtain ⟨x, hx, hxk⟩ := hcov e he
      obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hx
      have hi' : i < child.size := by simpa [child] using hi
      have hlt := hpos ⟨i, hi'⟩
      have hxeq : child[(⟨i, hi'⟩ : Fin child.size)] = x := by simpa [child] using hget
      rw [hxeq, hxk] at hlt
      simp [not_le.mpr hlt]
    | some p =>
      intro hp
      obtain ⟨_, hp_le, hp_gt⟩ := hpos
      apply List.filter_congr
      intro e he
      apply decide_eq_decide.mpr
      constructor
      · exact fun h ↦ le_trans h hp_le
      · intro he_qy
        obtain ⟨x, hx, hxk⟩ := hcov e he
        obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp hx
        have hi' : i < child.size := by simpa [child] using hi
        have hxeq : child[(⟨i, hi'⟩ : Fin child.size)] = x := by simpa [child] using hget
        by_contra hnot
        have hi_gt : p < i := by
          by_contra hle_i
          have := hC_mono ⟨i, hi'⟩ ⟨p, hp⟩ (not_lt.mp hle_i)
          rw [hxeq, hxk] at this
          exact hnot this
        have hlt := hp_gt ⟨i, hi'⟩ hi_gt
        rw [hxeq, hxk] at hlt
        exact not_lt_of_ge he_qy hlt
  -- Prove Part 1 (`origPred`) and extract `upBase` characterization!
  have horig_ok : ((pos.bind fun p ↦ child[p]?).bind PathEntry.origPred) =
      ((orig.filter fun e ↦ decide (e.1 ≤ qy)).getLast?.bind Prod.snd) := by
    have hfO := hfilter_eq orig hm_covO
    cases pos with
    | none => simp [hfO]
    | some p =>
      obtain ⟨hp, _, _⟩ := hpos
      have hget : child[p]? = some child[p] := Array.getElem?_eq_getElem hp
      have hx_mem : child[p] ∈ childL := by simp [child]
      have hval := (hm_vals child[p] hx_mem).1
      rw [hfO hp] at hval
      simp only [Option.bind_some, hget, hval]
      cases (orig.filter fun e ↦ decide (e.1 ≤ qy)).getLast? <;> rfl
  -- Prove Part 2 (`IsPathPred parent qy (scanUp3 parent qy upBase)`):
  have hup_spec :
      let upBase := match pos with
        | none => none
        | some p => (child[p]?).bind PathEntry.upBase
      upBase = (prom.filter fun e ↦ decide (e.1 ≤ qy)).getLast?.map Prod.snd := by
    have hfP := hfilter_eq prom hm_covP
    cases pos with
    | none => simp [hfP]
    | some p =>
      obtain ⟨hp, _, _⟩ := hpos
      have hget : child[p]? = some child[p] := Array.getElem?_eq_getElem hp
      have hx_mem : child[p] ∈ childL := by simp [child]
      have hval := (hm_vals child[p] hx_mem).2
      rw [hfP hp] at hval
      simp only [hget, Option.bind_some, hval]
      cases (prom.filter fun e ↦ decide (e.1 ≤ qy)).getLast? <;> rfl
  refine ⟨horig_ok, ?_, rfl⟩
  dsimp only [stepUpPathCat]
  set upBase := match pos with
    | none => none
    | some p => (child[p]?).bind PathEntry.upBase
  have hup_eq : upBase = (prom.filter fun e ↦ decide (e.1 ≤ qy)).getLast?.map Prod.snd := hup_spec
  cases hup : upBase with
  | none =>
    -- No promoted `4m + 3` has `key ≤ qy`, so `qy < parent[3].key` whenever `3 < parent.size`.
    have hgt3 : ∀ i : Fin parent.size, 3 ≤ i.val → qy < parent[i].key := by
      intro i hi3
      have h3lt : 3 < parent.size := lt_of_le_of_lt hi3 i.isLt
      have h3mem : (parent[3].key, 3) ∈ prom := hs_to 0 (Nat.zero_le 0) h3lt
      have h3gt : qy < parent[3].key := by
        by_contra hle; push Not at hle
        have hmem_f : (parent[3].key, 3) ∈ prom.filter fun e ↦ decide (e.1 ≤ qy) :=
          List.mem_filter.mpr ⟨h3mem, decide_eq_true hle⟩
        have hne : (prom.filter fun e ↦ decide (e.1 ≤ qy)) ≠ [] := List.ne_nil_of_mem hmem_f
        rw [hup] at hup_eq
        cases hlast : (prom.filter fun e ↦ decide (e.1 ≤ qy)).getLast? with
        | none => exact hne (List.getLast?_eq_none_iff.mp hlast)
        | some z => rw [hlast] at hup_eq; simp at hup_eq
      exact lt_of_lt_of_le h3gt (hP_mono ⟨3, h3lt⟩ i hi3)
    dsimp only [scanUp3]
    split_ifs with h2 h2le h1le h0le h1 h1le' h0le' h0 h0le''
    · exact ⟨h2, h2le, fun j hj ↦ hgt3 j (by omega)⟩
    · exact ⟨by omega, h1le, fun j hj ↦ by
        by_cases hj2 : j.val = 2
        · have : j = ⟨2, h2⟩ := Fin.ext hj2; subst this; exact lt_of_not_ge h2le
        · exact hgt3 j (by omega)⟩
    · exact ⟨by omega, h0le, fun j hj ↦ by
        by_cases hj1 : j.val = 1
        · have h1lt : 1 < parent.size := by omega
          have : j = ⟨1, h1lt⟩ := Fin.ext hj1; subst this; exact lt_of_not_ge h1le
        · by_cases hj2 : j.val = 2
          · have : j = ⟨2, h2⟩ := Fin.ext hj2; subst this; exact lt_of_not_ge h2le
          · exact hgt3 j (by omega)⟩
    · intro j
      rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ 3 ≤ j.val by omega) with h | h | h | h
      · exact (Fin.ext h : j = ⟨0, by omega⟩) ▸ lt_of_not_ge h0le
      · exact (Fin.ext h : j = ⟨1, by omega⟩) ▸ lt_of_not_ge h1le
      · exact (Fin.ext h : j = ⟨2, h2⟩) ▸ lt_of_not_ge h2le
      · exact hgt3 j h
    · exact ⟨h1, h1le', fun j hj ↦ by have := j.isLt; omega⟩
    · exact ⟨by omega, h0le', fun j hj ↦ by
        have hjeq : j = ⟨1, h1⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
        rw [hjeq]; exact lt_of_not_ge h1le'⟩
    · intro j
      rcases (show j.val = 0 ∨ j.val = 1 by have := j.isLt; omega) with h | h
      · exact (Fin.ext h : j = ⟨0, by omega⟩) ▸ lt_of_not_ge h0le'
      · exact (Fin.ext h : j = ⟨1, h1⟩) ▸ lt_of_not_ge h1le'
    · exact ⟨h0, h0le'', fun j hj ↦ by have := j.isLt; omega⟩
    · intro j
      have hjeq : j = ⟨0, h0⟩ := Fin.ext (by dsimp only; have := j.isLt; omega)
      rw [hjeq]; exact lt_of_not_ge h0le''
    · intro j; have := j.isLt; omega
  | some j =>
    rw [hup] at hup_eq
    cases hlast : (prom.filter fun e ↦ decide (e.1 ≤ qy)).getLast? with
    | none => rw [hlast] at hup_eq; simp at hup_eq
    | some z =>
      rw [hlast] at hup_eq
      simp only [Option.map_some, Option.some.injEq] at hup_eq
      have hz_mem := List.mem_filter.mp (List.mem_of_getLast? hlast)
      obtain ⟨m, hm_lt, _, hz_eq⟩ := hs_of z hz_mem.1
      have hj_eq : j = 4 * m + 3 := hup_eq.trans (congrArg Prod.snd hz_eq)
      subst hj_eq
      have hj_le : parent[4 * m + 3].key ≤ qy := by
        have := of_decide_eq_true hz_mem.2; rw [hz_eq] at this; exact this
      -- Every index `i ≥ 4 * m + 7` has `qy < parent[i].key`!
      have hgt4 : ∀ i : Fin parent.size, 4 * m + 3 + 4 ≤ i.val → qy < parent[i].key := by
        intro i hi4
        have h4lt : 4 * (m + 1) + 3 < parent.size := by omega
        have h4mem : (parent[4 * (m + 1) + 3].key, 4 * (m + 1) + 3) ∈ prom :=
          hs_to (m + 1) (Nat.zero_le _) h4lt
        have h4gt : qy < parent[4 * (m + 1) + 3].key := by
          by_contra hle; push Not at hle
          have hmf : (parent[4 * (m + 1) + 3].key, 4 * (m + 1) + 3) ∈
              prom.filter fun e ↦ decide (e.1 ≤ qy) :=
            List.mem_filter.mpr ⟨h4mem, decide_eq_true hle⟩
          have hle_last := pairwise_le_of_getLast _ _ (hs_pw.filter _) hlast _ hmf
          have hlt_strict := (List.pairwise_iff_getElem.mp hpwP) (4 * m + 3) (4 * (m + 1) + 3)
            (by simp [hm_lt]) (by simp [h4lt]) (by omega)
          rw [hz_eq] at hle_last
          exact not_lt_of_ge hle_last (by simpa using hlt_strict)
        exact lt_of_lt_of_le h4gt (hP_mono ⟨4 * (m + 1) + 3, h4lt⟩ i (by omega))
      dsimp only [scanUp3]
      split_ifs with h3 h3le h2le h1le h2 h2le' h1le' h1 h1le''
      · exact ⟨h3, h3le, fun u hu ↦ hgt4 u (by omega)⟩
      · exact ⟨by omega, h2le, fun u hu ↦ by
          by_cases hu3 : u.val = 4 * m + 3 + 3
          · exact (Fin.ext hu3 : u = ⟨4 * m + 3 + 3, h3⟩) ▸ lt_of_not_ge h3le
          · exact hgt4 u (by omega)⟩
      · exact ⟨by omega, h1le, fun u hu ↦ by
          by_cases hu2 : u.val = 4 * m + 3 + 2
          · exact (Fin.ext hu2 : u = ⟨4 * m + 3 + 2, by omega⟩) ▸ lt_of_not_ge h2le
          · by_cases hu3 : u.val = 4 * m + 3 + 3
            · exact (Fin.ext hu3 : u = ⟨4 * m + 3 + 3, h3⟩) ▸ lt_of_not_ge h3le
            · exact hgt4 u (by omega)⟩
      · exact ⟨hm_lt, hj_le, fun u hu ↦ by
          rcases (show u.val = 4 * m + 3 + 1 ∨ u.val = 4 * m + 3 + 2 ∨
              u.val = 4 * m + 3 + 3 ∨ 4 * m + 3 + 4 ≤ u.val by omega) with h | h | h | h
          · exact (Fin.ext h : u = ⟨4 * m + 3 + 1, by omega⟩) ▸ lt_of_not_ge h1le
          · exact (Fin.ext h : u = ⟨4 * m + 3 + 2, by omega⟩) ▸ lt_of_not_ge h2le
          · exact (Fin.ext h : u = ⟨4 * m + 3 + 3, h3⟩) ▸ lt_of_not_ge h3le
          · exact hgt4 u h⟩
      · exact ⟨h2, h2le', fun u hu ↦ by have := u.isLt; omega⟩
      · exact ⟨by omega, h1le', fun u hu ↦ by
          have hueq : u = ⟨4 * m + 3 + 2, h2⟩ := Fin.ext (by dsimp only; have := u.isLt; omega)
          rw [hueq]; exact lt_of_not_ge h2le'⟩
      · exact ⟨hm_lt, hj_le, fun u hu ↦ by
          rcases (show u.val = 4 * m + 3 + 1 ∨ u.val = 4 * m + 3 + 2 by have := u.isLt; omega) with
            h | h
          · exact (Fin.ext h : u = ⟨4 * m + 3 + 1, by omega⟩) ▸ lt_of_not_ge h1le'
          · exact (Fin.ext h : u = ⟨4 * m + 3 + 2, h2⟩) ▸ lt_of_not_ge h2le'⟩
      · exact ⟨h1, h1le'', fun u hu ↦ by have := u.isLt; omega⟩
      · exact ⟨hm_lt, hj_le, fun u hu ↦ by
          have hueq : u = ⟨4 * m + 3 + 1, h1⟩ := Fin.ext (by dsimp only; have := u.isLt; omega)
          rw [hueq]; exact lt_of_not_ge h1le''⟩
      · exact ⟨hm_lt, hj_le, fun u hu ↦ by have := u.isLt; omega⟩

/-! ### Active Bottom-Up Path Frame Stack and Query Walk -/

/-- One frame on the active root-to-leaf path during a 2D offline sweep: holds the top-down
stride-4 cascaded catalog `cat` and an optional 1D hive-graph structure `dsY`. -/
public structure PathFrame (φ : ℕ) (α W : Type*) where
  /-- Cascaded catalog array at this node. -/
  cat : Array (PathEntry α)
  /-- Optional 1D hive-graph structure (`some dsY` at `.strip` and `.xLeaf` nodes). -/
  dsY : Option (OneDimDominanceDS φ α W)

/-- Live space used by a single `PathFrame`. -/
@[expose] public def PathFrame.size {φ : ℕ} {α W : Type*} (f : PathFrame φ α W) : ℕ :=
  f.cat.size + (match f.dsY with | none => 0 | some ds => ds.size) + 1

/-- Expansion formula for `PathFrame.size`. -/
public theorem PathFrame.size_eq_add {φ : ℕ} {α W : Type*} (f : PathFrame φ α W) :
    f.size = f.cat.size + (match f.dsY with | none => 0 | some ds => ds.size) + 1 := rfl

/-- Walk a bottom-up `PathFrame` stack from leaf to root starting at exact predecessor position
`pos` in the head frame, querying each `some dsY` in `O(k_f + 1)` time and stepping upward in `4`
steps per edge. -/
public def walkPathStack {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W] [DecidableEq W]
    (qy : α) : List (PathFrame φ α W) → Option ℕ → ColorAcc φ W → Timed (ColorAcc φ W)
  | [], _, acc => ⟨acc, 1⟩
  | [f], pos, acc =>
    match f.dsY with
    | none => ⟨acc, 1⟩
    | some ds =>
      let entry := (pos.bind fun p ↦ f.cat[p]?).bind PathEntry.origPred
      let r1 := ds.queryFromEntry entry qy
      let rAcc := acc.addList r1.val
      ⟨rAcc.val, r1.steps + rAcc.steps + 1⟩
  | f :: fPar :: rest, pos, acc =>
    let rHere : Timed (ColorAcc φ W) :=
      match f.dsY with
      | none => ⟨acc, 1⟩
      | some ds =>
        let entry := (pos.bind fun p ↦ f.cat[p]?).bind PathEntry.origPred
        let r1 := ds.queryFromEntry entry qy
        let rAcc := acc.addList r1.val
        ⟨rAcc.val, r1.steps + rAcc.steps + 1⟩
    let rUp := stepUpPathCat f.cat fPar.cat pos qy
    let rRec := walkPathStack qy (fPar :: rest) rUp.val rHere.val
    ⟨rRec.val, rHere.steps + rUp.steps + rRec.steps + 1⟩

/-- Query an active bottom-up `PathFrame` stack at `qy`: ONE binary search at the leaf catalog
followed by `walkPathStack`. -/
public def queryActivePath2D {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (stack : List (PathFrame φ α W)) (qy : α) (acc : ColorAcc φ W) :
    Timed (ColorAcc φ W) :=
  match stack with
  | [] => ⟨acc, 1⟩
  | f :: rest =>
    let rLoc := locatePathCat f.cat qy
    let rWalk := walkPathStack qy (f :: rest) rLoc.val acc
    ⟨rWalk.val, rLoc.steps + rWalk.steps⟩

/-- Validity invariant for a bottom-up `PathFrame` stack representing a list of disjoint 1D point
sets `ptsList` (one per frame: `[]` at `.router` frames, `L'_i` at `.strip` frames, `pts` at
`.xLeaf`), built via `buildPathCatTimed` from root to leaf. -/
@[expose] public def PathStackValid {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] :
    List (PathFrame φ α W) → List (PointSet 1 φ α W) → Prop
  | [], [] => True
  | [f], [P] =>
    (f.cat.toList.map PathEntry.key).Pairwise (· < ·) ∧
    match f.dsY with
    | none => P = []
    | some ds =>
      ∀ qy pos, IsPathPred f.cat qy pos →
        let entry := (pos.bind fun p ↦ f.cat[p]?).bind PathEntry.origPred
        CorrectReport P (fun x ↦ x 0 ≤ qy) (ds.queryFromEntry entry qy).val ∧
        (ds.queryFromEntry entry qy).steps = outputComplexity P (fun x ↦ x 0 ≤ qy) + 1
  | f :: fPar :: rest, P :: PPar :: restP =>
    (f.cat.toList.map PathEntry.key).Pairwise (· < ·) ∧
    (∀ qy pos, IsPathPred f.cat qy pos →
      IsPathPred fPar.cat qy (stepUpPathCat f.cat fPar.cat pos qy).val ∧
      match f.dsY with
      | none => P = []
      | some ds =>
        let entry := (pos.bind fun p ↦ f.cat[p]?).bind PathEntry.origPred
        CorrectReport P (fun x ↦ x 0 ≤ qy) (ds.queryFromEntry entry qy).val ∧
        (ds.queryFromEntry entry qy).steps = outputComplexity P (fun x ↦ x 0 ≤ qy) + 1) ∧
    PathStackValid (fPar :: rest) (PPar :: restP)
  | _, _ => False

/-- Count of frames in a stack that carry a 1D structure (`some dsY`). -/
@[expose] public def activeDsCount {φ : ℕ} {α W : Type*} : List (PathFrame φ α W) → ℕ
  | [] => 0
  | f :: rest => (if f.dsY.isSome then 1 else 0) + activeDsCount rest

/-- Active DS count of the empty stack is `0`. -/
@[simp] public theorem activeDsCount_nil {φ : ℕ} {α W : Type*} :
    activeDsCount ([] : List (PathFrame φ α W)) = 0 := rfl

/-- Active DS count of `f :: rest`. -/
@[simp] public theorem activeDsCount_cons {φ : ℕ} {α W : Type*} (f : PathFrame φ α W)
    (rest : List (PathFrame φ α W)) :
    activeDsCount (f :: rest) = (if f.dsY.isSome then 1 else 0) + activeDsCount rest := rfl

/-- Full specification of `queryActivePath2D`: adds the exact combined 1D color weights of
`ptsList.flatten` on `(-∞, qy]` into `acc` in
`≤ Nat.clog 2 (head.cat.size + 1) + 7 * stack.length + 2 * activeDsCount stack * k + 3` steps! -/
public theorem queryActivePath2D_spec {φ : ℕ} {α W : Type*} [LinearOrder α] [AddCommMonoid W]
    [DecidableEq W] (hzero : ∀ a b : W, a + b = 0 → a = 0 ∧ b = 0)
    (stack : List (PathFrame φ α W)) (ptsList : List (PointSet 1 φ α W))
    (hval : PathStackValid stack ptsList) (qy : α) (acc : ColorAcc φ W) (hacc : acc.Valid) :
    let res := queryActivePath2D stack qy acc
    let k := outputComplexity ptsList.flatten (fun x ↦ x 0 ≤ qy)
    let headSz := (stack.head?.map fun f ↦ f.cat.size).getD 0
    res.val.Valid ∧
      (∀ c : Fin φ, res.val.totals c =
        acc.totals c + colorWeight ptsList.flatten (fun x ↦ x 0 ≤ qy) c) ∧
      res.steps ≤ Nat.clog 2 (headSz + 1) + 7 * stack.length + 2 * activeDsCount stack * k + 3 := by
  -- First prove the walk lemma from any `IsPathPred` position `pos`.
  have hwalk : ∀ (st : List (PathFrame φ α W)) (ps : List (PointSet 1 φ α W)),
      PathStackValid st ps →
      ∀ (pos : Option ℕ) (a : ColorAcc φ W), a.Valid →
        (∀ f rest, st = f :: rest → IsPathPred f.cat qy pos) →
        let r := walkPathStack qy st pos a
        let k := outputComplexity ps.flatten (fun x ↦ x 0 ≤ qy)
        r.val.Valid ∧
        (∀ c : Fin φ, r.val.totals c = a.totals c + colorWeight ps.flatten (fun x ↦ x 0 ≤ qy) c) ∧
        r.steps ≤ 7 * st.length + 2 * activeDsCount st * k + 2 := by
    intro st
    induction st with
    | nil =>
      intro ps hv pos a ha _
      cases ps with
      | nil => exact ⟨ha, fun c ↦ by simp [walkPathStack, colorWeight_nil], by simp [walkPathStack]⟩
      | cons _ _ => exact False.elim hv
    | cons f rest ih =>
      intro ps hv pos a ha hpos
      cases rest with
      | nil =>
        cases ps with
        | nil => exact False.elim hv
        | cons P restP =>
          cases restP with
          | cons _ _ => exact False.elim hv
          | nil =>
            obtain ⟨_, hds⟩ := hv
            have hp : IsPathPred f.cat qy pos := hpos f [] rfl
            simp only [walkPathStack, List.flatten_cons, List.flatten_nil, List.append_nil,
              List.length_singleton, activeDsCount]
            cases hfd : f.dsY with
            | none =>
              rw [hfd] at hds; subst hds
              exact ⟨ha, fun c ↦ by simp [colorWeight_nil], by simp⟩
            | some ds =>
              rw [hfd] at hds
              obtain ⟨hcorr, hst1⟩ := hds qy pos hp
              obtain ⟨hv', htot', hadd_st⟩ := ColorAcc.addList_spec hzero ha
                (ds.queryFromEntry ((pos.bind fun p ↦ f.cat[p]?).bind PathEntry.origPred) qy).val
              refine ⟨hv', fun c ↦ by rw [htot' c, hcorr.sum_filter_eq c], ?_⟩
              dsimp only
              rw [hst1, hadd_st, hcorr.length_eq]
              simp only [Option.isSome_some, ↓reduceIte, add_zero]
              omega
      | cons fPar rest2 =>
        cases ps with
        | nil => exact False.elim hv
        | cons P restP =>
          cases restP with
          | nil => exact False.elim hv
          | cons PPar restP2 =>
            obtain ⟨_, hstep, hval_rest⟩ := hv
            have hp : IsPathPred f.cat qy pos := hpos f (fPar :: rest2) rfl
            obtain ⟨hup_pred, hds⟩ := hstep qy pos hp
            have hflat : (P :: PPar :: restP2).flatten = P ++ (PPar :: restP2).flatten := rfl
            have hk_le_all : outputComplexity (PPar :: restP2).flatten (fun x ↦ x 0 ≤ qy) ≤
                outputComplexity (P :: PPar :: restP2).flatten (fun x ↦ x 0 ≤ qy) := by
              apply outputComplexity_le_of_colorWeight_imp
              intro c hc h0
              rw [hflat, colorWeight_append] at h0
              exact hc (hzero _ _ h0).2
            have hkP_le_all : outputComplexity P (fun x ↦ x 0 ≤ qy) ≤
                outputComplexity (P :: PPar :: restP2).flatten (fun x ↦ x 0 ≤ qy) := by
              apply outputComplexity_le_of_colorWeight_imp
              intro c hc h0
              rw [hflat, colorWeight_append] at h0
              exact hc (hzero _ _ h0).1
            -- Evaluate step at `f`, then apply `ih` on `fPar :: rest2`!
            have hhere :
                let rHere : Timed (ColorAcc φ W) := match f.dsY with
                  | none => ⟨a, 1⟩
                  | some ds =>
                    let entry := (pos.bind fun p ↦ f.cat[p]?).bind PathEntry.origPred
                    let r1 := ds.queryFromEntry entry qy
                    let rAcc := a.addList r1.val
                    ⟨rAcc.val, r1.steps + rAcc.steps + 1⟩
                rHere.val.Valid ∧
                (∀ c, rHere.val.totals c = a.totals c + colorWeight P (fun x ↦ x 0 ≤ qy) c) ∧
                rHere.steps ≤ 2 +
                  2 * (if f.dsY.isSome then 1 else 0) *
                    outputComplexity (P :: PPar :: restP2).flatten (fun x ↦ x 0 ≤ qy) := by
              cases hfd : f.dsY with
              | none =>
                rw [hfd] at hds; subst hds
                exact ⟨ha, fun c ↦ by simp [colorWeight_nil], by simp⟩
              | some ds =>
                rw [hfd] at hds
                obtain ⟨hcorr, hst1⟩ := hds
                obtain ⟨hv', htot', hadd_st⟩ := ColorAcc.addList_spec hzero ha
                  (ds.queryFromEntry ((pos.bind fun p ↦ f.cat[p]?).bind PathEntry.origPred) qy).val
                refine ⟨hv', fun c ↦ by rw [htot' c, hcorr.sum_filter_eq c], ?_⟩
                dsimp only
                rw [hst1, hadd_st, hcorr.length_eq]
                simp only [Option.isSome_some, ↓reduceIte, mul_one]
                omega
            obtain ⟨hv1, htot1, hst1⟩ := hhere
            set rHere : Timed (ColorAcc φ W) := match f.dsY with
              | none => ⟨a, 1⟩
              | some ds =>
                let entry := (pos.bind fun p ↦ f.cat[p]?).bind PathEntry.origPred
                let r1 := ds.queryFromEntry entry qy
                let rAcc := a.addList r1.val
                ⟨rAcc.val, r1.steps + rAcc.steps + 1⟩
            obtain ⟨hv2, htot2, hst2⟩ :=
              ih (PPar :: restP2) hval_rest (stepUpPathCat f.cat fPar.cat pos qy).val rHere.val
                hv1 (fun f' r' heq ↦ by injection heq with h1 _; subst h1; exact hup_pred)
            refine ⟨hv2, fun c ↦ ?_, ?_⟩
            · simp only [walkPathStack]
              rw [htot2 c, htot1 c, hflat, colorWeight_append, add_assoc]
            · change rHere.steps + (stepUpPathCat f.cat fPar.cat pos qy).steps +
                (walkPathStack qy (fPar :: rest2)
                  (stepUpPathCat f.cat fPar.cat pos qy).val rHere.val).steps + 1 ≤
                7 * (f :: fPar :: rest2).length +
                2 * activeDsCount (f :: fPar :: rest2) *
                  outputComplexity (P :: PPar :: restP2).flatten (fun x ↦ x 0 ≤ qy) + 2
              have hup_st : (stepUpPathCat f.cat fPar.cat pos qy).steps = 4 := rfl
              have hlen_c : (f :: fPar :: rest2).length = (fPar :: rest2).length + 1 := rfl
              have hads_c : activeDsCount (f :: fPar :: rest2) =
                  (if f.dsY.isSome then 1 else 0) + activeDsCount (fPar :: rest2) := rfl
              rw [hup_st, hlen_c, hads_c]
              have hmul_rec :
                  2 * activeDsCount (fPar :: rest2) *
                    outputComplexity (PPar :: restP2).flatten (fun x ↦ x 0 ≤ qy) ≤
                  2 * activeDsCount (fPar :: rest2) *
                    outputComplexity (P :: PPar :: restP2).flatten (fun x ↦ x 0 ≤ qy) :=
                Nat.mul_le_mul_left _ hk_le_all
              have hdist :
                  2 * ((if f.dsY.isSome then 1 else 0) + activeDsCount (fPar :: rest2)) *
                    outputComplexity (P :: PPar :: restP2).flatten (fun x ↦ x 0 ≤ qy) =
                  2 * (if f.dsY.isSome then 1 else 0) *
                    outputComplexity (P :: PPar :: restP2).flatten (fun x ↦ x 0 ≤ qy) +
                  2 * activeDsCount (fPar :: rest2) *
                    outputComplexity (P :: PPar :: restP2).flatten (fun x ↦ x 0 ≤ qy) := by ring
              omega
  cases stack with
  | nil =>
    cases ptsList with
    | nil =>
      exact ⟨hacc, fun c ↦ by simp [queryActivePath2D, colorWeight_nil],
        by simp [queryActivePath2D]⟩
    | cons _ _ => exact False.elim hval
  | cons f rest =>
    have hpw_head : (f.cat.toList.map PathEntry.key).Pairwise (· < ·) := by
      cases rest with
      | nil =>
        cases ptsList with
        | nil => exact False.elim hval
        | cons _ ps' =>
          cases ps' with
          | nil => exact hval.1
          | cons _ _ => exact False.elim hval
      | cons _ _ =>
        cases ptsList with
        | nil => exact False.elim hval
        | cons _ ps' =>
          cases ps' with
          | nil => exact False.elim hval
          | cons _ _ => exact hval.1
    obtain ⟨hloc_pred, hloc_st⟩ := locatePathCat_spec f.cat hpw_head qy
    obtain ⟨hv_w, htot_w, hst_w⟩ :=
      hwalk (f :: rest) ptsList hval (locatePathCat f.cat qy).val acc hacc
        (fun f' _ heq ↦ by injection heq with h1 _; subst h1; exact hloc_pred)
    refine ⟨hv_w, htot_w, ?_⟩
    simp only [queryActivePath2D, List.head?_cons, Option.map_some, Option.getD_some]
    omega

end Papers.arxiv_2603_11898
