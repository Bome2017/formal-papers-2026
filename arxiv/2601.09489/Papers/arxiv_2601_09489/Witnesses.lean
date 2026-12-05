module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Afshani, Rezaul Chowdhury, Inge Li
   Gørtz, Mayank Goswami, Francesco Silvestri, Mariafiore Tognon, "How many users have been here
   for a long time? Efficient solutions for counting long aggregated visits", arXiv:2601.09489,
   https://arxiv.org/abs/2601.09489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09489.ExactCLAV
public import Papers.arxiv_2601_09489.GeoCondLB1
public import Papers.arxiv_2601_09489.GeoUpperBounds
public import Papers.arxiv_2601_09489.SamplingApprox
public import Papers.arxiv_2601_09489.SketchApprox
import CslibFrontier.Probability.KWiseIndependent
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Non-Vacuity Witnesses on Intended-Domain Instances

This module establishes unconditional, non-degenerate, intended-domain non-vacuity witnesses for
every headline theorem and solver/conjecture predicate in the formalization of `arXiv:2601.09489`:

## Main definitions
- `witnessGeoInst`: concrete 2D rank-space `GeoCLAVInstance 2 4 4` with `n = 4` users, `m = 4`
  distinct points `(0, 0), (1, 2), (2, 1), (3, 3)`, and `N = 6` positive-time triplets.
- `witnessQueryBox`: concrete 2D rank-space query `[0, 2] × [0, 2]` with `queryRegions = {0,1,2}`,
  `queryDistinctUsers = 3`, and `geoClavCount = 2` at threshold `k = 3`.

## Main results
- `witness_solvesExactCLAV`, `witness_solvesSetDisjointness`,
  `witness_solvesSetIntersectionCount`: unconditional cell-probe solver families inhabiting the
  Section 2 solver predicates (`SolvesExactCLAV`, `SolvesSetDisjointness`,
  `SolvesSetIntersectionCount`) for every `r ≥ 1`.
- `witness_solvesFastQuerySetDisjointness`, `witness_solvesGeoCLAVPolyLogUsers`: unconditional
  cell-probe solver families inhabiting the Section 4.2 solver predicates (with `thm_tabulation`
  directly witnessing `SolvesGeoCLAVPolyLogUsers` + `IsPolyLog`).
- `witness_thm_geolbuncon`: concrete finite-table cell-probe scheme inhabiting `thm_geolbuncon`
  and `thm_geolbuncon_state` for every `d ≥ 1, n, m, w` (`n < 2 ^ w`).
- `witness_thm_exactalg`, `witness_thm_nqk_estimate`, `witness_thm_sketch`,
  `witness_section4_upperBounds`: concrete intended-domain instantiations of Algorithms 1–4,
  `thm_tabulation`, `thm_1d`, `thm_geometric`, `thm_geometric_approx_threshold`, and
  `coloredDom2D_scheme_exists` on `witnessGeoInst`.

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2601_09489

open Finset Cslib Cslib.CellProbe Cslib.Probability
open scoped BigOperators

/-! ### 1. Concrete Non-Degenerate 2D Intended-Domain Instance -/

/-- Concrete 2D rank-space Geometric-CLAV instance with `n = 4` users, `m = 4` distinct points
`(0, 0), (1, 2), (2, 1), (3, 3) ∈ {0, 1, 2, 3}²`, and `N = 6` positive-time visits:
- user 0: region 0 (time 2), region 1 (time 2)
- user 1: region 1 (time 1), region 2 (time 2)
- user 2: region 0 (time 1)
- user 3: region 3 (time 5). -/
def witnessGeoInst : GeoCLAVInstance 2 4 4 where
  time u j :=
    match u.val, j.val with
    | 0, 0 => 2
    | 0, 1 => 2
    | 1, 1 => 1
    | 1, 2 => 2
    | 2, 0 => 1
    | 3, 3 => 5
    | _, _ => 0
  time_nonneg u j := by
    fin_cases u <;> fin_cases j <;> norm_num
  pts j c :=
    match j.val, c.val with
    | 0, 0 => 0
    | 0, 1 => 0
    | 1, 0 => 1
    | 1, 1 => 2
    | 2, 0 => 2
    | 2, 1 => 1
    | 3, 0 => 3
    | 3, 1 => 3
    | _, _ => 0
  pts_injective := by
    intro j₁ j₂ h
    have h0 := congrFun h 0
    fin_cases j₁ <;> fin_cases j₂ <;> simp_all

/-- Concrete 2D rank-space query box `[0, 2] × [0, 2]`. -/
def witnessQueryBox : Fin 2 → Fin 4 × Fin 4 :=
  fun _ => (⟨0, by decide⟩, ⟨2, by decide⟩)

/-- Every point of `witnessGeoInst` lies in rank space `Fin 4 × Fin 4`. -/
theorem witnessGeoInst_rankPts :
    ∀ j c, ∃ r : Fin 4, witnessGeoInst.pts j c = (r.val : ℝ) := by
  intro j c
  fin_cases j <;> fin_cases c
  · exact ⟨⟨0, by decide⟩, by simp [witnessGeoInst]⟩
  · exact ⟨⟨0, by decide⟩, by simp [witnessGeoInst]⟩
  · exact ⟨⟨1, by decide⟩, by simp [witnessGeoInst]⟩
  · exact ⟨⟨2, by decide⟩, by simp [witnessGeoInst]⟩
  · exact ⟨⟨2, by decide⟩, by simp [witnessGeoInst]⟩
  · exact ⟨⟨1, by decide⟩, by simp [witnessGeoInst]⟩
  · exact ⟨⟨3, by decide⟩, by simp [witnessGeoInst]⟩
  · exact ⟨⟨3, by decide⟩, by simp [witnessGeoInst]⟩

/-- `witnessGeoInst` has `N = 6` positive-time triplets (`≥ m = 4`). -/
theorem witnessGeoInst_tripleCount : witnessGeoInst.tripleCount = 6 := by
  classical
  rw [CLAVInstance.tripleCount_eq_card_triples]
  have hEq : witnessGeoInst.triples =
      {(0, 0), (0, 1), (1, 1), (1, 2), (2, 0), (3, 3)} := by
    ext ⟨u, j⟩
    rw [CLAVInstance.mem_triples_iff]
    fin_cases u <;> fin_cases j <;> simp [witnessGeoInst]
  rw [hEq]
  decide

/-- The query box `[0, 2] × [0, 2]` selects the three regions `{0, 1, 2}`. -/
theorem witnessGeoInst_queryRegions :
    witnessGeoInst.queryRegions (rankHyperrect witnessQueryBox) = {0, 1, 2} := by
  ext j
  rw [GeoCLAVInstance.mem_queryRegions_iff, Hyperrectangle.mem_iff]
  fin_cases j <;> simp [witnessGeoInst, witnessQueryBox, Fin.forall_fin_two]
  norm_num

/-- At threshold `k = 3`, exactly 2 of the 4 users qualify in `[0, 2] × [0, 2]` (users 0 and 1,
while user 2 spends only time 1 and user 3 visits outside the box), and 3 distinct users visit. -/
theorem witnessGeoInst_counts :
    witnessGeoInst.geoClavCount (rankHyperrect witnessQueryBox) 3 = 2 ∧
    witnessGeoInst.toCLAVInstance.queryDistinctUsers {0, 1, 2} = 3 := by
  classical
  constructor
  · rw [GeoCLAVInstance.geoClavCount_eq, witnessGeoInst_queryRegions,
      CLAVInstance.clavCount_eq_card_qualifyingUsers]
    have hEq : witnessGeoInst.toCLAVInstance.qualifyingUsers {0, 1, 2} 3 = {0, 1} := by
      ext u
      rw [CLAVInstance.mem_qualifyingUsers_iff, CLAVInstance.aggTime_eq_sum]
      fin_cases u <;> simp [witnessGeoInst] <;> norm_num
    rw [hEq]; decide
  · rw [CLAVInstance.queryDistinctUsers_eq_card_queryUsers]
    have hEq : witnessGeoInst.toCLAVInstance.queryUsers {0, 1, 2} = {0, 1, 2} := by
      ext u
      rw [CLAVInstance.mem_queryUsers_iff]
      fin_cases u <;> simp [witnessGeoInst]
    rw [hEq]; decide

/-! ### 2. Unconditional Solver-Predicate Witnesses (Sections 2, 4.1, 4.2) -/

/-- Unconditional non-vacuity of `SolvesExactCLAV` (`ExactCLAV.lean`): for every `r`, storing the
at most `N` active region IDs and tabulating all `(N + 1)^r` active `r`-tuples yields a genuine
`StaticCellProbeScheme` family using `1 + N + (N + 1)^r` words and `N + 2` cell probes. -/
theorem witness_solvesExactCLAV (r : ℕ) :
    SolvesExactCLAV r (fun N => 1 + N + (N + 1) ^ r) (fun N => N + 2) := by
  classical
  rw [solvesExactCLAV_iff]
  intro n m N w k hk hw
  have hltW : n + m + N + 2 < 2 ^ w := by
    have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + m + N + 2)
    have h2 : 2 ^ (Nat.log 2 (n + m + N + 2) + 1) ≤ 2 ^ w :=
      Nat.pow_le_pow_right (by decide) hw
    omega
  let S : ℕ := 1 + N + (N + 1) ^ r
  let e : (Fin r → Fin (N + 1)) ≃ Fin ((N + 1) ^ r) :=
    Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])
  let activeSet (inst : CLAVInstance n m) : Finset (Fin m) :=
    univ.filter fun j => (inst.regionUsers j).Nonempty
  have hActive_le : ∀ inst : {inst : CLAVInstance n m // inst.tripleCount = N},
      (activeSet inst.val).card ≤ N := by
    intro inst
    have hsub : activeSet inst.val ⊆ inst.val.triples.image Prod.snd := by
      intro j hj
      obtain ⟨i, hi⟩ := (mem_filter.mp hj).2
      exact mem_image.mpr ⟨(i, j), (inst.val.mem_triples_iff (i, j)).mpr
        ((inst.val.mem_regionUsers_iff j i).mp hi), rfl⟩
    calc (activeSet inst.val).card
        ≤ (inst.val.triples.image Prod.snd).card := card_le_card hsub
      _ ≤ inst.val.triples.card := card_image_le
      _ = inst.val.tripleCount := inst.val.tripleCount_eq_card_triples.symm
      _ = N := inst.property
  let activeAt (inst : CLAVInstance n m) (i : ℕ) : ℕ :=
    if hi : i < (activeSet inst).card then
      ((activeSet inst).sort (· ≤ ·))[i]'(by rw [Finset.length_sort]; exact hi) |>.val
    else 0
  let setOf (inst : CLAVInstance n m) (t : Fin r → Fin (N + 1)) : Finset (Fin m) :=
    univ.filter fun j : Fin m =>
      ∃ l : Fin r, (t l).val < (activeSet inst).card ∧ j.val = activeAt inst (t l).val
  let preprocess : {inst : CLAVInstance n m // inst.tripleCount = N} → Mem S w :=
    fun inst cell =>
      if h0 : cell.val = 0 then
        ⟨(activeSet inst.val).card, lt_of_le_of_lt (hActive_le inst) (by omega)⟩
      else if h1 : cell.val < 1 + N then
        ⟨activeAt inst.val (cell.val - 1), by
          dsimp only [activeAt]
          split_ifs with hi
          · exact (((activeSet inst.val).sort (· ≤ ·))[cell.val - 1]'(by
              rw [Finset.length_sort]; exact hi)).isLt.trans (by omega)
          · exact Nat.two_pow_pos w⟩
      else
        let t := e.symm ⟨cell.val - (1 + N), by
          have := cell.isLt; dsimp only [S] at this; omega⟩
        ⟨inst.val.clavCount (setOf inst.val t) k, by
          rw [CLAVInstance.clavCount_eq_card_qualifyingUsers]
          exact lt_of_le_of_lt ((card_le_univ _).trans_eq (Fintype.card_fin n)) (by omega)⟩
  let queryTree : {Q : Finset (Fin m) // Q.card = r} → ProbeTree S w ℕ := fun q =>
    (readSlice (S := S) (w := w) 0 (1 + N) (by dsimp only [S]; omega)) >>= fun arr =>
    let cnt := (arr ⟨0, by omega⟩).val
    let qList : List (Fin m) := q.val.sort (· ≤ ·)
    let t : Fin r → Fin (N + 1) := fun l =>
      let ql := qList[l.val]'(by rw [Finset.length_sort, q.property]; exact l.isLt)
      if h : ∃ i : Fin N, i.val < cnt ∧ (arr ⟨1 + i.val, by omega⟩).val = ql.val then
        ⟨(Classical.choose h).val, (Classical.choose h).isLt.trans (Nat.lt_succ_self N)⟩
      else ⟨N, Nat.lt_succ_self N⟩
    (ProbeTree.read ⟨1 + N + (e t).val, by have := (e t).isLt; dsimp only [S]; omega⟩) >>=
      fun wd => pure wd.val
  let sch : StaticCellProbeScheme {inst : CLAVInstance n m // inst.tripleCount = N}
      {Q : Finset (Fin m) // Q.card = r} ℕ :=
    ⟨S, w, preprocess, queryTree⟩
  refine ⟨sch, le_rfl, rfl, ?_, ?_⟩
  · rw [sch.hasQueryTimeBound_iff]
    intro inst q
    rw [sch.queryProbes_eq]; dsimp only [sch, queryTree]
    rw [probes_bind_of_readOnly (isReadOnly_readSlice 0 (1 + N) _), readSlice_probes,
      probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read, ProbeTree.probes_pure]
    omega
  · intro inst q
    rw [sch.answer_eq]; dsimp only [sch, queryTree]
    rw [eval_bind_of_readOnly (isReadOnly_readSlice 0 (1 + N) _), readSlice_eval,
      ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read, ProbeTree.eval_pure]
    have hcnt : (preprocess inst ⟨0 + 0, by dsimp only [S]; omega⟩).val =
        (activeSet inst.val).card := by
      dsimp only [preprocess]; simp
    have hact : ∀ i : Fin N,
        (preprocess inst ⟨0 + (1 + i.val), by dsimp only [S]; omega⟩).val =
          activeAt inst.val i.val := by
      intro i
      dsimp only [preprocess]
      have hne : 0 + (1 + i.val) ≠ 0 := by omega
      have hlt : 0 + (1 + i.val) < 1 + N := by have := i.isLt; omega
      simp only [hne, hlt, ↓reduceDIte]
      have hsub : 0 + (1 + i.val) - 1 = i.val := by omega
      rw [hsub]
    let qList : List (Fin m) := q.val.sort (· ≤ ·)
    let t : Fin r → Fin (N + 1) := fun l =>
      let ql := qList[l.val]'(by rw [Finset.length_sort, q.property]; exact l.isLt)
      if h : ∃ i : Fin N, i.val < (preprocess inst ⟨0 + 0, by dsimp only [S]; omega⟩).val ∧
          (preprocess inst ⟨0 + (1 + i.val), by dsimp only [S]; omega⟩).val = ql.val then
        ⟨(Classical.choose h).val, (Classical.choose h).isLt.trans (Nat.lt_succ_self N)⟩
      else ⟨N, Nat.lt_succ_self N⟩
    have hread : (preprocess inst ⟨1 + N + (e t).val, by
        have := (e t).isLt; dsimp only [S]; omega⟩).val =
        inst.val.clavCount (setOf inst.val t) k := by
      dsimp only [preprocess]
      have hne : 1 + N + (e t).val ≠ 0 := by omega
      have hnot : ¬ 1 + N + (e t).val < 1 + N := by omega
      simp only [hne, hnot, ↓reduceDIte]
      have hidx : (⟨1 + N + (e t).val - (1 + N), by
          have := (e t).isLt; omega⟩ : Fin ((N + 1) ^ r)) = e t :=
        Fin.ext (by dsimp only; omega)
      rw [hidx, Equiv.symm_apply_apply]
    change (preprocess inst ⟨1 + N + (e t).val, _⟩).val = _
    rw [hread]
    have hsetEq : setOf inst.val t = q.val ∩ activeSet inst.val := by
      ext j
      simp only [setOf, mem_filter, mem_univ, true_and, mem_inter]
      constructor
      · rintro ⟨l, hlt, hjEq⟩
        have hql_mem :
            qList[l.val]'(by rw [Finset.length_sort, q.property]; exact l.isLt) ∈ q.val :=
          (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        dsimp only [t] at hlt hjEq
        by_cases hex : ∃ i : Fin N,
            i.val < (preprocess inst ⟨0 + 0, by dsimp only [S]; omega⟩).val ∧
            (preprocess inst ⟨0 + (1 + i.val), by dsimp only [S]; omega⟩).val =
              (qList[l.val]'(by rw [Finset.length_sort, q.property]; exact l.isLt)).val
        · rw [dite_eq_left_of_eq_true (eq_true hex)] at hlt hjEq
          dsimp only at hlt hjEq
          have hspec := Classical.choose_spec hex
          rw [hact] at hspec
          have hj_eq : j = qList[l.val]'(by rw [Finset.length_sort, q.property]; exact l.isLt) :=
            Fin.ext (hjEq.trans hspec.2)
          refine ⟨hj_eq ▸ hql_mem, ?_⟩
          have hlt' : (Classical.choose hex).val < (activeSet inst.val).card :=
            hspec.1.trans_eq hcnt
          have hlenA : ((activeSet inst.val).sort (· ≤ ·)).length = (activeSet inst.val).card :=
            Finset.length_sort _
          have hmemA :
              ((activeSet inst.val).sort (· ≤ ·))[(Classical.choose hex).val]'(by omega) ∈
                activeSet inst.val :=
            (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
          dsimp only [activeAt] at hjEq
          simp only [hlt', ↓reduceDIte] at hjEq
          exact (Fin.ext hjEq) ▸ hmemA
        · rw [dite_eq_right_of_eq_false (eq_false hex)] at hlt
          dsimp only at hlt
          have := hActive_le inst
          omega
      · rintro ⟨hjQ, hjA⟩
        have hmemQ : j ∈ qList := (Finset.mem_sort (· ≤ ·)).mpr hjQ
        obtain ⟨lIdx, hlLt, hlEq⟩ := List.getElem_of_mem hmemQ
        have hlR : lIdx < r := by rw [Finset.length_sort, q.property] at hlLt; exact hlLt
        have hmemA : j ∈ (activeSet inst.val).sort (· ≤ ·) :=
          (Finset.mem_sort (· ≤ ·)).mpr hjA
        obtain ⟨iIdx, hiLt, hiEq⟩ := List.getElem_of_mem hmemA
        have hiCard : iIdx < (activeSet inst.val).card := by
          rw [Finset.length_sort] at hiLt; exact hiLt
        have hiN : iIdx < N := lt_of_lt_of_le hiCard (hActive_le inst)
        have hex : ∃ i : Fin N,
            i.val < (preprocess inst ⟨0 + 0, by dsimp only [S]; omega⟩).val ∧
            (preprocess inst ⟨0 + (1 + i.val), by dsimp only [S]; omega⟩).val =
              (qList[lIdx]'hlLt).val := by
          refine ⟨⟨iIdx, hiN⟩, by rw [hcnt]; exact hiCard, ?_⟩
          rw [hact]
          dsimp only [activeAt]
          simp only [hiCard, ↓reduceDIte]
          rw [hiEq, hlEq]
        refine ⟨⟨lIdx, hlR⟩, ?_, ?_⟩
        · dsimp only [t]
          rw [dite_eq_left_of_eq_true (eq_true hex)]
          exact (Classical.choose_spec hex).1.trans_eq hcnt
        · dsimp only [t]
          rw [dite_eq_left_of_eq_true (eq_true hex)]
          have hspec := (Classical.choose_spec hex).2
          rw [hact] at hspec
          rw [hspec, hlEq]
    rw [hsetEq, CLAVInstance.clavCount_eq_card_qualifyingUsers,
      CLAVInstance.clavCount_eq_card_qualifyingUsers]
    congr 1
    ext u
    rw [CLAVInstance.mem_qualifyingUsers_iff, CLAVInstance.mem_qualifyingUsers_iff]
    suffices hagg : inst.val.aggTime u (q.val ∩ activeSet inst.val) = inst.val.aggTime u q.val by
      rw [hagg]
    rw [CLAVInstance.aggTime_eq_sum, CLAVInstance.aggTime_eq_sum]
    refine Finset.sum_subset inter_subset_left fun j hjQ hjNot => ?_
    have hnotA : j ∉ activeSet inst.val := fun h => hjNot (mem_inter.mpr ⟨hjQ, h⟩)
    by_contra hne
    have hpos : 0 < inst.val.time u j := lt_of_le_of_ne (inst.val.time_nonneg u j) (Ne.symm hne)
    exact hnotA (mem_filter.mpr
      ⟨mem_univ j, ⟨u, (inst.val.mem_regionUsers_iff j u).mpr hpos⟩⟩)

/-- Unconditional non-vacuity of `SolvesSetDisjointness` and `SolvesSetIntersectionCount` for
every `r ≥ 1`. -/
theorem witness_solvesSetProblems {r : ℕ} (hr : 1 ≤ r) :
    SolvesSetDisjointness r (fun N => 1 + N + (N + 1) ^ r) (fun N => N + 2) ∧
    SolvesSetIntersectionCount r (fun N => 1 + N + (N + 1) ^ r) (fun N => N + 2) :=
  ⟨solvesSetDisjointness_of_solvesExactCLAV hr (witness_solvesExactCLAV r),
   solvesSetIntersectionCount_of_solvesExactCLAV hr (witness_solvesExactCLAV r)⟩

/-- Unconditional non-vacuity of `thm_geolbuncon` and `thm_geolbuncon_state` (`GeoLowerBounds`):
for all `d ≥ 1, n, m, w` with `n < 2 ^ w`, tabulating all `(2 * m + 1) ^ (2 * d)` integer-grid
hyperrectangles yields a genuine 1-probe `StaticCellProbeScheme` satisfying all hypotheses of
`thm_geolbuncon`. -/
theorem witness_thm_geolbuncon {d n m w : ℕ} (hd : 0 < d) (hnw : n < 2 ^ w) :
    ∃ sch : StaticCellProbeScheme
        {inst : GeoCLAVInstance d n m //
          ∀ j c, ∃ x : Fin (2 * m + 1), inst.pts j c = (x.val : ℝ) - (m : ℝ)}
        (Fin d → Fin (2 * m + 1) × Fin (2 * m + 1)) ℕ,
      sch.wordBits = w ∧
      sch.space = (2 * m + 1) ^ (2 * d) ∧
      (∀ inst q,
        sch.answer inst q = inst.val.geoClavCount (gridHyperrect q) ((2 * d : ℕ) : ℝ)) ∧
      min n ((m / (2 * d)) ^ (2 * d)) ≤ sch.space * sch.wordBits := by
  classical
  let e : (Fin d → Fin (2 * m + 1) × Fin (2 * m + 1)) ≃ Fin ((2 * m + 1) ^ (2 * d)) :=
    Fintype.equivFinOfCardEq (by
      rw [Fintype.card_pi]
      simp only [Fintype.card_prod, Fintype.card_fin, Finset.prod_const, Finset.card_univ,
        pow_mul, sq])
  let sch : StaticCellProbeScheme
      {inst : GeoCLAVInstance d n m //
        ∀ j c, ∃ x : Fin (2 * m + 1), inst.pts j c = (x.val : ℝ) - (m : ℝ)}
      (Fin d → Fin (2 * m + 1) × Fin (2 * m + 1)) ℕ :=
    ⟨(2 * m + 1) ^ (2 * d), w,
      fun inst cell =>
        ⟨inst.val.geoClavCount (gridHyperrect (e.symm cell)) ((2 * d : ℕ) : ℝ), by
          rw [GeoCLAVInstance.geoClavCount_eq, CLAVInstance.clavCount_eq_card_qualifyingUsers]
          exact lt_of_le_of_lt ((card_le_univ _).trans_eq (Fintype.card_fin n)) hnw⟩,
      fun q => (ProbeTree.read (e q)) >>= fun wd => pure wd.val⟩
  have hcorr : ∀ inst q,
      sch.answer inst q = inst.val.geoClavCount (gridHyperrect q) ((2 * d : ℕ) : ℝ) := by
    intro inst q
    rw [sch.answer_eq]; dsimp only [sch]
    rw [ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read, ProbeTree.eval_pure,
      Equiv.symm_apply_apply]
  exact ⟨sch, rfl, rfl, hcorr, thm_geolbuncon hd sch hcorr⟩

/-- Unconditional non-vacuity of `SolvesFastQuerySetDisjointness` + `IsPolyLog` (Conjecture 3,
`GeoCondLB1.lean`): full tabulation of `a ^ β` boolean answers achieves `T(a) = 1` probe
(`IsPolyLog (fun _ => 1) s`). -/
theorem witness_solvesFastQuerySetDisjointness (β c s : ℕ) :
    SolvesFastQuerySetDisjointness β c (fun a => a ^ β) (fun _ => 1) ∧
    IsPolyLog (fun _ => 1) s := by
  classical
  constructor
  · rw [solvesFastQuerySetDisjointness_iff]
    refine ⟨2, fun a u w ha _ _ hw => ?_⟩
    have hw2 : 2 ≤ w := by omega
    have h2w : 2 ≤ 2 ^ w := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ w := Nat.pow_le_pow_right (by decide) (by omega)
    let e : (Fin β → Fin a) ≃ Fin (a ^ β) :=
      Fintype.equivFinOfCardEq (by simp [Fintype.card_pi, Fintype.card_fin])
    let sch : StaticCellProbeScheme (SetFamilyInstance u a)
        {Q : Finset (Fin a) // Q.card = β} Bool :=
      ⟨a ^ β, w,
        fun sf cell =>
          let tup := e.symm cell
          ⟨if sf.isNotDisjoint (univ.image tup) then 1 else 0, by split_ifs <;> omega⟩,
        fun q =>
          let qList := q.val.sort (· ≤ ·)
          let tup : Fin β → Fin a := fun i =>
            qList[i.val]'(by rw [Finset.length_sort, q.property]; exact i.isLt)
          (ProbeTree.read (e tup)) >>= fun wd => pure (decide (wd.val = 1))⟩
    refine ⟨sch, le_rfl, rfl, ?_, fun sf q => ?_⟩
    · rw [sch.hasQueryTimeBound_iff]
      intro sf q
      rw [sch.queryProbes_eq]; dsimp only [sch]
      rw [probes_bind_of_readOnly (isReadOnly_read _), ProbeTree.probes_read, ProbeTree.probes_pure]
    · rw [sch.answer_eq]; dsimp only [sch]
      rw [ProbeTree.eval_bind, ProbeTree.eval_read, ProbeTree.nextMem_read, ProbeTree.eval_pure,
        Equiv.symm_apply_apply]
      have himg : univ.image (fun i : Fin β =>
          (q.val.sort (· ≤ ·))[i.val]'(by rw [Finset.length_sort, q.property]; exact i.isLt)) =
          q.val := by
        ext x
        simp only [mem_image, mem_univ, true_and]
        constructor
        · rintro ⟨i, rfl⟩
          exact (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem _)
        · intro hx
          obtain ⟨idx, hlt, heq⟩ := List.getElem_of_mem ((Finset.mem_sort (· ≤ ·)).mpr hx)
          exact ⟨⟨idx, by rw [Finset.length_sort, q.property] at hlt; exact hlt⟩, heq⟩
      rw [himg]
      cases sf.isNotDisjoint q.val <;> simp
  · rw [isPolyLog_iff]
    refine ⟨1 / (Real.log 3) ^ s, by
      have : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
      positivity, fun m hm => ?_⟩
    have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    have hge : Real.log (3 : ℝ) ≤ Real.log (m + 2 : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ m + 2))
    have hpow : (Real.log (3 : ℝ)) ^ s ≤ (Real.log (m + 2 : ℝ)) ^ s :=
      pow_le_pow_left₀ hlog3.le hge s
    simp only [Nat.cast_one, one_div]
    rw [inv_mul_eq_div, one_le_div (pow_pos hlog3 s)]
    exact hpow

/-- Joint non-vacuity of `thm_condlb1` (`GeoCondLB1.lean`): `thm_tabulation` directly inhabits
`SolvesGeoCLAVPolyLogUsers d c` with `S(m) = d * m + m ^ (2 * d)` and logarithmic query time
`T(m) = 2 * d * (Nat.log 2 m + 1) + 1` (`IsPolyLog T 1`). -/
theorem witness_solvesGeoCLAVPolyLogUsers (d c : ℕ) :
    SolvesGeoCLAVPolyLogUsers d c
        (fun m => d * m + m ^ (2 * d))
        (fun m => 2 * d * (Nat.log 2 m + 1) + 1) ∧
    IsPolyLog (fun m => 2 * d * (Nat.log 2 m + 1) + 1) 1 := by
  constructor
  · rw [solvesGeoCLAVPolyLogUsers_iff]
    intro n m w k hk _ hw
    have hnw : n < 2 ^ w := by
      have h1 := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (n + m + 2)
      have h2 : 2 ^ (Nat.log 2 (n + m + 2) + 1) ≤ 2 ^ w :=
        Nat.pow_le_pow_right (by decide) hw
      omega
    obtain ⟨sch, hwS, hsp, _, _, hans, hpr⟩ := thm_tabulation (d := d) (n := n) (m := m) hk hnw
    exact ⟨sch, hsp.le, hwS, (sch.hasQueryTimeBound_iff _).mpr fun inst q => hpr inst q, hans⟩
  · rw [isPolyLog_iff]
    refine ⟨((2 * d + 1 : ℕ) : ℝ) * (2 / Real.log 2 + 1 / Real.log 3), by
      have h2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
      have h3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
      positivity, fun m hm => ?_⟩
    have hlog2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
    have hlog3 : 0 < Real.log (3 : ℝ) := Real.log_pos (by norm_num)
    have hlog_ge3 : Real.log (3 : ℝ) ≤ Real.log (m + 2 : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 3 ≤ m + 2))
    have hnatlog : (Nat.log 2 m : ℝ) ≤ Real.log (m + 2 : ℝ) / Real.log 2 := by
      rw [le_div_iff₀ hlog2]
      have hpow : ((2 ^ Nat.log 2 m : ℕ) : ℝ) ≤ (m + 2 : ℝ) := by
        exact_mod_cast (Nat.pow_log_le_self 2 (by omega)).trans (by omega : m ≤ m + 2)
      have h1 := Real.log_le_log (by positivity) hpow
      rwa [Nat.cast_pow, Nat.cast_ofNat, Real.log_pow] at h1
    have h1_le : (1 : ℝ) ≤ Real.log (m + 2 : ℝ) / Real.log 3 := by
      rwa [one_le_div hlog3]
    have hmul : (2 / Real.log 2 + 1 / Real.log 3) * Real.log (m + 2 : ℝ) =
        2 * (Real.log (m + 2 : ℝ) / Real.log 2) + Real.log (m + 2 : ℝ) / Real.log 3 := by ring
    have hstep1 : (Nat.log 2 m : ℝ) + 1 ≤
        (2 / Real.log 2 + 1 / Real.log 3) * Real.log (m + 2 : ℝ) := by
      rw [hmul]; linarith [div_nonneg (hlog3.le.trans hlog_ge3) hlog2.le]
    have hstep2 : (1 : ℝ) ≤ (2 / Real.log 2 + 1 / Real.log 3) * Real.log (m + 2 : ℝ) := by
      rw [hmul]; linarith [div_nonneg (hlog3.le.trans hlog_ge3) hlog2.le]
    simp only [pow_one]
    push_cast
    nlinarith [Nat.cast_nonneg (α := ℝ) d, hstep1, hstep2]

/-! ### 3. Concrete Instantiations of Algorithms 1–4 and Section 4.4 Upper Bounds -/

/-- Concrete intended-domain witness for `thm_exactalg` (Section 2.2), `thm_nqk_estimate`
(Section 3.1), and `thm_sketch` (Section 3.2) on `witnessGeoInst` with `Q = {0, 1, 2}`,
`r = 3`, `k = 3`, where `n_{Q,k} = 2` and `n_Q = 3`. -/
theorem witness_sections2_and_3 :
    let inst := witnessGeoInst.toCLAVInstance
    let Q : Finset (Fin 4) := {0, 1, 2}
    (∃ D : ExactCLAVDS inst 3 2, (D.query Q (by decide) 3).1 = 2) ∧
    (∃ hTQ : (inst.queryTriples Q).Nonempty,
      have : Nonempty (inst.queryTriples Q) := hTQ.to_subtype
      (𝔼 ω : Fin 100 → inst.queryTriples Q, inst.samplingEstimator Q 3 100 ω) = 2) ∧
    (1 - (1 / 2 : ℝ) ≤
      (dens {ω : Fin (2 * 100) → (Fin 4 → Fin (2 ^ 2)) × (Fin (2 + 1) → (Fin 4 → Fin 4)) |
        inst.medianSketchEstimate 3 3 id id Q 100 ω ∈
          Set.Icc ((2 : ℝ) / 3)
            (max (3 * (inst.clavCount Q (3 * (1 - 1 / (3 : ℝ))) : ℝ))
              (4 * (3 : ℝ) / Real.sqrt 4))} : ℝ)) := by
  classical
  intro inst Q
  have hQcard : Q.card = 3 := by decide
  have hclav : inst.clavCount Q 3 = 2 := by
    have h1 := witnessGeoInst_counts.1
    rwa [GeoCLAVInstance.geoClavCount_eq, witnessGeoInst_queryRegions] at h1
  have hqdu : inst.queryDistinctUsers Q = 3 := witnessGeoInst_counts.2
  have hlog4 : Real.log (4 : ℝ) ≤ 3 := by
    have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)
    linarith
  refine ⟨?_, ?_, ?_⟩
  · have h := thm_exactalg inst (r := 3) (lam := 2) (by omega) (by norm_num)
    exact ⟨buildExactCLAVDS inst 3 2, (h.2.2 Q (by decide) 3 (by norm_num)).1.trans hclav⟩
  · have hTQ : (inst.queryTriples Q).Nonempty :=
      ⟨(0, 0), (inst.mem_queryTriples_iff Q (0, 0)).mpr
        ⟨by simp [inst, witnessGeoInst], by decide⟩⟩
    refine ⟨hTQ, ?_⟩
    have hs : ((3 : ℕ) : ℝ) ^ 2 / (2 * (1 / 2 : ℝ) ^ 2) * Real.log (2 / (1 / 2 : ℝ)) ≤
        (100 : ℕ) := by
      have hdiv : (2 : ℝ) / (1 / 2 : ℝ) = 4 := by norm_num
      rw [hdiv]
      push_cast
      nlinarith
    have hres := thm_nqk_estimate inst hQcard hTQ (k := 3) (ε := 1 / 2) (δ := 1 / 2)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hs
    simpa only [hclav, Nat.cast_ofNat] using hres.1
  · have ht : 25 * Real.log (2 / (1 / 2 : ℝ)) ≤ (100 : ℕ) := by
      have hdiv : (2 : ℝ) / (1 / 2 : ℝ) = 4 := by norm_num
      rw [hdiv]
      push_cast
      linarith
    have hh : IsPairwiseIndependentHash (id : (Fin 4 → Fin (2 ^ 2)) → Fin 4 → Fin (2 ^ 2)) :=
      (isKWiseIndependentHash_id (X := Fin 4) (Y := Fin (2 ^ 2)) 2).isPairwiseIndependentHash le_rfl
    have hg : IsPairwiseIndependentHash (id : (Fin 4 → Fin 4) → Fin 4 → Fin 4) :=
      (isKWiseIndependentHash_id (X := Fin 4) (Y := Fin 4) 2).isPairwiseIndependentHash le_rfl
    have hsk := thm_sketch inst (L := 2) (M := 4) hQcard (by omega) (by omega) (by decide)
      (k := 3) (δ := 1 / 2) (by norm_num) (by norm_num) (by norm_num) hh hg ht
    have hsk1 := hsk.1
    rw [hclav, hqdu] at hsk1
    convert hsk1 using 2

/-- Concrete intended-domain witness for Section 4.4 (`thm_geometric`, `thm_tabulation`,
`thm_geometric_approx_threshold`, and `coloredDom2D_scheme_exists`) on `witnessGeoInst`
(`d = 2, n = 4, m = 4, N = 6, w = 8, k = 3, K = 8`), verifying that the returned cell-probe
data structure literally answers `2` on `witnessQueryBox`. -/
theorem witness_section4_upperBounds :
    ∃ C_s C_p : ℕ,
      ∃ sch : StaticCellProbeScheme
          {inst : GeoCLAVInstance 2 4 4 //
            inst.tripleCount ≤ 6 ∧ ∀ j c, ∃ r : Fin 4, inst.pts j c = (r.val : ℝ)}
          (Fin 2 → Fin 4 × Fin 4) ℕ,
        sch.wordBits = 8 ∧
        sch.space ≤ C_s * (min (6 * 4 ^ 2) (4 ^ 4) + 1) ∧
        sch.answer ⟨witnessGeoInst, witnessGeoInst_tripleCount.le, witnessGeoInst_rankPts⟩
          witnessQueryBox = 2 ∧
        sch.queryProbes ⟨witnessGeoInst, witnessGeoInst_tripleCount.le, witnessGeoInst_rankPts⟩
          witnessQueryBox ≤ C_p * (Nat.log 8 4 + 1) := by
  obtain ⟨C_s, C_p, hgeo⟩ := thm_geometric
  have hw : max 2 (Nat.log 2 (6 + 4 + 4 + 2) + 2) ≤ 8 := by decide
  obtain ⟨sch, hwS, hsp, _, hans, hpr⟩ :=
    hgeo (d := 2) (n := 4) (m := 4) (N := 6) (w := 8) (k := 3)
      (by decide) (by decide) (by norm_num) hw
  refine ⟨C_s, C_p, sch, hwS, hsp, ?_, ?_⟩
  · rw [hans, witnessGeoInst_counts.1]
  · simpa only [witnessGeoInst_counts.1] using
      hpr ⟨witnessGeoInst, witnessGeoInst_tripleCount.le, witnessGeoInst_rankPts⟩
        witnessQueryBox

end Papers.arxiv_2601_09489
