module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nathan A. Judd, Amedeo Roberto Esposito,
   "On the Impossibility of Estimating the Average Mixing Time", arXiv:2610.10860,
   https://arxiv.org/abs/2610.10860. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_10860.CheckerboardMarkAlphabet

/-!
# Fiber Factorization and Trajectory Reconstruction for the Varying-Coefficient Checkerboard

Exact reconstruction theorem for the parameter-free marked coupling of Section 4.2.4 of
`arXiv:2610.10860`:
* path validity predicate `isValidCheckerboardPath` and interval constancy
  `valid_path_const_interval`;
* preimage fiber characterization `reconMap_eq_iff` for `reconMap`;
* region crossing balance `region_lr_rl_balance` across `(0, 1)` and `(1, 0)` transitions;
* exact reconstruction theorem `reconKernel_comp_pi_eq_trajectoryLaw` showing that pushing forward
  the i.i.d. marked sequence `Measure.pi (fun _ ↦ rrSymbolMeasure R D c u)` through
  `reconKernel D m h` reproduces `trajectoryLaw (rareRefreshMatrix R D (splitTheta ... c u))`
  for every `m ≥ 1` and every `|c| ≤ 1`, `|u e| ≤ 1`.
-/

public section

open scoped BigOperators Matrix NNReal ENNReal
open Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2610_10860

/-! ### 1. Valid checkerboard paths and refresh fibers -/

section PathFibers

private lemma fin_two_cases (r : Fin 2) : r = 0 ∨ r = 1 := by
  fin_cases r <;> simp

private lemma one_sub_fin_two_ne (r : Fin 2) : 1 - r ≠ r := by
  fin_cases r <;> decide

/-- Path validity for the rare-refresh checkerboard: within the same region, the half-state must
remain unchanged. -/
def isValidCheckerboardPath {D m : ℕ} (w : Fin m → CheckerboardState D) : Prop :=
  ∀ t : Fin (m - 1), (w ⟨t.1, by omega⟩).1 = (w ⟨t.1 + 1, by omega⟩).1 →
    (w ⟨t.1, by omega⟩).2 = (w ⟨t.1 + 1, by omega⟩).2

private def pathRef {D m : ℕ} (w : Fin m → CheckerboardState D) (t : Fin (m - 1)) : Bool :=
  decide ((w ⟨t.1, by omega⟩).1 ≠ (w ⟨t.1 + 1, by omega⟩).1)

private lemma pathRef_eq_true_iff {D m : ℕ} (w : Fin m → CheckerboardState D) (t : Fin (m - 1)) :
    pathRef w t = true ↔ (w ⟨t.1, by omega⟩).1 ≠ (w ⟨t.1 + 1, by omega⟩).1 := by
  simp [pathRef]

private lemma pathRef_eq_false_iff {D m : ℕ} (w : Fin m → CheckerboardState D) (t : Fin (m - 1)) :
    pathRef w t = false ↔ (w ⟨t.1, by omega⟩).1 = (w ⟨t.1 + 1, by omega⟩).1 := by
  simp [pathRef]

private lemma exists_rrSymbolBlockPar_of_refresh {D : ℕ} (hD : 8 ∣ D) {y : RRSymbol D}
    (hy : rrSymbolRefresh y = true) : ∃ p, rrSymbolBlockPar hD y = some p := by
  rcases y with (⟨⟩ | ⟨e, b⟩) | ⟨e, b⟩
  · simp at hy
  · exact ⟨_, rrSymbolBlockPar_inl_controlMark hD e b⟩
  · exact ⟨_, rrSymbolBlockPar_inr hD e b⟩

private lemma regionSeq_eq_path {D m : ℕ} (hm : 1 ≤ m) (w : Fin m → CheckerboardState D)
    {r₀ : Fin 2} (hr0 : r₀ = (w ⟨0, hm⟩).1)
    {ref : Fin (m - 1) → Bool} (href : ref = pathRef w) :
    ∀ t : Fin m, regionSeq m r₀ ref t = (w t).1 := by
  subst href
  intro ⟨k, hk⟩
  induction k with
  | zero => exact (regionSeq_zero hm r₀ (pathRef w)).trans hr0
  | succ k ih =>
    have hk0 : k < m := by omega
    have hprev := ih hk0
    have hstep := regionSeq_succ r₀ (pathRef w) ⟨k, by omega⟩
    rw [hprev] at hstep
    by_cases hdiff : (w ⟨k, hk0⟩).1 = (w ⟨k + 1, hk⟩).1
    · have hf : pathRef w ⟨k, by omega⟩ = false := (pathRef_eq_false_iff w ⟨k, by omega⟩).mpr hdiff
      simpa [hf, hdiff] using hstep
    · have ht : pathRef w ⟨k, by omega⟩ = true := (pathRef_eq_true_iff w ⟨k, by omega⟩).mpr hdiff
      rw [ht] at hstep
      rcases fin_two_cases (w ⟨k, hk0⟩).1 with h0 | h1 <;>
        rcases fin_two_cases (w ⟨k + 1, hk⟩).1 with h0' | h1'
      · exact absurd (h0.trans h0'.symm) hdiff
      · simpa [h0, h1'] using hstep
      · simpa [h1, h0'] using hstep
      · exact absurd (h1.trans h1'.symm) hdiff

private lemma valid_path_const_interval {D m : ℕ} {w : Fin m → CheckerboardState D}
    (hw : isValidCheckerboardPath w) :
    ∀ (d a b : ℕ) (ha : a < m) (hb : b < m), b = a + d →
      (∀ s : Fin (m - 1), a ≤ s.1 → s.1 < b → pathRef w s = false) →
        w ⟨a, ha⟩ = w ⟨b, hb⟩
  | 0, a, b, ha, hb, hba, _ => by
    have : a = b := by omega
    subst this
    rfl
  | d + 1, a, b, ha, hb, hba, hno => by
    have hlt : a < b := by omega
    have hstep_f : pathRef w ⟨a, by omega⟩ = false := hno ⟨a, by omega⟩ le_rfl hlt
    have hr_eq : (w ⟨a, ha⟩).1 = (w ⟨a + 1, by omega⟩).1 :=
      (pathRef_eq_false_iff w ⟨a, by omega⟩).mp hstep_f
    have hv_eq : (w ⟨a, ha⟩).2 = (w ⟨a + 1, by omega⟩).2 := hw ⟨a, by omega⟩ hr_eq
    have hhead : w ⟨a, ha⟩ = w ⟨a + 1, by omega⟩ := Prod.ext hr_eq hv_eq
    have ha1_le : ∀ s : Fin (m - 1), a + 1 ≤ s.1 → s.1 < b → pathRef w s = false :=
      fun s hs1 hs2 ↦ hno s (Nat.le_trans (Nat.le_succ _) hs1) hs2
    have htail := valid_path_const_interval hw d (a + 1) b (by omega) hb (by omega) ha1_le
    exact hhead.trans htail

private lemma reconMap_valid {D m : ℕ} (hD : 8 ∣ D)
    (y : Fin (m - 1) → RRSymbol D) (anc : RRAncSpace m D) :
    isValidCheckerboardPath (reconMap D m hD y anc) := by
  let ref : Fin (m - 1) → Bool := fun s ↦ rrSymbolRefresh (y s)
  let r := regionSeq m anc.1 ref
  intro t hreg
  have hr_eq : r ⟨t.1, by omega⟩ = r ⟨t.1 + 1, by omega⟩ := by
    rw [reconMap_fst, reconMap_fst] at hreg
    exact hreg
  have href_f : ref t = false := by
    have hsucc := regionSeq_succ anc.1 ref t
    change r ⟨t.1 + 1, by omega⟩ = if ref t then 1 - r ⟨t.1, by omega⟩ else r ⟨t.1, by omega⟩
      at hsucc
    by_contra hnot
    have htrue : ref t = true := by cases h : ref t <;> simp [h] at hnot ⊢
    simp only [htrue, ↓reduceIte, ← hr_eq] at hsucc
    exact one_sub_fin_two_ne _ hsucc.symm
  by_cases h0 : r ⟨t.1, by omega⟩ = 0
  · have h1 : r ⟨t.1 + 1, by omega⟩ = 0 := hr_eq.symm.trans h0
    have hst : (reconMap D m hD y anc ⟨t.1, by omega⟩) =
        reconMap D m hD y anc ⟨t.1 + 1, by omega⟩ := by
      rw [reconMap_of_zero hD h0, reconMap_of_zero hD h1, nextRefreshIdx_step_of_false href_f]
    exact congrArg Prod.snd hst
  · have h1 : r ⟨t.1 + 1, by omega⟩ ≠ 0 := fun hz ↦ h0 (hr_eq.trans hz)
    have hst : (reconMap D m hD y anc ⟨t.1, by omega⟩) =
        reconMap D m hD y anc ⟨t.1 + 1, by omega⟩ := by
      rw [reconMap_of_ne_zero hD h0, reconMap_of_ne_zero hD h1, prevRefreshIdx_step_of_false href_f]
    exact congrArg Prod.snd hst

private def stepYSet {D m : ℕ} (hD : 8 ∣ D) (w : Fin m → CheckerboardState D)
    (t : Fin (m - 1)) : Set (RRSymbol D) :=
  if pathRef w t = false then
    {Sum.inl .noRefresh}
  else if (w ⟨t.1, by omega⟩).1 = 0 then
    {(rrSymbolEquiv D hD).symm (Sum.inr (((w ⟨t.1, by omega⟩).2.1,
      (w ⟨t.1 + 1, by omega⟩).2.1),
      decide ((w ⟨t.1, by omega⟩).2.2 = (w ⟨t.1 + 1, by omega⟩).2.2)))}
  else
    {y : RRSymbol D | rrSymbolRefresh y = true}

private def stepParSet {D m : ℕ} (w : Fin m → CheckerboardState D) (t : Fin (m - 1)) :
    Set (Fin 2) :=
  if pathRef w t = true ∧ (w ⟨t.1, by omega⟩).1 = 0 then {(w ⟨t.1, by omega⟩).2.2}
  else Set.univ

private lemma par_choice_iff (par : Bool) (α β : Fin 2) :
    (if par then α else 1 - α) = β ↔ par = decide (α = β) := by
  fin_cases α <;> fin_cases β <;> cases par <;> decide

private lemma reconMap_eq_iff {D m : ℕ} (hD : 8 ∣ D) (hm : 1 ≤ m)
    (w : Fin m → CheckerboardState D) (y : Fin (m - 1) → RRSymbol D) (anc : RRAncSpace m D) :
    reconMap D m hD y anc = w ↔
      isValidCheckerboardPath w ∧
      (∀ t : Fin (m - 1), y t ∈ stepYSet hD w t) ∧
      anc.1 = (w ⟨0, hm⟩).1 ∧
      (∀ t : Fin (m - 1), anc.2.1 t ∈ stepParSet w t) ∧
      anc.2.2.1 ∈ (if (w ⟨0, hm⟩).1 = 1 then {(w ⟨0, hm⟩).2} else Set.univ) ∧
      anc.2.2.2 ∈
        (if (w ⟨m - 1, by omega⟩).1 = 0 then {(w ⟨m - 1, by omega⟩).2} else Set.univ) := by
  constructor
  · rintro rfl
    have hw : isValidCheckerboardPath (reconMap D m hD y anc) := reconMap_valid hD y anc
    have href : ∀ t : Fin (m - 1), rrSymbolRefresh (y t) = pathRef (reconMap D m hD y anc) t := by
      intro t
      have hreg := reconMap_fst D m hD y anc ⟨t.1, by omega⟩
      have hreg1 := reconMap_fst D m hD y anc ⟨t.1 + 1, by omega⟩
      have hsucc := regionSeq_succ anc.1 (fun s ↦ rrSymbolRefresh (y s)) t
      rw [← hreg, ← hreg1] at hsucc
      cases hy : rrSymbolRefresh (y t) <;> simp only [hy, Bool.false_eq_true, ↓reduceIte] at hsucc
      · exact ((pathRef_eq_false_iff _ t).mpr hsucc.symm).symm
      · have hdiff : (reconMap D m hD y anc ⟨t.1, by omega⟩).1 ≠
            (reconMap D m hD y anc ⟨t.1 + 1, by omega⟩).1 := by
          rw [hsucc]
          exact (one_sub_fin_two_ne _).symm
        exact ((pathRef_eq_true_iff _ t).mpr hdiff).symm
    have hreg0 : (reconMap D m hD y anc ⟨0, hm⟩).1 = anc.1 := by
      rw [reconMap_fst, regionSeq_zero]
    refine ⟨hw, fun t ↦ ?_, hreg0.symm, fun t ↦ ?_, ?_, ?_⟩
    · dsimp only [stepYSet]
      by_cases hpf : pathRef (reconMap D m hD y anc) t = false
      · simp only [hpf, ↓reduceIte, Set.mem_singleton_iff]
        exact (rrSymbolRefresh_eq_false_iff _).mp ((href t).trans hpf)
      · have hpt : pathRef (reconMap D m hD y anc) t = true := by
          cases hp : pathRef (reconMap D m hD y anc) t <;> simp_all
        have hyt : rrSymbolRefresh (y t) = true := (href t).trans hpt
        simp only [hpt, Bool.true_eq_false, ↓reduceIte]
        split_ifs with hr0
        · have hnext_t := nextRefreshIdx_self (ref := fun s ↦ rrSymbolRefresh (y s)) hyt
          have hprev_t1 := prevRefreshIdx_self (ref := fun s ↦ rrSymbolRefresh (y s)) hyt
          have hrt : regionSeq m anc.1 (fun s ↦ rrSymbolRefresh (y s)) ⟨t.1, by omega⟩ = 0 := by
            rw [regionSeq_eq_path hm _ hreg0.symm (funext href)]
            exact hr0
          have hr1 : regionSeq m anc.1 (fun s ↦ rrSymbolRefresh (y s))
              ⟨t.1 + 1, by omega⟩ = 1 := by
            simp only [regionSeq_succ, hyt, ↓reduceIte, hrt]
            decide
          obtain ⟨⟨⟨a, b⟩, par⟩, hp⟩ := exists_rrSymbolBlockPar_of_refresh hD hyt
          have hv0 : (reconMap D m hD y anc ⟨t.1, by omega⟩).2 = (a, anc.2.1 t) := by
            rw [reconMap_of_zero hD hrt, hnext_t]
            dsimp only
            rw [hp]
          have hv1 : (reconMap D m hD y anc ⟨t.1 + 1, by omega⟩).2 =
              (b, if par then anc.2.1 t else 1 - anc.2.1 t) := by
            have hr1_ne : regionSeq m anc.1 (fun s ↦ rrSymbolRefresh (y s))
                ⟨t.1 + 1, by omega⟩ ≠ 0 := by rw [hr1]; decide
            rw [reconMap_of_ne_zero hD hr1_ne, hprev_t1]
            dsimp only
            rw [hp]
          rw [Set.mem_singleton_iff, ← rrSymbolBlockPar_eq_some_iff, hp, hv0, hv1]
          have hpar_self :
              decide (anc.2.1 t = if par then anc.2.1 t else 1 - anc.2.1 t) = par := by
            cases par
            · exact decide_eq_false (one_sub_fin_two_ne (anc.2.1 t)).symm
            · exact decide_eq_true rfl
          dsimp only
          rw [hpar_self]
        · exact hyt
    · simp only [stepParSet]
      split_ifs with hcond
      · have hyt : rrSymbolRefresh (y t) = true := (href t).trans hcond.1
        have hnext_t := nextRefreshIdx_self (ref := fun s ↦ rrSymbolRefresh (y s)) hyt
        have hrt : regionSeq m anc.1 (fun s ↦ rrSymbolRefresh (y s)) ⟨t.1, by omega⟩ = 0 := by
          rw [regionSeq_eq_path hm _ hreg0.symm (funext href)]
          exact hcond.2
        obtain ⟨⟨⟨a, b⟩, par⟩, hp⟩ := exists_rrSymbolBlockPar_of_refresh hD hyt
        have hv0 : (reconMap D m hD y anc ⟨t.1, by omega⟩).2 = (a, anc.2.1 t) := by
          rw [reconMap_of_zero hD hrt, hnext_t]
          dsimp only
          rw [hp]
        rw [Set.mem_singleton_iff, hv0]
      · trivial
    · split_ifs with hr0
      · have hrt0 : regionSeq m anc.1 (fun s ↦ rrSymbolRefresh (y s)) ⟨0, hm⟩ = 1 := by
          rw [regionSeq_zero]; exact hreg0.symm.trans hr0
        have hrt0_ne : regionSeq m anc.1 (fun s ↦ rrSymbolRefresh (y s)) ⟨0, hm⟩ ≠ 0 := by
          rw [hrt0]; decide
        have hprev0 : prevRefreshIdx (fun s ↦ rrSymbolRefresh (y s)) ⟨0, hm⟩ = none := by
          rw [prevRefreshIdx_eq_none_iff]
          intro s hs
          exact absurd hs (Nat.not_lt_zero s.1)
        have hv0 : (reconMap D m hD y anc ⟨0, hm⟩).2 = anc.2.2.1 := by
          rw [reconMap_of_ne_zero hD hrt0_ne, hprev0]
        rw [Set.mem_singleton_iff, hv0]
      · trivial
    · split_ifs with hrlast
      · have hrt_last : regionSeq m anc.1 (fun s ↦ rrSymbolRefresh (y s))
            ⟨m - 1, by omega⟩ = 0 := by
          rw [regionSeq_eq_path hm _ hreg0.symm (funext href)]
          exact hrlast
        have hnext_last : nextRefreshIdx (fun s ↦ rrSymbolRefresh (y s))
            ⟨m - 1, by omega⟩ = none := by
          rw [nextRefreshIdx_eq_none_iff]
          intro s hs
          dsimp at hs
          omega
        have hvlast : (reconMap D m hD y anc ⟨m - 1, by omega⟩).2 = anc.2.2.2 := by
          rw [reconMap_of_zero hD hrt_last, hnext_last]
        rw [Set.mem_singleton_iff, hvlast]
      · trivial
  · rintro ⟨hw, hy, hr0, hpar, hinit, hend⟩
    have href : (fun s : Fin (m - 1) ↦ rrSymbolRefresh (y s)) = pathRef w := by
      ext t
      have hyt := hy t
      dsimp only [stepYSet] at hyt
      split_ifs at hyt with hpf
      · rw [Set.mem_singleton_iff] at hyt
        rw [hyt, rrSymbolRefresh_inl_noRefresh, hpf]
      · have hpt : pathRef w t = true := by cases hp : pathRef w t <;> simp_all
        rw [Set.mem_singleton_iff] at hyt
        rw [hyt, rrSymbolRefresh_equiv_inr, hpt]
      · exact hyt.trans (by cases hp : pathRef w t <;> simp_all)
    have hreg := regionSeq_eq_path hm w hr0 href
    funext t
    refine Prod.ext ?_ ?_
    · rw [reconMap_fst, hreg t]
    · have hrt := hreg t
      by_cases h0 : regionSeq m anc.1 (fun s ↦ rrSymbolRefresh (y s)) t = 0
      · have hw0 : (w t).1 = 0 := hrt.symm.trans h0
        rw [reconMap_of_zero hD h0]
        cases hnext : nextRefreshIdx (fun s ↦ rrSymbolRefresh (y s)) t with
        | none =>
          have hno : ∀ s : Fin (m - 1), t.1 ≤ s.1 → pathRef w s = false := by
            have hn := (nextRefreshIdx_eq_none_iff _ t).mp hnext
            intro s hts
            exact (congr_fun href s).symm.trans (hn s hts)
          have hconst := valid_path_const_interval hw (m - 1 - t.1) t.1 (m - 1) t.2 (by omega)
            (by omega) fun s hs1 _ ↦ hno s hs1
          have hlast0 : (w ⟨m - 1, by omega⟩).1 = 0 := by
            rw [← hconst]; exact hw0
          simp only [hlast0, ↓reduceIte, Set.mem_singleton_iff] at hend
          dsimp only
          rw [hend, ← hconst]
        | some s =>
          obtain ⟨hts, hsref, hsmin⟩ := nextRefreshIdx_eq_some hnext
          have hsref' : pathRef w s = true := (congr_fun href s).symm.trans hsref
          have hno : ∀ s' : Fin (m - 1), t.1 ≤ s'.1 → s'.1 < s.1 → pathRef w s' = false := by
            intro s' hs't hs's
            by_contra hnot
            have htrue : rrSymbolRefresh (y s') = true := by
              rw [congr_fun href s']; cases hp : pathRef w s' <;> simp_all
            have hle := hsmin s' hs't htrue
            exact absurd hle (not_le.mpr hs's)
          have hconst : w t = w ⟨s.1, by omega⟩ :=
            valid_path_const_interval hw (s.1 - t.1) t.1 s.1 t.2 (by omega) (by omega) hno
          have hs0 : (w ⟨s.1, by omega⟩).1 = 0 := by rw [← hconst]; exact hw0
          have hys := hy s
          have hpars := hpar s
          simp only [stepYSet, hsref', Bool.true_eq_false, ↓reduceIte, hs0] at hys
          simp only [stepParSet, hsref', hs0, and_self, ↓reduceIte, Set.mem_singleton_iff] at hpars
          have hbp : rrSymbolBlockPar hD (y s) = some (((w ⟨s.1, by omega⟩).2.1,
              (w ⟨s.1 + 1, by omega⟩).2.1),
              decide ((w ⟨s.1, by omega⟩).2.2 = (w ⟨s.1 + 1, by omega⟩).2.2)) :=
            (rrSymbolBlockPar_eq_some_iff hD _ _).mpr hys
          dsimp only
          rw [hbp]
          dsimp only
          rw [hconst]
          exact Prod.ext rfl hpars
      · have hw1 : (w t).1 = 1 := by
          rcases fin_two_cases (w t).1 with hz | ho
          · exact absurd (hrt.trans hz) h0
          · exact ho
        rw [reconMap_of_ne_zero hD h0]
        cases hprev : prevRefreshIdx (fun s ↦ rrSymbolRefresh (y s)) t with
        | none =>
          have hno : ∀ s : Fin (m - 1), s.1 < t.1 → pathRef w s = false := by
            have hn := (prevRefreshIdx_eq_none_iff _ t).mp hprev
            intro s hst
            exact (congr_fun href s).symm.trans (hn s hst)
          have hconst := valid_path_const_interval hw t.1 0 t.1 hm t.2 (by omega)
            fun s _ hs2 ↦ hno s hs2
          have h0_1 : (w ⟨0, hm⟩).1 = 1 := by rw [hconst]; exact hw1
          simp only [h0_1, ↓reduceIte, Set.mem_singleton_iff] at hinit
          dsimp only
          rw [hinit, hconst]
        | some s =>
          obtain ⟨hst, hsref, hsmax⟩ := prevRefreshIdx_eq_some hprev
          have hsref' : pathRef w s = true := (congr_fun href s).symm.trans hsref
          have hno : ∀ s' : Fin (m - 1), s.1 + 1 ≤ s'.1 → s'.1 < t.1 → pathRef w s' = false := by
            intro s' hs's hs't
            by_contra hnot
            have htrue : rrSymbolRefresh (y s') = true := by
              rw [congr_fun href s']; cases hp : pathRef w s' <;> simp_all
            have hle := hsmax s' hs't htrue
            exact absurd hle (not_le.mpr hs's)
          have hconst : w ⟨s.1 + 1, by omega⟩ = w t :=
            valid_path_const_interval hw (t.1 - (s.1 + 1)) (s.1 + 1) t.1 (by omega) t.2
              (by omega) hno
          have hs1_1 : (w ⟨s.1 + 1, by omega⟩).1 = 1 := by rw [hconst]; exact hw1
          have hsdiff := (pathRef_eq_true_iff w s).mp hsref'
          have hs0 : (w ⟨s.1, by omega⟩).1 = 0 := by
            rcases fin_two_cases (w ⟨s.1, by omega⟩).1 with hz | ho
            · exact hz
            · exact absurd (ho.trans hs1_1.symm) hsdiff
          have hys := hy s
          have hpars := hpar s
          simp only [stepYSet, hsref', Bool.true_eq_false, ↓reduceIte, hs0] at hys
          simp only [stepParSet, hsref', hs0, and_self, ↓reduceIte, Set.mem_singleton_iff] at hpars
          have hbp : rrSymbolBlockPar hD (y s) = some (((w ⟨s.1, by omega⟩).2.1,
              (w ⟨s.1 + 1, by omega⟩).2.1),
              decide ((w ⟨s.1, by omega⟩).2.2 = (w ⟨s.1 + 1, by omega⟩).2.2)) :=
            (rrSymbolBlockPar_eq_some_iff hD _ _).mpr hys
          dsimp only
          rw [hbp]
          dsimp only
          rw [← hconst, hpars]
          exact Prod.ext rfl ((par_choice_iff _ _ _).mpr rfl)

end PathFibers

/-! ### 2. Crossing balance and exact trajectory reconstruction theorem -/

section ReconstructionTheorem

private lemma region_lr_rl_balance :
    ∀ {n : ℕ} (r : Fin (n + 1) → Fin 2),
      ((Finset.univ.filter fun t : Fin n ↦
          r ⟨t.1, by omega⟩ = 0 ∧ r ⟨t.1 + 1, by omega⟩ = 1).card : ℤ) +
        (if r ⟨0, by omega⟩ = 1 then 1 else 0) +
        (if r ⟨n, by omega⟩ = 0 then 1 else 0) =
      1 + ((Finset.univ.filter fun t : Fin n ↦
          r ⟨t.1, by omega⟩ = 1 ∧ r ⟨t.1 + 1, by omega⟩ = 0).card : ℤ)
  | 0, r => by
    have hz : (⟨0, by omega⟩ : Fin 1) = 0 := rfl
    rcases fin_two_cases (r 0) with h | h <;> simp [hz, h]
  | n + 1, r => by
    let r' : Fin (n + 1) → Fin 2 := fun t ↦ r ⟨t.1, by omega⟩
    have ih := region_lr_rl_balance r'
    dsimp only [r'] at ih
    have hsplit (a b : Fin 2) :
        (Finset.univ.filter fun t : Fin (n + 1) ↦
          r ⟨t.1, by omega⟩ = a ∧ r ⟨t.1 + 1, by omega⟩ = b).card =
        (Finset.univ.filter fun t : Fin n ↦
          r ⟨t.1, by omega⟩ = a ∧ r ⟨t.1 + 1, by omega⟩ = b).card +
          if r ⟨n, by omega⟩ = a ∧ r ⟨n + 1, by omega⟩ = b then 1 else 0 := by
      rw [Finset.card_filter, Fin.sum_univ_castSucc, Finset.card_filter]
      rfl
    rw [hsplit 0 1, hsplit 1 0]
    push_cast
    rcases fin_two_cases (r ⟨n, by omega⟩) with hn | hn <;>
      rcases fin_two_cases (r ⟨n + 1, by omega⟩) with hn1 | hn1 <;>
      simp only [hn, hn1, Fin.isValue, zero_ne_one, one_ne_zero, and_self, and_true, and_false,
        ↓reduceIte] at ih ⊢ <;>
      omega

/-- Exact coupling reconstruction theorem: for every `R, D` satisfying `Assumption1`, every
`m ≥ 1`, every `c` with `|c| ≤ 1`, and every `u` with `|u e| ≤ 1`, pushing forward the i.i.d.
marked product law `Measure.pi (fun _ ↦ rrSymbolMeasure R D c u)` through `reconKernel D m h`
equals `trajectoryLaw (rareRefreshMatrix R D (splitTheta ... c u)) ... m`. -/
theorem reconKernel_comp_pi_eq_trajectoryLaw {R D m : ℕ} (h : Assumption1 R D) (hm : 1 ≤ m)
    {c : ℝ} (hc : |c| ≤ 1) {u : Fin (rrM D) → ℝ} (hu : ∀ e, |u e| ≤ 1) :
    reconKernel D m h ∘ₘ (Measure.pi fun _ : Fin (m - 1) ↦ rrSymbolMeasure R D c u) =
      trajectoryLaw
        (rareRefreshMatrix R D (splitTheta D h.eight_dvd_D c u))
        (isStochasticMatrix_rareRefreshMatrix_of_le h fun e ↦ by
          rw [splitTheta_apply]
          cases (blockSplitEquiv D h.eight_dvd_D).symm e with
          | inl j => exact hc
          | inr j => exact hu j)
        (uniformCheckerboard D) (isProbDist_uniformCheckerboard_of_assumption1 h) m := by
  have _ := neZero_div_four_of_assumption1 h
  have _ := measurableSingletonClass_rrSymbol D
  have _ := isProbabilityMeasure_rrSymbolMeasure h c u
  let θ := splitTheta D h.eight_dvd_D c u
  let P := rareRefreshMatrix R D θ
  have hP : IsStochasticMatrix P := isStochasticMatrix_rareRefreshMatrix_of_le h fun e ↦ by
    rw [show θ e = splitTheta D h.eight_dvd_D c u e from rfl, splitTheta_apply]
    cases (blockSplitEquiv D h.eight_dvd_D).symm e with
    | inl j => exact hc
    | inr j => exact hu j
  have hπ := isProbDist_uniformCheckerboard_of_assumption1 h
  let μY : Measure (Fin (m - 1) → RRSymbol D) :=
    Measure.pi fun _ : Fin (m - 1) ↦ rrSymbolMeasure R D c u
  have hpush : reconKernel D m h ∘ₘ μY =
      (μY.prod (rrAncMeasure m D)).map (Function.uncurry (reconMap D m h.eight_dvd_D)) := by
    ext s hs
    rw [Measure.bind_apply hs (Kernel.aemeasurable _),
      Measure.map_apply Measurable.of_discrete hs, Measure.prod_apply (Measurable.of_discrete hs)]
    refine lintegral_congr fun y ↦ ?_
    rw [reconKernel_apply, Measure.map_apply Measurable.of_discrete hs]
    rfl
  rw [hpush]
  refine Measure.ext_of_singleton fun w ↦ ?_
  rw [Measure.map_apply Measurable.of_discrete (measurableSet_singleton w),
    trajectoryLaw_singleton P hP (uniformCheckerboard D) hπ hm w]
  have hDpos : (0 : ℝ) < D := h.D_pos_real
  have hDne : (D : ℝ) ≠ 0 := hDpos.ne'
  have hRpos : (0 : ℝ) < R := h.R_pos_real
  have hRne : (R : ℝ) ≠ 0 := hRpos.ne'
  have hM_cast : (rrM D : ℝ) = (D : ℝ) ^ 2 / 32 := rrM_cast h.eight_dvd_D
  have hMne : (rrM D : ℝ) ≠ 0 := by rw [hM_cast]; positivity
  by_cases hw : isValidCheckerboardPath w
  · let SY : Fin (m - 1) → Set (RRSymbol D) := stepYSet h.eight_dvd_D w
    let Sr0 : Set (Fin 2) := {(w ⟨0, hm⟩).1}
    let Spar : Fin (m - 1) → Set (Fin 2) := stepParSet w
    let Sinit : Set (Fin (D / 4) × Fin 2) :=
      if (w ⟨0, hm⟩).1 = 1 then {(w ⟨0, hm⟩).2} else Set.univ
    let Send : Set (Fin (D / 4) × Fin 2) :=
      if (w ⟨m - 1, by omega⟩).1 = 0 then {(w ⟨m - 1, by omega⟩).2} else Set.univ
    have hpre : Function.uncurry (reconMap D m h.eight_dvd_D) ⁻¹' {w} =
        (Set.univ.pi SY) ×ˢ (Sr0 ×ˢ (Set.univ.pi Spar) ×ˢ Sinit ×ˢ Send) := by
      ext ⟨y, anc⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.uncurry_apply_pair,
        Set.mem_prod, Set.mem_univ_pi]
      exact (reconMap_eq_iff h.eight_dvd_D hm w y anc).trans
        (by simp only [hw, true_and, SY, Sr0, Spar, Sinit, Send, Set.mem_singleton_iff])
    rw [hpre, Measure.prod_prod, rrAncMeasure_def, Measure.prod_prod, Measure.prod_prod,
      Measure.prod_prod, Measure.pi_pi, Measure.pi_pi]
    let fY : Fin (m - 1) → ℝ := fun t ↦
      if pathRef w t = false then 1 - 1 / (R : ℝ)
      else if (w ⟨t.1, by omega⟩).1 = 0 then
        (1 / (R : ℝ)) * (1 / (2 * (rrM D : ℝ))) *
          (if (w ⟨t.1, by omega⟩).2.2 = (w ⟨t.1 + 1, by omega⟩).2.2 then
            (1 + θ ((w ⟨t.1, by omega⟩).2.1, (w ⟨t.1 + 1, by omega⟩).2.1)) / 2
          else (1 - θ ((w ⟨t.1, by omega⟩).2.1, (w ⟨t.1 + 1, by omega⟩).2.1)) / 2)
      else 1 / (R : ℝ)
    let fPar : Fin (m - 1) → ℝ := fun t ↦
      if pathRef w t = true ∧ (w ⟨t.1, by omega⟩).1 = 0 then 1 / 2 else 1
    let fBal : Fin (m - 1) → ℝ := fun t ↦
      if (w ⟨t.1, by omega⟩).1 = 0 ∧ (w ⟨t.1 + 1, by omega⟩).1 = 1 then 2 / (D : ℝ)
      else if (w ⟨t.1, by omega⟩).1 = 1 ∧ (w ⟨t.1 + 1, by omega⟩).1 = 0 then (D : ℝ) / 2
      else 1
    have hy_meas (t : Fin (m - 1)) :
        rrSymbolMeasure R D c u (SY t) = ENNReal.ofReal (fY t) := by
      dsimp only [SY, stepYSet, fY]
      by_cases hpf : pathRef w t = false
      · simp only [hpf, ↓reduceIte, rrSymbolMeasure_singleton, rrSymbolPMF_inl_noRefresh]
      · have hpt : pathRef w t = true := by cases hp : pathRef w t <;> simp_all
        simp only [hpt, Bool.true_eq_false, ↓reduceIte]
        by_cases hr0 : (w ⟨t.1, by omega⟩).1 = 0
        · simp only [hr0, ↓reduceIte, rrSymbolMeasure_singleton]
          have hbp := (rrSymbolBlockPar_eq_some_iff h.eight_dvd_D
            ((rrSymbolEquiv D h.eight_dvd_D).symm (Sum.inr (((w ⟨t.1, by omega⟩).2.1,
              (w ⟨t.1 + 1, by omega⟩).2.1),
              decide ((w ⟨t.1, by omega⟩).2.2 = (w ⟨t.1 + 1, by omega⟩).2.2)))) _).mpr rfl
          rw [rrSymbolPMF_blockPar h.eight_dvd_D hc hu hbp]
          dsimp only [θ]
          by_cases hpar : (w ⟨t.1, by omega⟩).2.2 = (w ⟨t.1 + 1, by omega⟩).2.2
          · simp [hpar]
          · simp [hpar]
        · simp only [hr0, ↓reduceIte]
          exact rrSymbolMeasure_refresh_true h c u
    have htwo_inv : (2 : ℝ≥0∞)⁻¹ = ENNReal.ofReal (1 / 2) := by
      rw [one_div, ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
    have hpar_meas (t : Fin (m - 1)) :
        unifMeas (Fin 2) (Spar t) = ENNReal.ofReal (fPar t) := by
      dsimp only [Spar, stepParSet, fPar]
      split_ifs
      · rw [unifMeas_singleton, Fintype.card_fin]
        exact htwo_inv
      · rw [measure_univ, ENNReal.ofReal_one]
    have hr0_meas : unifMeas (Fin 2) Sr0 = ENNReal.ofReal (1 / 2) := by
      rw [unifMeas_singleton, Fintype.card_fin]
      exact htwo_inv
    have hhalf_card : ((Fintype.card (Fin (D / 4) × Fin 2) : ℕ) : ℝ) = (D : ℝ) / 2 := by
      rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
      push_cast
      rw [Nat.cast_div h.four_dvd_D (by norm_num)]
      ring
    have hinv_half : ((Fintype.card (Fin (D / 4) × Fin 2) : ℝ≥0∞)⁻¹) =
        ENNReal.ofReal (2 / (D : ℝ)) := by
      rw [← ENNReal.ofReal_natCast, hhalf_card,
        ← ENNReal.ofReal_inv_of_pos (by positivity : 0 < (D : ℝ) / 2), inv_div]
    have hinit_meas : unifMeas (Fin (D / 4) × Fin 2) Sinit =
        ENNReal.ofReal (if (w ⟨0, hm⟩).1 = 1 then 2 / (D : ℝ) else 1) := by
      dsimp only [Sinit]
      split_ifs
      · rw [unifMeas_singleton, hinv_half]
      · rw [measure_univ, ENNReal.ofReal_one]
    have hend_meas : unifMeas (Fin (D / 4) × Fin 2) Send =
        ENNReal.ofReal (if (w ⟨m - 1, by omega⟩).1 = 0 then 2 / (D : ℝ) else 1) := by
      dsimp only [Send]
      split_ifs
      · rw [unifMeas_singleton, hinv_half]
      · rw [measure_univ, ENNReal.ofReal_one]
    have hy_nn (t : Fin (m - 1)) : 0 ≤ fY t := by
      have hθ : |θ ((w ⟨t.1, by omega⟩).2.1, (w ⟨t.1 + 1, by omega⟩).2.1)| ≤ 1 := by
        rw [show θ = splitTheta D h.eight_dvd_D c u from rfl, splitTheta_apply]
        cases (blockSplitEquiv D h.eight_dvd_D).symm _ with
        | inl j => exact hc
        | inr j => exact hu j
      have hθb := abs_le.mp hθ
      have hR1 : (100 : ℝ) ≤ R := h.R_ge_hundred_real
      have h1R : 0 ≤ 1 - 1 / (R : ℝ) := by rw [sub_nonneg, div_le_one hRpos]; linarith
      have h1R_inv : 0 ≤ 1 / (R : ℝ) := by positivity
      have hcoef : 0 ≤ (1 / (R : ℝ)) * (1 / (2 * (rrM D : ℝ))) := by positivity
      dsimp only [fY]
      split_ifs <;> nlinarith
    have hpar_nn (t : Fin (m - 1)) : 0 ≤ fPar t := by
      dsimp only [fPar]
      split_ifs <;> norm_num
    simp_rw [hy_meas, hpar_meas, hr0_meas, hinit_meas, hend_meas]
    rw [← ENNReal.ofReal_prod_of_nonneg (fun t _ ↦ hy_nn t),
      ← ENNReal.ofReal_prod_of_nonneg (fun t _ ↦ hpar_nn t),
      ← ENNReal.ofReal_mul (by split_ifs <;> positivity),
      ← ENNReal.ofReal_mul (prod_nonneg fun t _ ↦ hpar_nn t),
      ← ENNReal.ofReal_mul (by norm_num),
      ← ENNReal.ofReal_mul (prod_nonneg fun t _ ↦ hy_nn t)]
    congr 1
    let kLR : ℕ := (Finset.univ.filter fun t : Fin (m - 1) ↦
      (w ⟨t.1, by omega⟩).1 = 0 ∧ (w ⟨t.1 + 1, by omega⟩).1 = 1).card
    let kRL : ℕ := (Finset.univ.filter fun t : Fin (m - 1) ↦
      (w ⟨t.1, by omega⟩).1 = 1 ∧ (w ⟨t.1 + 1, by omega⟩).1 = 0).card
    let i0 : ℕ := if (w ⟨0, hm⟩).1 = 1 then 1 else 0
    let il : ℕ := if (w ⟨m - 1, by omega⟩).1 = 0 then 1 else 0
    have hbal : (kLR : ℤ) + (i0 : ℤ) + (il : ℤ) = 1 + (kRL : ℤ) := by
      dsimp only [kLR, kRL, i0, il]
      obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0)
      subst hn
      simp only [Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact region_lr_rl_balance (fun i : Fin (n + 1) ↦ (w i).1)
    have hstep_rel (t : Fin (m - 1)) :
        fY t * fPar t = P (w ⟨t.1, by omega⟩) (w ⟨t.1 + 1, by omega⟩) * fBal t := by
      have href_iff := pathRef_eq_false_iff w t
      dsimp only [fY, fPar, fBal]
      by_cases hr_eq : (w ⟨t.1, by omega⟩).1 = (w ⟨t.1 + 1, by omega⟩).1
      · have hpf : pathRef w t = false := href_iff.mpr hr_eq
        have hv_eq : (w ⟨t.1, by omega⟩).2 = (w ⟨t.1 + 1, by omega⟩).2 := hw t hr_eq
        simp only [hpf, Bool.false_eq_true, false_and, ↓reduceIte, mul_one]
        have hPeq : P (w ⟨t.1, by omega⟩) (w ⟨t.1 + 1, by omega⟩) = 1 - 1 / (R : ℝ) := by
          dsimp only [P]
          simp only [rareRefreshMatrix_apply, hr_eq, ↓reduceIte, hv_eq]
        rcases fin_two_cases (w ⟨t.1, by omega⟩).1 with ha | ha <;>
          rcases fin_two_cases (w ⟨t.1 + 1, by omega⟩).1 with hb | hb <;>
          simp [ha, hb, hPeq] at hr_eq ⊢
      · have hpt : pathRef w t = true := by
          cases hp : pathRef w t with
          | false => exact absurd (href_iff.mp hp) hr_eq
          | true => rfl
        simp only [hpt, Bool.true_eq_false, ↓reduceIte, true_and]
        rcases fin_two_cases (w ⟨t.1, by omega⟩).1 with ha | ha <;>
          rcases fin_two_cases (w ⟨t.1 + 1, by omega⟩).1 with hb | hb
        · exact absurd (ha.trans hb.symm) hr_eq
        · have hfbal : (if (w ⟨t.1, by omega⟩).1 = 0 ∧ (w ⟨t.1 + 1, by omega⟩).1 = 1 then
              2 / (D : ℝ) else if (w ⟨t.1, by omega⟩).1 = 1 ∧ (w ⟨t.1 + 1, by omega⟩).1 = 0 then
              (D : ℝ) / 2 else 1) = 2 / (D : ℝ) := by simp [ha, hb]
          rw [hfbal]
          simp only [ha, ↓reduceIte]
          have hPeq : P (w ⟨t.1, by omega⟩) (w ⟨t.1 + 1, by omega⟩) =
              (1 / (R : ℝ)) * ((if (w ⟨t.1, by omega⟩).2.2 = (w ⟨t.1 + 1, by omega⟩).2.2 then
                1 + θ ((w ⟨t.1, by omega⟩).2.1, (w ⟨t.1 + 1, by omega⟩).2.1)
              else 1 - θ ((w ⟨t.1, by omega⟩).2.1, (w ⟨t.1 + 1, by omega⟩).2.1)) /
                ((D : ℝ) / 2)) := by
            dsimp only [P]
            simp only [rareRefreshMatrix_apply, ha, hb, Fin.isValue, zero_ne_one, ↓reduceIte,
              checkerboardLeftRightKernel_apply]
          rw [hPeq, hM_cast]
          split_ifs <;> field_simp <;> ring
        · have hfbal : (if (w ⟨t.1, by omega⟩).1 = 0 ∧ (w ⟨t.1 + 1, by omega⟩).1 = 1 then
              2 / (D : ℝ) else if (w ⟨t.1, by omega⟩).1 = 1 ∧ (w ⟨t.1 + 1, by omega⟩).1 = 0 then
              (D : ℝ) / 2 else 1) = (D : ℝ) / 2 := by simp [ha, hb]
          rw [hfbal]
          simp only [ha, Fin.isValue, one_ne_zero, ↓reduceIte, mul_one]
          have hPeq : P (w ⟨t.1, by omega⟩) (w ⟨t.1 + 1, by omega⟩) =
              (1 / (R : ℝ)) * (2 / (D : ℝ)) := by
            dsimp only [P]
            simp only [rareRefreshMatrix_apply, ha, hb, Fin.isValue, one_ne_zero, ↓reduceIte]
          rw [hPeq]
          field_simp
        · exact absurd (ha.trans hb.symm) hr_eq
    have hprod_split :
        (∏ t : Fin (m - 1), fY t) * ((1 / 2 : ℝ) * ((∏ t : Fin (m - 1), fPar t) *
          ((if (w ⟨0, hm⟩).1 = 1 then 2 / (D : ℝ) else 1) *
            (if (w ⟨m - 1, by omega⟩).1 = 0 then 2 / (D : ℝ) else 1)))) =
        (1 / 2 : ℝ) * (2 / (D : ℝ)) ^ i0 * (2 / (D : ℝ)) ^ il *
          ∏ t : Fin (m - 1), (P (w ⟨t.1, by omega⟩) (w ⟨t.1 + 1, by omega⟩) * fBal t) := by
      have hi0 : (if (w ⟨0, hm⟩).1 = 1 then (2 / (D : ℝ)) else 1) = (2 / (D : ℝ)) ^ i0 := by
        dsimp only [i0]; split_ifs <;> simp
      have hil : (if (w ⟨m - 1, by omega⟩).1 = 0 then (2 / (D : ℝ)) else 1) =
          (2 / (D : ℝ)) ^ il := by
        dsimp only [il]; split_ifs <;> simp
      have hfp : (∏ t : Fin (m - 1), fY t) * (∏ t : Fin (m - 1), fPar t) =
          ∏ t : Fin (m - 1), (P (w ⟨t.1, by omega⟩) (w ⟨t.1 + 1, by omega⟩) * fBal t) := by
        rw [← Finset.prod_mul_distrib]
        exact Finset.prod_congr rfl fun t _ ↦ hstep_rel t
      rw [hi0, hil, ← hfp]
      ring
    rw [hprod_split, Finset.prod_mul_distrib]
    have hfac_prod : (∏ t : Fin (m - 1), fBal t) =
        (2 / (D : ℝ)) ^ kLR * ((D : ℝ) / 2) ^ kRL := by
      have hterm (t : Fin (m - 1)) : fBal t =
          (if (w ⟨t.1, by omega⟩).1 = 0 ∧ (w ⟨t.1 + 1, by omega⟩).1 = 1 then 2 / (D : ℝ) else 1) *
          (if (w ⟨t.1, by omega⟩).1 = 1 ∧ (w ⟨t.1 + 1, by omega⟩).1 = 0 then (D : ℝ) / 2
            else 1) := by
        dsimp only [fBal]
        split_ifs with h1 h2 <;> simp_all
      have hterm1 (p : Fin (m - 1) → Prop) [DecidablePred p] (v : ℝ) :
          (∏ t : Fin (m - 1), if p t then v else 1) = v ^ (Finset.univ.filter p).card := by
        rw [Finset.prod_ite, Finset.prod_const, Finset.prod_eq_one (fun _ _ ↦ rfl), mul_one]
      simp_rw [hterm, Finset.prod_mul_distrib, hterm1]
      rfl
    have hpow_bal : (1 / 2 : ℝ) * (2 / (D : ℝ)) ^ i0 * (2 / (D : ℝ)) ^ il *
        ((2 / (D : ℝ)) ^ kLR * ((D : ℝ) / 2) ^ kRL) = 1 / (D : ℝ) := by
      have h2D_z : (2 / (D : ℝ)) ^ ((kLR : ℤ) + (i0 : ℤ) + (il : ℤ)) =
          (2 / (D : ℝ)) ^ (1 + (kRL : ℤ)) := congrArg (fun z : ℤ ↦ (2 / (D : ℝ)) ^ z) hbal
      have hne : (2 / (D : ℝ)) ≠ 0 := by positivity
      rw [zpow_add₀ hne, zpow_add₀ hne, zpow_add₀ hne, zpow_one, zpow_natCast, zpow_natCast,
        zpow_natCast, zpow_natCast] at h2D_z
      have hinv : ((D : ℝ) / 2) ^ kRL = ((2 / (D : ℝ)) ^ kRL)⁻¹ := by
        rw [← inv_pow, inv_div]
      calc (1 / 2 : ℝ) * (2 / (D : ℝ)) ^ i0 * (2 / (D : ℝ)) ^ il *
            ((2 / (D : ℝ)) ^ kLR * ((D : ℝ) / 2) ^ kRL)
          = (1 / 2 : ℝ) * ((2 / (D : ℝ)) ^ kLR * (2 / (D : ℝ)) ^ i0 * (2 / (D : ℝ)) ^ il) *
              ((2 / (D : ℝ)) ^ kRL)⁻¹ := by rw [hinv]; ring
        _ = (1 / 2 : ℝ) * ((2 / (D : ℝ)) * (2 / (D : ℝ)) ^ kRL) *
              ((2 / (D : ℝ)) ^ kRL)⁻¹ := by rw [h2D_z]
        _ = (1 / 2 : ℝ) * (2 / (D : ℝ)) *
              ((2 / (D : ℝ)) ^ kRL * ((2 / (D : ℝ)) ^ kRL)⁻¹) := by ring
        _ = 1 / (D : ℝ) := by rw [mul_inv_cancel₀ (pow_ne_zero _ hne)]; ring
    calc (1 / 2 : ℝ) * (2 / (D : ℝ)) ^ i0 * (2 / (D : ℝ)) ^ il *
          ((∏ t : Fin (m - 1), P (w ⟨t.1, by omega⟩) (w ⟨t.1 + 1, by omega⟩)) *
            ∏ t : Fin (m - 1), fBal t)
        = ((1 / 2 : ℝ) * (2 / (D : ℝ)) ^ i0 * (2 / (D : ℝ)) ^ il *
            ((2 / (D : ℝ)) ^ kLR * ((D : ℝ) / 2) ^ kRL)) *
            ∏ t : Fin (m - 1), P (w ⟨t.1, by omega⟩) (w ⟨t.1 + 1, by omega⟩) := by
          rw [hfac_prod]; ring
      _ = uniformCheckerboard D (w ⟨0, hm⟩) *
            ∏ t : Fin (m - 1), P (w ⟨t.1, by omega⟩) (w ⟨t.1 + 1, by omega⟩) := by
          rw [hpow_bal, uniformCheckerboard_apply]
  · simp only [isValidCheckerboardPath, not_forall] at hw
    rcases hw with ⟨t, hr_eq, hv_ne⟩
    have hpre_empty : Function.uncurry (reconMap D m h.eight_dvd_D) ⁻¹' {w} = ∅ := by
      ext ⟨y, anc⟩
      simp only [Set.mem_preimage, Set.mem_singleton_iff, Function.uncurry_apply_pair,
        Set.mem_empty_iff_false, iff_false]
      intro hmem
      have hv := (reconMap_valid h.eight_dvd_D y anc) t
      rw [hmem] at hv
      exact hv_ne (hv hr_eq)
    have hP0 : P (w ⟨t.1, by omega⟩) (w ⟨t.1 + 1, by omega⟩) = 0 := by
      dsimp only [P]
      simp only [rareRefreshMatrix_apply, hr_eq, ↓reduceIte, hv_ne]
    have hprod0 : ∏ i : Fin (m - 1), P (w ⟨i.1, by omega⟩) (w ⟨i.1 + 1, by omega⟩) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ t) hP0
    rw [hpre_empty, measure_empty, hprod0, mul_zero, ENNReal.ofReal_zero]

end ReconstructionTheorem

end Papers.arxiv_2610_10860
