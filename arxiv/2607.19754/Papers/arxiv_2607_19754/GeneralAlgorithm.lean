module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grittin Nuntasombat, Nattawut Phetmak,
   Jittat Fakcharoenphol, "Robust Bichromatic Classification in 3D Using Planes and Slices",
   arXiv:2607.19754, https://arxiv.org/abs/2607.19754, DOI:
   https://doi.org/10.1109/ECTI-CON64996.2025.11100624. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19754.PencilSweep
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# General `O(n⁶)` Algorithm for Wedge and Diwedge Classifiers (Section 3.3, Theorem 3.6)

This module proves Theorem 3.6 of Nuntasombat, Phetmak, and Fakcharoenphol,
*Robust Bichromatic Classification in 3D Using Planes and Slices* (`arXiv:2607.19754`, Section 3.3,
`main.tex:769-782`), unconditionally for arbitrary finite nodup point sets `R, B ⊆ ℝ³`.

## Main definitions

- `solveWedgeT`: step-counted `TimeM ℕ` algorithm returning an optimal `WedgeClassifier`.
- `solveDiwedgeT`: step-counted `TimeM ℕ` algorithm returning an optimal `DiwedgeClassifier`.

## Main results

- `theorem_3_6_wedge`: `solveWedgeT` returns an `IsOptimalClassifier WedgeClassifier.region` in
  `O(n⁶)` Real-RAM ticks (`main.tex:779-781`).
- `theorem_3_6_diwedge`: `solveDiwedgeT` returns an `IsOptimalClassifier DiwedgeClassifier.region`
  in `O(n⁶)` Real-RAM ticks (`main.tex:779-781`).
-/

public section

namespace Papers.arxiv_2607_19754

open Cslib.Algorithms.Lean

/-! ## Top-Level `O(n⁶)` Solvers and Theorem 3.6 -/

private noncomputable def sweepPencilsT (isDiwedge : Bool) (mode : OutlierMode)
    (R B : List Point3) (h₂ : Plane3) :
    (Option Plane3 × ℕ) → List PencilData → TimeM ℕ (Option Plane3 × ℕ)
  | acc, [] => stepT 1 acc
  | acc, pd :: pds => do
    TimeM.tick 1
    let acc' ← sweepPencilT isDiwedge mode R B h₂ acc pd
    sweepPencilsT isDiwedge mode R B h₂ acc' pds

private theorem ret_sweepPencilsT (isDiwedge : Bool) (mode : OutlierMode)
    (R B : List Point3) (h₂ : Plane3) (acc : Option Plane3 × ℕ) (pds : List PencilData) :
    (sweepPencilsT isDiwedge mode R B h₂ acc pds).ret =
      (foldlT (fun cur pd ↦ sweepPencilT isDiwedge mode R B h₂ cur pd) acc pds).ret := by
  rw [ret_foldlT]
  induction pds generalizing acc with
  | nil => simp [sweepPencilsT]
  | cons pd pds ih => simp [sweepPencilsT, ih]

private theorem time_sweepPencilsT_le (isDiwedge : Bool) (mode : OutlierMode)
    (R B : List Point3) (h₂ : Plane3) (acc : Option Plane3 × ℕ) (pds : List PencilData)
    (hpds : ∀ pd ∈ pds, pd.constPts.length + pd.events.length = R.length + B.length) :
    (sweepPencilsT isDiwedge mode R B h₂ acc pds).time ≤
      pds.length * (20 * (R.length + B.length) + 21) + 1 := by
  induction pds generalizing acc with
  | nil => simp [sweepPencilsT]
  | cons pd pds ih =>
    simp only [sweepPencilsT, TimeM.time_bind, TimeM.time_tick, List.length_cons]
    have h1 := time_sweepPencilT_le isDiwedge mode R B h₂ acc pd (hpds pd List.mem_cons_self)
    have h2 := ih (sweepPencilT isDiwedge mode R B h₂ acc pd).ret
      (fun x hx ↦ hpds x (List.mem_cons_of_mem pd hx))
    nlinarith

/-- Exact `O(n⁶)` algorithm finding an optimal `WedgeClassifier` for any `mode` and any finite
nodup point lists `R, B` (`main.tex:779-781`). -/
public noncomputable def solveWedgeT (mode : OutlierMode) (R B : List Point3) :
    TimeM ℕ WedgeClassifier := do
  let P := R ++ B
  let pts := R.map (fun r ↦ (true, r)) ++ B.map (fun b ↦ (false, b))
  let arr := pts.toArray
  let w0 ← fallbackWedgeT mode R B
  let s0 ← evalWedgeT mode R B w0
  let initScore := s0.getD (R.length + B.length)
  let col ← collinearPlanesT P
  let wCol : WedgeClassifier := ⟨col.1, col.1⟩
  let sCol ← evalWedgeT mode R B wCol
  let best0 : WedgeClassifier × ℕ := match sCol with
    | none => (w0, initScore)
    | some sc => if sc < initScore then (wCol, sc) else (w0, initScore)
  let cands ← candPlanesT P
  let pencils ← buildAllPencilsT P pts arr
  let bestFinal ← foldlT (fun (best : WedgeClassifier × ℕ) (h₂ : Plane3) ↦ do
    let sw ← sweepPencilsT false mode R B h₂ (none, best.2) pencils
    TimeM.tick 1
    match sw.1 with
    | some h₁ => pure (WedgeClassifier.mk h₁ h₂, sw.2)
    | none => pure best) best0 cands
  pure bestFinal.1

private noncomputable def tryColDiwedgeT (mode : OutlierMode) (R B : List Point3)
    (col : Plane3 × Plane3) (d0 : DiwedgeClassifier) (initScore : ℕ) :
    TimeM ℕ (DiwedgeClassifier × ℕ) := by
  classical
  exact if hne : col.1.closedHalfspace ≠ col.2.closedHalfspace then do
    let dCol : DiwedgeClassifier := ⟨col.1, col.2, hne⟩
    let sCol ← evalDiwedgeT mode R B dCol
    TimeM.tick 1
    match sCol with
    | none => pure (d0, initScore)
    | some sc => pure (if sc < initScore then (dCol, sc) else (d0, initScore))
  else
    stepT 1 (d0, initScore)

private theorem time_tryColDiwedgeT_le (mode : OutlierMode) (R B : List Point3)
    (col : Plane3 × Plane3) (d0 : DiwedgeClassifier) (initScore : ℕ) :
    (tryColDiwedgeT mode R B col d0 initScore).time ≤ 2 * (R.length + B.length) + 4 := by
  classical
  unfold tryColDiwedgeT
  split_ifs with hne
  · simp only [TimeM.time_bind, TimeM.time_tick]
    have h1 := time_evalDiwedgeT_le mode R B ⟨col.1, col.2, hne⟩
    have h2 : ∀ o : Option ℕ,
        (match o with
        | none => (pure (d0, initScore) : TimeM ℕ (DiwedgeClassifier × ℕ))
        | some sc =>
          pure (if sc < initScore then (⟨col.1, col.2, hne⟩, sc)
            else (d0, initScore))).time = 0 := by
      intro o; cases o <;> simp
    rw [h2]; omega
  · simp

private theorem ret_tryColDiwedgeT_of_ne (mode : OutlierMode) (R B : List Point3)
    (col : Plane3 × Plane3) (hne : col.1.closedHalfspace ≠ col.2.closedHalfspace)
    (d0 : DiwedgeClassifier) (initScore : ℕ) :
    let dCol : DiwedgeClassifier := ⟨col.1, col.2, hne⟩
    (tryColDiwedgeT mode R B col d0 initScore).ret =
      match (evalDiwedgeT mode R B dCol).ret with
      | none => (d0, initScore)
      | some sc => if sc < initScore then (dCol, sc) else (d0, initScore) := by
  classical
  unfold tryColDiwedgeT
  split_ifs
  simp only [TimeM.ret_bind]
  cases (evalDiwedgeT mode R B ⟨col.1, col.2, hne⟩).ret <;> rfl

/-- Exact `O(n⁶)` algorithm finding an optimal `DiwedgeClassifier` for any `mode` and any finite
nodup point lists `R, B` (`main.tex:779-781`). -/
public noncomputable def solveDiwedgeT (mode : OutlierMode) (R B : List Point3) :
    TimeM ℕ DiwedgeClassifier := by
  classical
  exact do
    let P := R ++ B
    let pts := R.map (fun r ↦ (true, r)) ++ B.map (fun b ↦ (false, b))
    let arr := pts.toArray
    let d0 ← fallbackDiwedgeT mode R B
    let s0 ← evalDiwedgeT mode R B d0
    let initScore := s0.getD (R.length + B.length)
    let col ← collinearPlanesT P
    let best0 ← tryColDiwedgeT mode R B col d0 initScore
    let cands ← candPlanesT P
    let pencils ← buildAllPencilsT P pts arr
    let bestFinal ← foldlT (fun (best : DiwedgeClassifier × ℕ) (h₂ : Plane3) ↦ do
      let sw ← sweepPencilsT true mode R B h₂ (none, best.2) pencils
      TimeM.tick 1
      match sw.1 with
      | some h₁ =>
        if hne : h₁.closedHalfspace ≠ h₂.closedHalfspace then
          pure (DiwedgeClassifier.mk h₁ h₂ hne, sw.2)
        else
          pure best
      | none => pure best) best0 cands
    pure bestFinal.1

/-- **Theorem 3.6 (Wedge, `O(n⁶)`)** (`main.tex:779-781`): for any outlier minimization mode and
any finite nodup point sets `R, B ⊆ ℝ³` (`n = |R| + |B|`), `solveWedgeT` computes an optimal wedge
classifier in `O(n⁶)` Real-RAM ticks (`≤ 200 * (n⁶ + 1)`). -/
public theorem theorem_3_6_wedge (mode : OutlierMode) (R B : List Point3)
    (hR : R.Nodup) (hB : B.Nodup) :
    IsOptimalClassifier WedgeClassifier.region mode R.toFinset B.toFinset
      (solveWedgeT mode R B).ret ∧
    (solveWedgeT mode R B).time ≤ 200 * ((R.length + B.length) ^ 6 + 1) := by
  classical
  let P := R ++ B
  let n := R.length + B.length
  let pts := R.map (fun r ↦ (true, r)) ++ B.map (fun b ↦ (false, b))
  have hP_len : P.length = n := List.length_append
  have hpts_len : pts.length = n := by simp [pts, n]
  have hP_fin : R.toFinset ∪ B.toFinset = P.toFinset := by
    ext x; simp [P]
  -- Prove correctness first.
  have hcorrect : IsOptimalClassifier WedgeClassifier.region mode R.toFinset B.toFinset
      (solveWedgeT mode R B).ret := by
    unfold solveWedgeT
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    set w0 := (fallbackWedgeT mode R B).ret
    have hw0_feas : IsFeasibleFor mode R.toFinset B.toFinset w0.region :=
      fallbackWedgeT_feasible mode R B
    have hs0_eq : (evalWedgeT mode R B w0).ret =
        some (outlierScore mode R.toFinset B.toFinset w0.region) := by
      rw [evalWedgeT_spec mode hR hB, exactRegionScore_eq_some_iff]
      exact ⟨hw0_feas, rfl⟩
    set col := (collinearPlanesT P).ret
    set wCol : WedgeClassifier := ⟨col.1, col.1⟩
    set initScore := (evalWedgeT mode R B w0).ret.getD (R.length + B.length)
    have hinit_eq : initScore = outlierScore mode R.toFinset B.toFinset w0.region := by
      simp [initScore, hs0_eq]
    set best0 : WedgeClassifier × ℕ := match (evalWedgeT mode R B wCol).ret with
      | none => (w0, initScore)
      | some sc => if sc < initScore then (wCol, sc) else (w0, initScore)
    have hbest0_ok : IsFeasibleFor mode R.toFinset B.toFinset best0.1.region ∧
        outlierScore mode R.toFinset B.toFinset best0.1.region = best0.2 ∧
        (∀ s, (evalWedgeT mode R B wCol).ret = some s → best0.2 ≤ s) := by
      dsimp only [best0]
      cases hsc : (evalWedgeT mode R B wCol).ret with
      | none => exact ⟨hw0_feas, hinit_eq.symm, fun _ h ↦ by cases h⟩
      | some sc =>
        have hwCol_spec := evalWedgeT_spec mode hR hB wCol
        rw [hsc] at hwCol_spec
        rcases exactRegionScore_eq_some_iff.mp hwCol_spec.symm with ⟨hfc, hsc_val⟩
        by_cases hlt : sc < initScore
        · simp only [hlt, ↓reduceIte]
          exact ⟨hfc, hsc_val, fun s h ↦ by cases h; exact le_rfl⟩
        · simp only [hlt, ↓reduceIte]
          exact ⟨hw0_feas, hinit_eq.symm, fun s h ↦ by cases h; omega⟩
    set cands := (candPlanesT P).ret
    set pencils := (buildAllPencilsT P pts pts.toArray).ret
    have hpencils_spec := buildAllPencilsT_spec P pts
    have hfold_outer : ∀ (cs : List Plane3) (b : WedgeClassifier × ℕ),
        IsFeasibleFor mode R.toFinset B.toFinset b.1.region →
        outlierScore mode R.toFinset B.toFinset b.1.region = b.2 →
        let res := (foldlT (fun (best : WedgeClassifier × ℕ) (h₂ : Plane3) ↦ do
          let sw ← sweepPencilsT false mode R B h₂ (none, best.2) pencils
          TimeM.tick 1
          match sw.1 with
          | some h₁ => pure (WedgeClassifier.mk h₁ h₂, sw.2)
          | none => pure best) b cs).ret
        IsFeasibleFor mode R.toFinset B.toFinset res.1.region ∧
        outlierScore mode R.toFinset B.toFinset res.1.region = res.2 ∧
        res.2 ≤ b.2 ∧
        (∀ h₂ ∈ cs, ∀ pd ∈ pencils,
          (let hV : Plane3 := ⟨pd.v, inner ℝ pd.v pd.p₁, pd.hv⟩
           (∀ s, exactPlaneScore false mode R B h₂ hV = some s → res.2 ≤ s) ∧
           (∀ s, exactPlaneScore false mode R B h₂ hV.neg = some s → res.2 ≤ s)) ∧
          (∀ e ∈ pd.events,
            let nT := pd.u + e.t • pd.v
            let hT : Plane3 := ⟨nT, inner ℝ nT pd.p₁, add_smul_ortho_ne_zero pd.hu pd.huv e.t⟩
            (∀ s, exactPlaneScore false mode R B h₂ hT = some s → res.2 ≤ s) ∧
            (∀ s, exactPlaneScore false mode R B h₂ hT.neg = some s → res.2 ≤ s))) := by
      intro cs
      induction cs with
      | nil =>
        intro b hf hsc
        simp only [ret_foldlT, List.foldl_nil]
        exact ⟨hf, hsc, le_rfl, fun _ h ↦ by simp at h⟩
      | cons h₂ cs ih =>
        intro b hf hsc
        rw [ret_foldlT]
        simp only [List.foldl_cons, TimeM.ret_bind]
        have hsw := foldl_sweepPencilT_spec false mode hR hB h₂ pencils hpencils_spec.2.1
          (none, b.2) (fun _ h ↦ by cases h)
        rw [← ret_sweepPencilsT] at hsw
        set sw := (sweepPencilsT false mode R B h₂ (none, b.2) pencils).ret
        have hmatch_ret : (match sw.1 with
            | some h₁ => (pure (WedgeClassifier.mk h₁ h₂, sw.2) : TimeM ℕ (WedgeClassifier × ℕ))
            | none => pure b).ret =
            match sw.1 with | some h₁ => (WedgeClassifier.mk h₁ h₂, sw.2) | none => b := by
          cases sw.1 <;> rfl
        rw [hmatch_ret]
        set b' : WedgeClassifier × ℕ :=
          match sw.1 with | some h₁ => (WedgeClassifier.mk h₁ h₂, sw.2) | none => b
        have hb'_ok : IsFeasibleFor mode R.toFinset B.toFinset b'.1.region ∧
            outlierScore mode R.toFinset B.toFinset b'.1.region = b'.2 ∧
            b'.2 ≤ sw.2 ∧ b'.2 ≤ b.2 := by
          dsimp only [b']
          cases hsw1 : sw.1 with
          | none =>
            have heq_sc : sw.2 = b.2 := (hsw.2.1 hsw1).1
            exact ⟨hf, hsc, heq_sc.ge, le_rfl⟩
          | some h₁ =>
            have hex := hsw.2.2.1 h₁ hsw1
            rw [exactPlaneScore_false, exactRegionScore_eq_some_iff] at hex
            exact ⟨hex.1, hex.2, le_rfl, hsw.1⟩
        have hrec := ih b' hb'_ok.1 hb'_ok.2.1
        rw [ret_foldlT] at hrec
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1.trans hb'_ok.2.2.2, fun h hmem pd hpd ↦ ?_⟩
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · have htrans : ∀ s, sw.2 ≤ s →
              (cs.foldl (fun best h₂ ↦ (do
                let sw ← sweepPencilsT false mode R B h₂ (none, best.2) pencils
                TimeM.tick 1
                match sw.1 with
                | some h₁ => pure (WedgeClassifier.mk h₁ h₂, sw.2)
                | none => pure best).ret) b').2
              ≤ s :=
            fun s hs ↦ (hrec.2.2.1.trans hb'_ok.2.2.1).trans hs
          have hp := hsw.2.2.2 pd hpd
          exact ⟨⟨fun s hs ↦ htrans s (hp.1.1 s hs), fun s hs ↦ htrans s (hp.1.2 s hs)⟩,
            fun e he ↦ ⟨fun s hs ↦ htrans s ((hp.2 e he).1 s hs),
              fun s hs ↦ htrans s ((hp.2 e he).2 s hs)⟩⟩
        · exact hrec.2.2.2 h hmem' pd hpd
    have hfin := hfold_outer cands best0 hbest0_ok.1 hbest0_ok.2.1
    rw [isOptimalClassifier_iff]
    refine ⟨hfin.1, fun w' hw' ↦ ?_⟩
    rw [hfin.2.1]
    rcases exists_optimalClassifier WedgeClassifier.region mode R.toFinset B.toFinset ⟨w', hw'⟩ with
      ⟨wOpt, hwOpt⟩
    refine le_trans ?_ (hwOpt.le_of_feasible w' hw')
    by_cases hnc : ∃ a ∈ R.toFinset ∪ B.toFinset, ∃ b ∈ R.toFinset ∪ B.toFinset,
        ∃ c ∈ R.toFinset ∪ B.toFinset, cross3 (b - a) (c - a) ≠ 0
    · -- Non-collinear case: tighten BOTH `wOpt.h₁` and `wOpt.h₂` to 3 non-collinear points of `P`!
      rcases tighten_plane_noncollinear (R.toFinset ∪ B.toFinset) hnc wOpt.h₁ with
        ⟨h₁', hsp1, p₁, hp₁, p₂, hp₂, p₃, hp₃, h1on1, h2on1, h3on1, hcr1⟩
      have hout1 := hsp1.wedge_left_outliers_le (h₂ := wOpt.h₂)
      have hwOpt1 : IsOptimalClassifier WedgeClassifier.region mode R.toFinset B.toFinset
          ⟨h₁', wOpt.h₂⟩ := isOptimalClassifier_of_le hwOpt hout1.1 hout1.2
      rcases tighten_plane_noncollinear (R.toFinset ∪ B.toFinset) hnc wOpt.h₂ with
        ⟨h₂', hsp2, q₁, hq₁, q₂, hq₂, q₃, hq₃, h1on2, h2on2, h3on2, hcr2⟩
      have hout2 := hsp2.wedge_right_outliers_le (h₁ := h₁')
      have hwOpt2 : IsOptimalClassifier WedgeClassifier.region mode R.toFinset B.toFinset
          ⟨h₁', h₂'⟩ := isOptimalClassifier_of_le hwOpt1 hout2.1 hout2.2
      have hscore_eq : outlierScore mode R.toFinset B.toFinset (WedgeClassifier.mk h₁' h₂').region =
          outlierScore mode R.toFinset B.toFinset wOpt.region :=
        le_antisymm (hwOpt2.le_of_feasible wOpt hwOpt.feasible)
          (hwOpt.le_of_feasible ⟨h₁', h₂'⟩ hwOpt2.feasible)
      rw [← hscore_eq]
      -- Find `h₂_cand ∈ cands` with `h₂'.closedHalfspace = h₂_cand.closedHalfspace`.
      have hq1P : q₁ ∈ P := by rw [hP_fin, List.mem_toFinset] at hq₁; exact hq₁
      have hq2P : q₂ ∈ P := by rw [hP_fin, List.mem_toFinset] at hq₂; exact hq₂
      have hq3P : q₃ ∈ P := by rw [hP_fin, List.mem_toFinset] at hq₃; exact hq₃
      have hcand2 : ∃ h₂_c ∈ cands, h₂'.closedHalfspace = h₂_c.closedHalfspace := by
        rcases closedHalfspace_eq_planeOfThree_or_neg hcr2 h1on2 h2on2 h3on2 with hL | hR'
        · exact ⟨planeOfThree q₁ q₂ q₃ hcr2, (mem_candPlanesT_of_three hq1P hq2P hq3P hcr2).1, hL⟩
        · exact ⟨(planeOfThree q₁ q₂ q₃ hcr2).neg,
            (mem_candPlanesT_of_three hq1P hq2P hq3P hcr2).2, hR'⟩
      rcases hcand2 with ⟨h₂_c, hh2_mem, hh2_eq⟩
      -- Find pencil `pd ∈ pencils` realizing `h₁'`.
      have hp1P : p₁ ∈ P := by rw [hP_fin, List.mem_toFinset] at hp₁; exact hp₁
      have hp2P : p₂ ∈ P := by rw [hP_fin, List.mem_toFinset] at hp₂; exact hp₂
      have hp3P : p₃ ∈ P := by rw [hP_fin, List.mem_toFinset] at hp₃; exact hp₃
      rcases exists_pencil_realizes_plane pencils hpencils_spec.2.1 hpencils_spec.2.2
          hp1P hp2P hp3P h1on1 h2on1 h3on1 hcr1 with ⟨pd, hpd_mem, hreal⟩
      have hfin_pd := hfin.2.2.2 h₂_c hh2_mem pd hpd_mem
      have hcheck_plane : ∀ h₁_c : Plane3, h₁'.closedHalfspace = h₁_c.closedHalfspace →
          exactPlaneScore false mode R B h₂_c h₁_c =
            some (outlierScore mode R.toFinset B.toFinset (WedgeClassifier.mk h₁' h₂').region) := by
        intro h₁_c hh1_eq
        have hreg := wedge_region_congr hh1_eq hh2_eq
        rw [exactPlaneScore_false, ← hreg, exactRegionScore_eq_some_iff]
        exact ⟨hwOpt2.feasible, rfl⟩
      rcases hreal with hV1 | hV2 | ⟨e, he_mem, hT1 | hT2⟩
      · exact hfin_pd.1.1 _ (hcheck_plane _ hV1)
      · exact hfin_pd.1.2 _ (hcheck_plane _ hV2)
      · exact (hfin_pd.2 e he_mem).1 _ (hcheck_plane _ hT1)
      · exact (hfin_pd.2 e he_mem).2 _ (hcheck_plane _ hT2)
    · -- Collinear case: `wCol` achieves `0` red and `0` blue outliers!
      push Not at hnc
      have hcol_P : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, cross3 (b - a) (c - a) = 0 := by
        intro a ha b hb c hc
        exact hnc a (hP_fin ▸ List.mem_toFinset.mpr ha) b (hP_fin ▸ List.mem_toFinset.mpr hb)
          c (hP_fin ▸ List.mem_toFinset.mpr hc)
      have hall_on : ∀ q ∈ P, q ∈ col.1.planeSet :=
        fun q hq ↦ ((collinearPlanesT_spec P).2 hcol_P q hq).1
      have hred0 : redOutliers R.toFinset wCol.region = 0 := by
        rw [redOutliers_eq_zero_iff]
        intro r hr hrint
        rw [WedgeClassifier.interior_region] at hrint
        have hon : r ∈ col.1.planeSet :=
          hall_on r (List.mem_append_left B (List.mem_toFinset.mp hr))
        have h1 := Plane3.mem_openHalfspace.mp hrint.1
        have h2 := Plane3.mem_planeSet.mp hon
        linarith
      have hblue0 : blueOutliers B.toFinset wCol.region = 0 := by
        rw [blueOutliers_eq_zero_iff]
        intro b hb
        rw [WedgeClassifier.mem_region]
        have hon : b ∈ col.1.planeSet :=
          hall_on b (List.mem_append_right R (List.mem_toFinset.mp hb))
        have h2 := Plane3.mem_planeSet.mp hon
        exact ⟨h2.ge, h2.ge⟩
      have hwCol_feas : IsFeasibleFor mode R.toFinset B.toFinset wCol.region := by
        cases mode <;> simp [hred0, hblue0]
      have hwCol_sc : outlierScore mode R.toFinset B.toFinset wCol.region = 0 := by
        cases mode <;> simp [totalOutliers_eq_add, hred0, hblue0]
      have heval_col : (evalWedgeT mode R B wCol).ret = some 0 := by
        rw [evalWedgeT_spec mode hR hB wCol, exactRegionScore_eq_some_iff]
        exact ⟨hwCol_feas, hwCol_sc⟩
      have hle0 : (foldlT _ best0 cands).ret.2 ≤ 0 :=
        hfin.2.2.1.trans (hbest0_ok.2.2 0 heval_col)
      exact hle0.trans (Nat.zero_le _)
  -- Prove `O(n⁶)` time bound.
  refine ⟨hcorrect, ?_⟩
  unfold solveWedgeT
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
  have ht_fb := time_fallbackWedgeT_le mode R B
  have ht_ev0 := time_evalWedgeT_le mode R B (fallbackWedgeT mode R B).ret
  have ht_col := time_collinearPlanesT_le P
  have ht_evc :=
    time_evalWedgeT_le mode R B ⟨(collinearPlanesT P).ret.1, (collinearPlanesT P).ret.1⟩
  have ht_cands := time_candPlanesT_le P
  have hl_cands := candPlanesT_length_le P
  have ht_pencils := time_buildAllPencilsT_le P pts pts.toArray (by rw [hP_len, hpts_len])
  have hpencils_spec := buildAllPencilsT_spec P pts
  have hinner_t : ∀ (best : WedgeClassifier × ℕ) (h₂ : Plane3),
      (do
        let sw ← sweepPencilsT false mode R B h₂ (none, best.2)
          (buildAllPencilsT P pts pts.toArray).ret
        TimeM.tick 1
        match sw.1 with
        | some h₁ => pure (WedgeClassifier.mk h₁ h₂, sw.2)
        | none => pure best).time ≤
        n ^ 2 * (20 * n + 21) + 2 := by
    intro best h₂
    simp only [TimeM.time_bind, TimeM.time_tick]
    have hm_t : ∀ (o : Option Plane3) (sc : ℕ),
        (match o with
        | some h₁ => pure (WedgeClassifier.mk h₁ h₂, sc)
        | none => pure best : TimeM ℕ (WedgeClassifier × ℕ)).time = 0 := by
      intro o sc; cases o <;> simp
    rw [hm_t]
    have hf' := time_sweepPencilsT_le false mode R B h₂ (none, best.2)
      (buildAllPencilsT P pts pts.toArray).ret (fun pd hpd ↦ by
        have hv := PencilData.valid_iff.mp (hpencils_spec.2.1 pd hpd)
        have := hv.2.2.2.2.1
        omega)
    have hlen_p : (buildAllPencilsT P pts pts.toArray).ret.length ≤ n ^ 2 := by
      simpa [hP_len] using hpencils_spec.1
    have hmul : (buildAllPencilsT P pts pts.toArray).ret.length * (20 * n + 21) ≤
        n ^ 2 * (20 * n + 21) := Nat.mul_le_mul_right _ hlen_p
    dsimp only [n] at hmul ⊢
    omega
  set initW : WedgeClassifier × ℕ :=
    match (evalWedgeT mode R B
      ⟨(collinearPlanesT P).ret.1, (collinearPlanesT P).ret.1⟩).ret with
    | none => ((fallbackWedgeT mode R B).ret,
        (evalWedgeT mode R B (fallbackWedgeT mode R B).ret).ret.getD (R.length + B.length))
    | some sc =>
      if sc < (evalWedgeT mode R B (fallbackWedgeT mode R B).ret).ret.getD
        (R.length + B.length) then
        (⟨(collinearPlanesT P).ret.1, (collinearPlanesT P).ret.1⟩, sc)
      else ((fallbackWedgeT mode R B).ret,
        (evalWedgeT mode R B (fallbackWedgeT mode R B).ret).ret.getD (R.length + B.length))
  have houter := time_foldlT_le _ (n ^ 2 * (20 * n + 21) + 2) hinner_t initW (candPlanesT P).ret
  have hlen_c : (candPlanesT P).ret.length ≤ 2 * n ^ 3 := by simpa [hP_len] using hl_cands
  have hmul_c : (candPlanesT P).ret.length * (n ^ 2 * (20 * n + 21) + 3) ≤
      (2 * n ^ 3) * (n ^ 2 * (20 * n + 21) + 3) := Nat.mul_le_mul_right _ hlen_c
  rw [hP_len] at ht_col ht_cands ht_pencils
  have hp_le : ∀ k ≤ 6, n ^ k ≤ n ^ 6 + 1 := fun k hk ↦ by
    cases h : n with
    | zero => cases k <;> simp
    | succ m => exact le_trans (Nat.pow_le_pow_right (Nat.succ_pos m) hk) (Nat.le_succ _)
  have hp1 : n ≤ n ^ 6 + 1 := by simpa using hp_le 1 (by omega)
  have hp3 : n ^ 3 ≤ n ^ 6 + 1 := hp_le 3 (by omega)
  have hp4 : n ^ 4 ≤ n ^ 6 + 1 := hp_le 4 (by omega)
  have hp5 : n ^ 5 ≤ n ^ 6 + 1 := hp_le 5 (by omega)
  have hprod : (2 * n ^ 3) * (n ^ 2 * (20 * n + 21) + 3) =
      40 * n ^ 6 + 42 * n ^ 5 + 6 * n ^ 3 := by ring
  rw [hprod] at hmul_c
  have hfold_le : (foldlT (fun (best : WedgeClassifier × ℕ) (h₂ : Plane3) ↦ do
      let sw ← sweepPencilsT false mode R B h₂ (none, best.2)
        (buildAllPencilsT P pts pts.toArray).ret
      TimeM.tick 1
      match sw.1 with
      | some h₁ => pure (WedgeClassifier.mk h₁ h₂, sw.2)
      | none => pure best) initW (candPlanesT P).ret).time ≤
      40 * n ^ 6 + 42 * n ^ 5 + 6 * n ^ 3 + 1 :=
    le_trans houter (by simpa [Nat.add_assoc] using Nat.add_le_add_right hmul_c 1)
  dsimp only [initW, P, pts, n] at hfold_le ht_col ht_evc ht_cands ht_pencils ⊢
  dsimp only [n] at hp1 hp3 hp4 hp5
  omega

/-- **Theorem 3.6 (Diwedge, `O(n⁶)`)** (`main.tex:779-781`): for any outlier minimization mode and
any finite nodup point sets `R, B ⊆ ℝ³` (`n = |R| + |B|`), `solveDiwedgeT` computes an optimal
diwedge classifier in `O(n⁶)` Real-RAM ticks (`≤ 200 * (n⁶ + 1)`). -/
public theorem theorem_3_6_diwedge (mode : OutlierMode) (R B : List Point3)
    (hR : R.Nodup) (hB : B.Nodup) :
    IsOptimalClassifier DiwedgeClassifier.region mode R.toFinset B.toFinset
      (solveDiwedgeT mode R B).ret ∧
    (solveDiwedgeT mode R B).time ≤ 200 * ((R.length + B.length) ^ 6 + 1) := by
  classical
  let P := R ++ B
  let n := R.length + B.length
  let pts := R.map (fun r ↦ (true, r)) ++ B.map (fun b ↦ (false, b))
  have hP_len : P.length = n := List.length_append
  have hpts_len : pts.length = n := by simp [pts, n]
  have hP_fin : R.toFinset ∪ B.toFinset = P.toFinset := by ext x; simp [P]
  have hcorrect : IsOptimalClassifier DiwedgeClassifier.region mode R.toFinset B.toFinset
      (solveDiwedgeT mode R B).ret := by
    unfold solveDiwedgeT
    simp only [TimeM.ret_bind, TimeM.ret_pure]
    set d0 := (fallbackDiwedgeT mode R B).ret
    have hd0_feas : IsFeasibleFor mode R.toFinset B.toFinset d0.region :=
      fallbackDiwedgeT_feasible mode R B
    have hs0_eq : (evalDiwedgeT mode R B d0).ret =
        some (outlierScore mode R.toFinset B.toFinset d0.region) := by
      rw [evalDiwedgeT_spec mode hR hB, exactRegionScore_eq_some_iff]
      exact ⟨hd0_feas, rfl⟩
    set initScore := (evalDiwedgeT mode R B d0).ret.getD (R.length + B.length)
    have hinit_eq : initScore = outlierScore mode R.toFinset B.toFinset d0.region := by
      simp [initScore, hs0_eq]
    set col := (collinearPlanesT P).ret
    have hcol_ne : col.1.closedHalfspace ≠ col.2.closedHalfspace := (collinearPlanesT_spec P).1
    let dCol : DiwedgeClassifier := ⟨col.1, col.2, hcol_ne⟩
    rw [ret_tryColDiwedgeT_of_ne mode R B col hcol_ne d0 initScore]
    set best0 : DiwedgeClassifier × ℕ := match (evalDiwedgeT mode R B dCol).ret with
      | none => (d0, initScore)
      | some sc => if sc < initScore then (dCol, sc) else (d0, initScore)
    have hbest0_ok : IsFeasibleFor mode R.toFinset B.toFinset best0.1.region ∧
        outlierScore mode R.toFinset B.toFinset best0.1.region = best0.2 ∧
        (∀ s, (evalDiwedgeT mode R B dCol).ret = some s → best0.2 ≤ s) := by
      dsimp only [best0]
      cases hsc : (evalDiwedgeT mode R B dCol).ret with
      | none => exact ⟨hd0_feas, hinit_eq.symm, fun _ h ↦ by cases h⟩
      | some sc =>
        have hdCol_spec := evalDiwedgeT_spec mode hR hB dCol
        rw [hsc] at hdCol_spec
        rcases exactRegionScore_eq_some_iff.mp hdCol_spec.symm with ⟨hfc, hsc_val⟩
        by_cases hlt : sc < initScore
        · simp only [hlt, ↓reduceIte]
          exact ⟨hfc, hsc_val, fun s h ↦ by cases h; exact le_rfl⟩
        · simp only [hlt, ↓reduceIte]
          exact ⟨hd0_feas, hinit_eq.symm, fun s h ↦ by cases h; omega⟩
    set cands := (candPlanesT P).ret
    set pencils := (buildAllPencilsT P pts pts.toArray).ret
    have hpencils_spec := buildAllPencilsT_spec P pts
    have hfold_outer : ∀ (cs : List Plane3) (b : DiwedgeClassifier × ℕ),
        IsFeasibleFor mode R.toFinset B.toFinset b.1.region →
        outlierScore mode R.toFinset B.toFinset b.1.region = b.2 →
        let res := (foldlT (fun (best : DiwedgeClassifier × ℕ) (h₂ : Plane3) ↦ do
          let sw ← sweepPencilsT true mode R B h₂ (none, best.2) pencils
          TimeM.tick 1
          match sw.1 with
          | some h₁ =>
            if hne : h₁.closedHalfspace ≠ h₂.closedHalfspace then
              pure (DiwedgeClassifier.mk h₁ h₂ hne, sw.2)
            else pure best
          | none => pure best) b cs).ret
        IsFeasibleFor mode R.toFinset B.toFinset res.1.region ∧
        outlierScore mode R.toFinset B.toFinset res.1.region = res.2 ∧
        res.2 ≤ b.2 ∧
        (∀ h₂ ∈ cs, ∀ pd ∈ pencils,
          (let hV : Plane3 := ⟨pd.v, inner ℝ pd.v pd.p₁, pd.hv⟩
           (∀ s, exactPlaneScore true mode R B h₂ hV = some s → res.2 ≤ s) ∧
           (∀ s, exactPlaneScore true mode R B h₂ hV.neg = some s → res.2 ≤ s)) ∧
          (∀ e ∈ pd.events,
            let nT := pd.u + e.t • pd.v
            let hT : Plane3 := ⟨nT, inner ℝ nT pd.p₁, add_smul_ortho_ne_zero pd.hu pd.huv e.t⟩
            (∀ s, exactPlaneScore true mode R B h₂ hT = some s → res.2 ≤ s) ∧
            (∀ s, exactPlaneScore true mode R B h₂ hT.neg = some s → res.2 ≤ s))) := by
      intro cs
      induction cs with
      | nil =>
        intro b hf hsc
        simp only [ret_foldlT, List.foldl_nil]
        exact ⟨hf, hsc, le_rfl, fun _ h ↦ by simp at h⟩
      | cons h₂ cs ih =>
        intro b hf hsc
        rw [ret_foldlT]
        simp only [List.foldl_cons, TimeM.ret_bind]
        have hsw := foldl_sweepPencilT_spec true mode hR hB h₂ pencils hpencils_spec.2.1
          (none, b.2) (fun _ h ↦ by cases h)
        rw [← ret_sweepPencilsT] at hsw
        set sw := (sweepPencilsT true mode R B h₂ (none, b.2) pencils).ret
        have hmatch_ret : (match sw.1 with
            | some h₁ =>
              if hne : h₁.closedHalfspace ≠ h₂.closedHalfspace then
                (pure (DiwedgeClassifier.mk h₁ h₂ hne, sw.2) : TimeM ℕ (DiwedgeClassifier × ℕ))
              else pure b
            | none => pure b).ret =
            match sw.1 with
            | some h₁ =>
              if hne : h₁.closedHalfspace ≠ h₂.closedHalfspace then
                (DiwedgeClassifier.mk h₁ h₂ hne, sw.2)
              else b
            | none => b := by
          cases sw.1 with
          | none => rfl
          | some h₁ => dsimp only; split_ifs <;> rfl
        rw [hmatch_ret]
        set b' : DiwedgeClassifier × ℕ := match sw.1 with
          | some h₁ =>
            if hne : h₁.closedHalfspace ≠ h₂.closedHalfspace then
              (DiwedgeClassifier.mk h₁ h₂ hne, sw.2)
            else b
          | none => b
        have hb'_ok : IsFeasibleFor mode R.toFinset B.toFinset b'.1.region ∧
            outlierScore mode R.toFinset B.toFinset b'.1.region = b'.2 ∧
            b'.2 ≤ sw.2 ∧ b'.2 ≤ b.2 := by
          dsimp only [b']
          cases hsw1 : sw.1 with
          | none =>
            have heq_sc : sw.2 = b.2 := (hsw.2.1 hsw1).1
            exact ⟨hf, hsc, heq_sc.ge, le_rfl⟩
          | some h₁ =>
            rcases exactPlaneScore_true_eq_some (hsw.2.2.1 h₁ hsw1) with ⟨hne, hfeas1, hsc1⟩
            dsimp only
            split_ifs
            exact ⟨hfeas1, hsc1, le_rfl, hsw.1⟩
        have hrec := ih b' hb'_ok.1 hb'_ok.2.1
        rw [ret_foldlT] at hrec
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1.trans hb'_ok.2.2.2, fun h hmem pd hpd ↦ ?_⟩
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · have htrans : ∀ s, sw.2 ≤ s →
              (cs.foldl (fun best h₂ ↦ (do
                let sw ← sweepPencilsT true mode R B h₂ (none, best.2) pencils
                TimeM.tick 1
                match sw.1 with
                | some h₁ =>
                  if hne : h₁.closedHalfspace ≠ h₂.closedHalfspace then
                    pure (DiwedgeClassifier.mk h₁ h₂ hne, sw.2)
                  else pure best
                | none => pure best).ret) b').2 ≤ s :=
            fun s hs ↦ (hrec.2.2.1.trans hb'_ok.2.2.1).trans hs
          have hp := hsw.2.2.2 pd hpd
          exact ⟨⟨fun s hs ↦ htrans s (hp.1.1 s hs), fun s hs ↦ htrans s (hp.1.2 s hs)⟩,
            fun e he ↦ ⟨fun s hs ↦ htrans s ((hp.2 e he).1 s hs),
              fun s hs ↦ htrans s ((hp.2 e he).2 s hs)⟩⟩
        · exact hrec.2.2.2 h hmem' pd hpd
    have hfin := hfold_outer cands best0 hbest0_ok.1 hbest0_ok.2.1
    rw [isOptimalClassifier_iff]
    refine ⟨hfin.1, fun d' hd' ↦ ?_⟩
    rw [hfin.2.1]
    rcases exists_optimalClassifier DiwedgeClassifier.region mode R.toFinset B.toFinset ⟨d', hd'⟩
      with ⟨dOpt, hdOpt⟩
    refine le_trans ?_ (hdOpt.le_of_feasible d' hd')
    by_cases hnc : ∃ a ∈ R.toFinset ∪ B.toFinset, ∃ b ∈ R.toFinset ∪ B.toFinset,
        ∃ c ∈ R.toFinset ∪ B.toFinset, cross3 (b - a) (c - a) ≠ 0
    · rcases tighten_plane_noncollinear_avoid R.toFinset B.toFinset hnc dOpt.h₁ dOpt.h₂
          dOpt.halfspaces_ne with
        ⟨h₁', hne1, hR1, hB1, p₁, hp₁, p₂, hp₂, p₃, hp₃, h1on1, h2on1, h3on1, hcr1⟩
      have hdOpt1 : IsOptimalClassifier DiwedgeClassifier.region mode R.toFinset B.toFinset
          ⟨h₁', dOpt.h₂, hne1⟩ := isOptimalClassifier_of_le hdOpt hR1 hB1
      have hsymm : ∀ (a b : Plane3) (hab : a.closedHalfspace ≠ b.closedHalfspace),
          (DiwedgeClassifier.mk a b hab).region = (DiwedgeClassifier.mk b a hab.symm).region := by
        intro a b hab; ext p; simp only [DiwedgeClassifier.mem_region]; tauto
      rcases tighten_plane_noncollinear_avoid R.toFinset B.toFinset hnc dOpt.h₂ h₁' hne1.symm with
        ⟨h₂', hne2, hR2, hB2, q₁, hq₁, q₂, hq₂, q₃, hq₃, h1on2, h2on2, h3on2, hcr2⟩
      let dOpt2 : DiwedgeClassifier := ⟨h₁', h₂', hne2.symm⟩
      have hR2' : redOutliers R.toFinset dOpt2.region ≤
          redOutliers R.toFinset (DiwedgeClassifier.mk h₁' dOpt.h₂ hne1).region := by
        rw [hsymm h₁' h₂' hne2.symm, hsymm h₁' dOpt.h₂ hne1]; exact hR2
      have hB2' : blueOutliers B.toFinset dOpt2.region ≤
          blueOutliers B.toFinset (DiwedgeClassifier.mk h₁' dOpt.h₂ hne1).region := by
        rw [hsymm h₁' h₂' hne2.symm, hsymm h₁' dOpt.h₂ hne1]; exact hB2
      have hdOpt2 : IsOptimalClassifier DiwedgeClassifier.region mode R.toFinset B.toFinset dOpt2 :=
        isOptimalClassifier_of_le hdOpt1 hR2' hB2'
      have hscore_eq : outlierScore mode R.toFinset B.toFinset dOpt2.region =
          outlierScore mode R.toFinset B.toFinset dOpt.region :=
        le_antisymm (hdOpt2.le_of_feasible dOpt hdOpt.feasible)
          (hdOpt.le_of_feasible dOpt2 hdOpt2.feasible)
      rw [← hscore_eq]
      have hq1P : q₁ ∈ P := by rw [hP_fin, List.mem_toFinset] at hq₁; exact hq₁
      have hq2P : q₂ ∈ P := by rw [hP_fin, List.mem_toFinset] at hq₂; exact hq₂
      have hq3P : q₃ ∈ P := by rw [hP_fin, List.mem_toFinset] at hq₃; exact hq₃
      have hcand2 : ∃ h₂_c ∈ cands, h₂'.closedHalfspace = h₂_c.closedHalfspace := by
        rcases closedHalfspace_eq_planeOfThree_or_neg hcr2 h1on2 h2on2 h3on2 with hL | hR'
        · exact ⟨planeOfThree q₁ q₂ q₃ hcr2, (mem_candPlanesT_of_three hq1P hq2P hq3P hcr2).1, hL⟩
        · exact ⟨(planeOfThree q₁ q₂ q₃ hcr2).neg,
            (mem_candPlanesT_of_three hq1P hq2P hq3P hcr2).2, hR'⟩
      rcases hcand2 with ⟨h₂_c, hh2_mem, hh2_eq⟩
      have hp1P : p₁ ∈ P := by rw [hP_fin, List.mem_toFinset] at hp₁; exact hp₁
      have hp2P : p₂ ∈ P := by rw [hP_fin, List.mem_toFinset] at hp₂; exact hp₂
      have hp3P : p₃ ∈ P := by rw [hP_fin, List.mem_toFinset] at hp₃; exact hp₃
      rcases exists_pencil_realizes_plane pencils hpencils_spec.2.1 hpencils_spec.2.2
          hp1P hp2P hp3P h1on1 h2on1 h3on1 hcr1 with ⟨pd, hpd_mem, hreal⟩
      have hfin_pd := hfin.2.2.2 h₂_c hh2_mem pd hpd_mem
      have hcheck_plane : ∀ h₁_c : Plane3, h₁'.closedHalfspace = h₁_c.closedHalfspace →
          exactPlaneScore true mode R B h₂_c h₁_c =
            some (outlierScore mode R.toFinset B.toFinset dOpt2.region) := by
        intro h₁_c hh1_eq
        have hne_c : h₁_c.closedHalfspace ≠ h₂_c.closedHalfspace := by
          rw [← hh1_eq, ← hh2_eq]; exact hne2.symm
        have hreg := diwedge_region_congr hne2.symm hne_c hh1_eq hh2_eq
        rw [exactPlaneScore_true_of_ne mode R B hne_c, ← hreg, exactRegionScore_eq_some_iff]
        exact ⟨hdOpt2.feasible, rfl⟩
      rcases hreal with hV1 | hV2 | ⟨e, he_mem, hT1 | hT2⟩
      · exact hfin_pd.1.1 _ (hcheck_plane _ hV1)
      · exact hfin_pd.1.2 _ (hcheck_plane _ hV2)
      · exact (hfin_pd.2 e he_mem).1 _ (hcheck_plane _ hT1)
      · exact (hfin_pd.2 e he_mem).2 _ (hcheck_plane _ hT2)
    · push Not at hnc
      have hcol_P : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, cross3 (b - a) (c - a) = 0 := by
        intro a ha b hb c hc
        exact hnc a (hP_fin ▸ List.mem_toFinset.mpr ha) b (hP_fin ▸ List.mem_toFinset.mpr hb)
          c (hP_fin ▸ List.mem_toFinset.mpr hc)
      have hall_on := (collinearPlanesT_spec P).2 hcol_P
      have hred0 : redOutliers R.toFinset dCol.region = 0 := by
        rw [redOutliers_eq_zero_iff]
        intro r hr hrint
        rw [DiwedgeClassifier.mem_interior_region] at hrint
        have hon := hall_on r (List.mem_append_left B (List.mem_toFinset.mp hr))
        have h1 := Plane3.mem_planeSet.mp hon.1
        rcases hrint with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
      have hblue0 : blueOutliers B.toFinset dCol.region = 0 := by
        rw [blueOutliers_eq_zero_iff]
        intro b hb
        rw [DiwedgeClassifier.mem_region]
        have hon := hall_on b (List.mem_append_right R (List.mem_toFinset.mp hb))
        have h1 := Plane3.mem_planeSet.mp hon.1
        have h2 := Plane3.mem_planeSet.mp hon.2
        exact Or.inl ⟨h1.ge, h2.ge⟩
      have hdCol_feas : IsFeasibleFor mode R.toFinset B.toFinset dCol.region := by
        cases mode <;> simp [hred0, hblue0]
      have hdCol_sc : outlierScore mode R.toFinset B.toFinset dCol.region = 0 := by
        cases mode <;> simp [totalOutliers_eq_add, hred0, hblue0]
      have heval_col : (evalDiwedgeT mode R B dCol).ret = some 0 := by
        rw [evalDiwedgeT_spec mode hR hB dCol, exactRegionScore_eq_some_iff]
        exact ⟨hdCol_feas, hdCol_sc⟩
      have hle0 : (foldlT _ best0 cands).ret.2 ≤ 0 :=
        hfin.2.2.1.trans (hbest0_ok.2.2 0 heval_col)
      exact hle0.trans (Nat.zero_le _)
  refine ⟨hcorrect, ?_⟩
  unfold solveDiwedgeT
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
  have ht_fb := time_fallbackDiwedgeT_le mode R B
  have ht_ev0 := time_evalDiwedgeT_le mode R B (fallbackDiwedgeT mode R B).ret
  have ht_col := time_collinearPlanesT_le P
  have ht_b0 := time_tryColDiwedgeT_le mode R B (collinearPlanesT P).ret
    (fallbackDiwedgeT mode R B).ret
    ((evalDiwedgeT mode R B (fallbackDiwedgeT mode R B).ret).ret.getD (R.length + B.length))
  have ht_cands := time_candPlanesT_le P
  have hl_cands := candPlanesT_length_le P
  have ht_pencils := time_buildAllPencilsT_le P pts pts.toArray (by rw [hP_len, hpts_len])
  have hpencils_spec := buildAllPencilsT_spec P pts
  have hinner_t : ∀ (best : DiwedgeClassifier × ℕ) (h₂ : Plane3),
      (do
        let sw ← sweepPencilsT true mode R B h₂ (none, best.2)
          (buildAllPencilsT P pts pts.toArray).ret
        TimeM.tick 1
        match sw.1 with
        | some h₁ =>
          if hne : h₁.closedHalfspace ≠ h₂.closedHalfspace then
            pure (DiwedgeClassifier.mk h₁ h₂ hne, sw.2)
          else pure best
        | none => pure best).time ≤ n ^ 2 * (20 * n + 21) + 2 := by
    intro best h₂
    simp only [TimeM.time_bind, TimeM.time_tick]
    have hm_t : ∀ (o : Option Plane3) (sc : ℕ),
        (match o with
        | some h₁ =>
          if hne : h₁.closedHalfspace ≠ h₂.closedHalfspace then
            (pure (DiwedgeClassifier.mk h₁ h₂ hne, sc) : TimeM ℕ (DiwedgeClassifier × ℕ))
          else pure best
        | none => pure best).time = 0 := by
      intro o sc; cases o with | none => simp | some h₁ => dsimp only; split_ifs <;> simp
    rw [hm_t]
    have hf' := time_sweepPencilsT_le true mode R B h₂ (none, best.2)
      (buildAllPencilsT P pts pts.toArray).ret (fun pd hpd ↦ by
        have hv := PencilData.valid_iff.mp (hpencils_spec.2.1 pd hpd)
        have := hv.2.2.2.2.1
        omega)
    have hlen_p : (buildAllPencilsT P pts pts.toArray).ret.length ≤ n ^ 2 := by
      simpa [hP_len] using hpencils_spec.1
    have hmul : (buildAllPencilsT P pts pts.toArray).ret.length * (20 * n + 21) ≤
        n ^ 2 * (20 * n + 21) := Nat.mul_le_mul_right _ hlen_p
    dsimp only [n] at hmul ⊢
    omega
  set initD : DiwedgeClassifier × ℕ :=
    (tryColDiwedgeT mode R B (collinearPlanesT P).ret (fallbackDiwedgeT mode R B).ret
      ((evalDiwedgeT mode R B (fallbackDiwedgeT mode R B).ret).ret.getD (R.length + B.length))).ret
  have houter := time_foldlT_le _ (n ^ 2 * (20 * n + 21) + 2) hinner_t initD (candPlanesT P).ret
  have hlen_c : (candPlanesT P).ret.length ≤ 2 * n ^ 3 := by simpa [hP_len] using hl_cands
  have hmul_c : (candPlanesT P).ret.length * (n ^ 2 * (20 * n + 21) + 3) ≤
      (2 * n ^ 3) * (n ^ 2 * (20 * n + 21) + 3) := Nat.mul_le_mul_right _ hlen_c
  rw [hP_len] at ht_col ht_cands ht_pencils
  have hp_le : ∀ k ≤ 6, n ^ k ≤ n ^ 6 + 1 := fun k hk ↦ by
    cases h : n with
    | zero => cases k <;> simp
    | succ m => exact le_trans (Nat.pow_le_pow_right (Nat.succ_pos m) hk) (Nat.le_succ _)
  have hp1 : n ≤ n ^ 6 + 1 := by simpa using hp_le 1 (by omega)
  have hp3 : n ^ 3 ≤ n ^ 6 + 1 := hp_le 3 (by omega)
  have hp4 : n ^ 4 ≤ n ^ 6 + 1 := hp_le 4 (by omega)
  have hp5 : n ^ 5 ≤ n ^ 6 + 1 := hp_le 5 (by omega)
  have hprod : (2 * n ^ 3) * (n ^ 2 * (20 * n + 21) + 3) =
      40 * n ^ 6 + 42 * n ^ 5 + 6 * n ^ 3 := by ring
  rw [hprod] at hmul_c
  have hfold_le : (foldlT (fun (best : DiwedgeClassifier × ℕ) (h₂ : Plane3) ↦ do
      let sw ← sweepPencilsT true mode R B h₂ (none, best.2)
        (buildAllPencilsT P pts pts.toArray).ret
      TimeM.tick 1
      match sw.1 with
      | some h₁ =>
        if hne : h₁.closedHalfspace ≠ h₂.closedHalfspace then
          pure (DiwedgeClassifier.mk h₁ h₂ hne, sw.2)
        else pure best
      | none => pure best) initD (candPlanesT P).ret).time ≤
      40 * n ^ 6 + 42 * n ^ 5 + 6 * n ^ 3 + 1 :=
    le_trans houter (by simpa [Nat.add_assoc] using Nat.add_le_add_right hmul_c 1)
  dsimp only [initD, P, pts, n] at hfold_le ht_col ht_b0 ht_cands ht_pencils ⊢
  dsimp only [n] at hp1 hp3 hp4 hp5
  omega

end Papers.arxiv_2607_19754
