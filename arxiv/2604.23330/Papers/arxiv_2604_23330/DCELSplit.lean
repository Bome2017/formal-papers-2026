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

public import Papers.arxiv_2604_23330.DCELSplitFrame

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# `FaceValid` Preservation for DCEL Face Splitting (`splitFaceM`)

This module proves that splitting a valid crossed face `f` of a `LineArrDCEL ℝ` via `splitFaceM`
(`DCELSplitBase.lean`) produces two valid child faces (`f` below `Ls[k]` with sign `true`, and
`fNew = D.faces.size` above `Ls[k]` with sign `false`), completing the single-face correctness
theorem consumed by `LineArrDCEL.lean`.

## Main results

* `splitFaceM_faceValid_lo`: proves `FaceValid Ls (k + 1) D' f (updateSign σ k true)`.
* `splitFaceM_faceValid_hi`: proves `FaceValid Ls (k + 1) D' D.faces.size (updateSign σ k false)`.
* `eval_splitFaceM`: combines `exists_splitFrame`, `splitFaceM_faceValid_lo`, and
  `splitFaceM_faceValid_hi` into a single theorem for `walkLineM`.
-/

public section

namespace Papers.arxiv_2604_23330

open Cslib Cslib.FreeM

private theorem halfEdge_midPt_eq {e : HalfEdge ℝ} {p q : Pt}
    (hp : e.origPt = p) (hq : e.dstPt = q) :
    e.midPt = (1 - (1 / 2 : ℝ)) • p + (1 / 2 : ℝ) • q := by
  rw [← hp, ← hq]
  apply pt_ext <;> simp [HalfEdge.midPt_eq, HalfEdge.origPt_eq, HalfEdge.dstPt_eq] <;> ring

private theorem validSupport_succ_of_valid {k : ℕ} {s : EdgeSupport} (hs : ValidSupport k s) :
    ValidSupport (k + 1) s := by
  cases s with
  | arrLine i => exact Nat.lt_succ_of_lt hs
  | _ => trivial

/-! ### Part 1: Lower child face `f` (`updateSign σ k true`) -/

theorem splitFaceM_faceValid_lo {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    (hk : k < Ls.length) {q₀ : Pt}
    (hq₀ : cellOpen Ls k D.xm D.ym σ q₀) (hq₀_on : (Ls[k]).toLine2D.eval q₀ = 0)
    {prevTwinPair : Option (ℕ × ℕ)} {inLo inHi outLo outHi : List ℕ} {hCLo hCHi : ℕ}
    (F : SplitFrame Ls k hk D f σ q₀ prevTwinPair inLo inHi outLo outHi hCLo hCHi) :
    let res := (splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle
    FaceValid Ls (k + 1) res.dcel f (updateSign σ k true) := by
  intro res
  set D' := res.dcel
  set cyc := D.faces[f]!
  set s : Pt → ℝ := (Ls[k]).toLine2D.eval
  set ann := cyc.map (classifyEdgePure D Ls[k])
  set iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
  set cycRot := cyc.drop iIn ++ cyc.take iIn
  set jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
    (ann.drop iIn ++ ann.take iIn)
  set hIn := cycRot[0]!
  set hOut := cycRot[jOut]!
  set loMid := (cycRot.take jOut).drop 1
  set hiMid := cycRot.drop (jOut + 1)
  set eIn := D.hedges[hIn]!
  set eOut := D.hedges[hOut]!
  set qIn := edgeCrossPt eIn (s eIn.origPt) (s eIn.dstPt)
  set qOut := edgeCrossPt eOut (s eOut.origPt) (s eOut.dstPt)
  have hf_lt : f < D.faces.size := hfv.f_lt
  have hiIn_lt : iIn < cyc.length := F.iIn_lt
  have hjOut_pos : 0 < jOut := F.jOut_pos
  have hjOut_lt : jOut < cyc.length := F.jOut_lt
  have hdecomp : cycRot = [hIn] ++ loMid ++ [hOut] ++ hiMid := F.cycRot_decomp
  have hperm : cycRot.Perm cyc := F.cycRot_perm
  have hcycRot_len : cycRot.length = cyc.length := by
    simp only [cycRot, List.length_append, List.length_drop, List.length_take]; omega
  have hIn_mem : hIn ∈ cyc := hperm.subset (by rw [hdecomp]; simp)
  have hOut_mem : hOut ∈ cyc := hperm.subset (by rw [hdecomp]; simp)
  have hloMid_mem : ∀ h ∈ loMid, h ∈ cyc := fun h hh ↦ hperm.subset (by rw [hdecomp]; simp [hh])
  have hIn_ent : isEntrySign (s eIn.origPt) (s eIn.dstPt) := F.hIn_ent
  have hOut_ex : isExitSign (s eOut.origPt) (s eOut.dstPt) := F.hOut_ex
  have hqIn_lt : qIn 0 < q₀ 0 := F.qIn_lt
  have hqOut_gt : q₀ 0 < qOut 0 := F.qOut_gt
  have hqIn_spec : s qIn = 0 ∧ cellClosed Ls k D.xm D.ym σ qIn ∧
      (eIn.supp.toLine Ls D.xm D.ym).eval qIn = 0 ∧
      (s eIn.origPt ≠ 0 →
        let t := s eIn.origPt / (s eIn.origPt - s eIn.dstPt)
        0 < t ∧ t < 1 ∧ qIn = (1 - t) • eIn.origPt + t • eIn.dstPt) := F.qIn_spec
  have hqOut_spec : s qOut = 0 ∧ cellClosed Ls k D.xm D.ym σ qOut ∧
      (eOut.supp.toLine Ls D.xm D.ym).eval qOut = 0 ∧
      (s eOut.origPt ≠ 0 →
        let t := s eOut.origPt / (s eOut.origPt - s eOut.dstPt)
        0 < t ∧ t < 1 ∧ qOut = (1 - t) • eOut.origPt + t • eOut.dstPt) := F.qOut_spec
  obtain ⟨hqIn_s0, hqIn_cl, hqIn_on, hqIn_t⟩ := hqIn_spec
  obtain ⟨hqOut_s0, hqOut_cl, hqOut_on, hqOut_t⟩ := hqOut_spec
  have hxm : D'.xm = D.xm := F.xm_eq
  have hym : D'.ym = D.ym := F.ym_eq
  have hfsz : D'.faces.size = D.faces.size + 1 := F.faces_sz
  have hhsz : D.hedges.size + 2 ≤ D'.hedges.size := F.hedges_sz
  have hfaces_f : D'.faces[f]! = inLo ++ loMid ++ outLo ++ [hCLo] := F.faces_f
  have hcLo_read : D'.hedges[hCLo]! =
      HalfEdge.mk (qOut 0) (qOut 1) (qIn 0) (qIn 1) (.arrLine k) true (some hCHi) f :=
    F.chordLo_read
  have hqIn_mk : mkPt (qIn 0) (qIn 1) = qIn := pt_ext (mkPt_zero _ _) (mkPt_one _ _)
  have hqOut_mk : mkPt (qOut 0) (qOut 1) = qOut := pt_ext (mkPt_zero _ _) (mkPt_one _ _)
  have hlo_ep : ∀ h ∈ inLo,
      (D'.hedges[h]!).origPt = qIn ∧ (D'.hedges[h]!).dstPt = eIn.dstPt ∧
      (D'.hedges[h]!).supp = eIn.supp ∧ (D'.hedges[h]!).sign = eIn.sign ∧
      (D'.hedges[h]!).face = f ∧ h < D'.hedges.size := by
    intro h hh
    rcases hIn_ent with ⟨ho, _⟩ | ⟨ho, _⟩
    · obtain ⟨_, hInLo, _, hloL, _, _, _, _, hlt, _, _, hloE, _⟩ := F.in_neg ho
      rw [hloL, List.mem_singleton] at hh; subst hh
      rw [hloE]; exact ⟨hqIn_mk, rfl, rfl, rfl, rfl, hlt⟩
    · obtain ⟨_, hloL, _, hEq⟩ := F.in_zero ho
      have hloL' : inLo = [hIn] := hloL
      rw [hloL', List.mem_singleton] at hh; subst hh
      rw [hEq]
      have hq : qIn = eIn.origPt := by simp only [qIn, ho, edgeCrossPt_zero]
      have hv := hfv.hedges_valid hIn hIn_mem
      exact ⟨hq.symm, rfl, rfl, rfl, hv.2, by omega⟩
  have hout_ep : ∀ h ∈ outLo,
      0 < s eOut.origPt ∧ (D'.hedges[h]!).origPt = eOut.origPt ∧ (D'.hedges[h]!).dstPt = qOut ∧
      (D'.hedges[h]!).supp = eOut.supp ∧ (D'.hedges[h]!).sign = eOut.sign ∧
      (D'.hedges[h]!).face = f ∧ h < D'.hedges.size := by
    intro h hh
    rcases hOut_ex with ⟨ho, _⟩ | ⟨ho, _⟩
    · obtain ⟨_, hOutLo, _, hloL, _, _, _, _, hlt, _, hloE, _⟩ := F.out_pos ho
      rw [hloL, List.mem_singleton] at hh; subst hh
      rw [hloE]; exact ⟨ho, rfl, hqOut_mk, rfl, rfl, rfl, hlt⟩
    · obtain ⟨_, hloL, _, _⟩ := F.out_zero ho; rw [hloL] at hh; cases hh
  refine ⟨by omega, by rw [hxm, hym]; exact cellOpen_updateSign_nonempty hk hq₀ hq₀_on true,
    by rw [hfaces_f]; simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `hedges_valid`
    intro h hh; rw [hfaces_f] at hh
    simp only [List.mem_append, List.mem_singleton] at hh
    rcases hh with ((h1 | h2) | h3) | rfl
    · obtain ⟨_, _, _, _, hf, hlt⟩ := hlo_ep h h1; exact ⟨hlt, hf⟩
    · rw [F.loMid_read h h2]; have hv := hfv.hedges_valid h (hloMid_mem h h2)
      exact ⟨by omega, hv.2⟩
    · obtain ⟨_, _, _, _, _, hf, hlt⟩ := hout_ep h h3; exact ⟨hlt, hf⟩
    · rw [hcLo_read]; exact ⟨F.chord_bounds.2.2.1, rfl⟩
  · -- `supp_valid`
    intro h hh; rw [hfaces_f] at hh
    simp only [List.mem_append, List.mem_singleton] at hh
    rcases hh with ((h1 | h2) | h3) | rfl
    · obtain ⟨_, _, hsu, hsi, _, _⟩ := hlo_ep h h1
      have hv := hfv.supp_valid hIn hIn_mem
      rw [hsu, hsi, split_suppSign_old σ k true hv.1]
      exact ⟨validSupport_succ_of_valid hv.1, hv.2⟩
    · rw [F.loMid_read h h2]
      have hv := hfv.supp_valid h (hloMid_mem h h2)
      rw [split_suppSign_old σ k true hv.1]
      exact ⟨validSupport_succ_of_valid hv.1, hv.2⟩
    · obtain ⟨_, _, _, hsu, hsi, _, _⟩ := hout_ep h h3
      have hv := hfv.supp_valid hOut hOut_mem
      rw [hsu, hsi, split_suppSign_old σ k true hv.1]
      exact ⟨validSupport_succ_of_valid hv.1, hv.2⟩
    · rw [hcLo_read]; exact ⟨Nat.lt_succ_self k, by simp⟩
  · -- `supp_nodup`
    rw [hfaces_f]
    have hsup_rot : (cycRot.map fun h ↦ (D.hedges[h]!).supp).Nodup :=
      (hperm.map _).nodup_iff.2 hfv.supp_nodup
    rw [hdecomp] at hsup_rot
    have hmap_in : inLo.map (fun h ↦ (D'.hedges[h]!).supp) = [eIn.supp] := by
      rcases hIn_ent with ⟨ho, _⟩ | ⟨ho, _⟩
      · obtain ⟨_, _, _, hloL, _, _, _, _, _, _, _, hloE, _⟩ := F.in_neg ho
        rw [hloL]; simp only [List.map_singleton]; rw [hloE]
      · obtain ⟨_, hloL, _, hEq⟩ := F.in_zero ho
        rw [hloL]; simp only [List.map_singleton]; rw [hEq]
    have hmap_mid : loMid.map (fun h ↦ (D'.hedges[h]!).supp) =
        loMid.map (fun h ↦ (D.hedges[h]!).supp) :=
      List.map_congr_left fun h hh ↦ by rw [F.loMid_read h hh]
    have hmap_out : outLo.map (fun h ↦ (D'.hedges[h]!).supp) =
        if 0 < s eOut.origPt then [eOut.supp] else [] := by
      rcases hOut_ex with ⟨ho, _⟩ | ⟨ho, _⟩
      · obtain ⟨_, _, _, hloL, _, _, _, _, _, _, hloE, _⟩ := F.out_pos ho
        rw [hloL]; simp only [ho, ↓reduceIte, List.map_singleton]; rw [hloE]
      · obtain ⟨_, hloL, _, _⟩ := F.out_zero ho
        have hnp : ¬ 0 < s eOut.origPt := by linarith
        simp [hnp, hloL]
    have hbase_sub : ∀ s' ∈ ([eIn.supp] ++ loMid.map (fun h ↦ (D.hedges[h]!).supp) ++
        if 0 < s eOut.origPt then [eOut.supp] else []), ValidSupport k s' := by
      intro s' hs'; simp only [List.mem_append, List.mem_singleton] at hs'
      rcases hs' with (rfl | h2) | h3
      · exact (hfv.supp_valid hIn hIn_mem).1
      · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 h2; exact (hfv.supp_valid h (hloMid_mem h hh)).1
      · split_ifs at h3
        · simp only [List.mem_singleton] at h3; subst h3; exact (hfv.supp_valid hOut hOut_mem).1
        · cases h3
    have hbase_nd : ([eIn.supp] ++ loMid.map (fun h ↦ (D.hedges[h]!).supp) ++
        if 0 < s eOut.origPt then [eOut.supp] else []).Nodup := by
      simp only [List.map_append, List.map_singleton] at hsup_rot
      have h3 := (List.nodup_append.1 hsup_rot).1
      split_ifs
      · exact h3
      · simpa using (List.nodup_append.1 h3).1
    simp only [List.map_append, hmap_in, hmap_mid, hmap_out, List.map_singleton, hcLo_read]
    rw [List.nodup_append]
    refine ⟨hbase_nd, List.nodup_singleton _, fun s' hs' t ht hst ↦ ?_⟩
    simp only [List.mem_singleton] at ht; subst ht; subst hst
    have hv := hbase_sub (.arrLine k) hs'; simp only [validSupport_arrLine] at hv; omega
  · -- `edge_geom`
    intro h hh; rw [hfaces_f] at hh; rw [hxm, hym]
    simp only [List.mem_append, List.mem_singleton] at hh
    rcases hh with ((h1 | h2) | h3) | rfl
    · obtain ⟨hor, hds, hsu, _, _, _⟩ := hlo_ep h h1
      rw [hor, hds, hsu]
      have hg := hfv.edge_geom hIn hIn_mem
      have hd_pos : 0 < s eIn.dstPt := by rcases hIn_ent with ⟨_, hd⟩ | ⟨_, hd⟩ <;> exact hd
      have hne : qIn ≠ eIn.dstPt := fun heq ↦ by rw [← heq] at hd_pos; linarith
      refine ⟨hne, hqIn_on, hg.2.2.1,
        split_cellClosed_upgrade hk true hqIn_cl
          (by simp only [lineSatClosed_iff_eval, ↓reduceIte]; linarith),
        split_cellClosed_upgrade hk true hg.2.2.2.2
          (by simp only [lineSatClosed_iff_eval, ↓reduceIte]; linarith)⟩
    · rw [F.loMid_read h h2]
      have hg := hfv.edge_geom h (hloMid_mem h h2)
      obtain ⟨ho, hd⟩ := F.loMid_signs h h2
      exact ⟨hg.1, hg.2.1, hg.2.2.1,
        split_cellClosed_upgrade hk true hg.2.2.2.1
          (by simp only [lineSatClosed_iff_eval, ↓reduceIte]; linarith),
        split_cellClosed_upgrade hk true hg.2.2.2.2
          (by simp only [lineSatClosed_iff_eval, ↓reduceIte]; exact hd)⟩
    · obtain ⟨ho, hor, hds, hsu, _, _, _⟩ := hout_ep h h3
      rw [hor, hds, hsu]
      have hg := hfv.edge_geom hOut hOut_mem
      have hne : eOut.origPt ≠ qOut := fun heq ↦ by rw [heq] at ho; linarith
      refine ⟨hne, hg.2.1, hqOut_on,
        split_cellClosed_upgrade hk true hg.2.2.2.1
          (by simp only [lineSatClosed_iff_eval, ↓reduceIte]; linarith),
        split_cellClosed_upgrade hk true hqOut_cl
          (by simp only [lineSatClosed_iff_eval, ↓reduceIte]; linarith)⟩
    · rw [hcLo_read]
      have hne : qOut ≠ qIn := fun heq ↦ by have := congrArg (fun p : Pt ↦ p 0) heq; linarith
      simp only [HalfEdge.origPt_eq, HalfEdge.dstPt_eq, hqOut_mk, hqIn_mk,
        EdgeSupport.toLine_arrLine, getLine_eq_getElem hk]
      exact ⟨hne, hqOut_s0, hqIn_s0,
        split_cellClosed_upgrade hk true hqOut_cl
          (by simp only [lineSatClosed_iff_eval, ↓reduceIte]; linarith),
        split_cellClosed_upgrade hk true hqIn_cl
          (by simp only [lineSatClosed_iff_eval, ↓reduceIte]; linarith)⟩
  · -- `edge_facet`
    intro h hh s' hs' hsne; rw [hfaces_f] at hh; rw [hxm, hym]
    simp only [List.mem_append, List.mem_singleton] at hh
    rcases hh with ((h1 | h2) | h3) | rfl
    · obtain ⟨hor, hds, hsu, _, _, _⟩ := hlo_ep h h1
      have hmid_eq := halfEdge_midPt_eq hor hds
      by_cases hsk : s' = .arrLine k
      · subst hsk
        simp only [suppSign_arrLine, updateSign_self, EdgeSupport.toLine_arrLine,
          getLine_eq_getElem hk, lineSat_true, hmid_eq, Line2D.eval_affine_comb]
        have hd : 0 < s eIn.dstPt := by rcases hIn_ent with ⟨_, hd⟩ | ⟨_, hd⟩ <;> exact hd
        dsimp only [s] at hqIn_s0 hd; linarith
      · have hs'_k : ValidSupport k s' := by
          cases s' with
          | arrLine i =>
            simp only [validSupport_arrLine] at hs' ⊢; have : i ≠ k :=
                fun h ↦ hsk (by rw [h]); omega
          | _ => trivial
        rw [split_suppSign_old σ k true hs'_k]; rw [hsu] at hsne
        rcases hIn_ent with ⟨ho, _⟩ | ⟨ho, _⟩
        · obtain ⟨ht0, ht1, hq_eq⟩ := hqIn_t ho.ne
          have hm2 : (D'.hedges[h]!).midPt =
              (1 - ((1 + s eIn.origPt / (s eIn.origPt - s eIn.dstPt)) / 2)) • eIn.origPt +
              ((1 + s eIn.origPt / (s eIn.origPt - s eIn.dstPt)) / 2) • eIn.dstPt := by
            rw [hmid_eq, hq_eq]; apply pt_ext <;>
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
          rw [hm2]
          exact split_interior_facet hfv hIn_mem (by linarith) (by linarith) hs'_k hsne
        · have hq : qIn = eIn.origPt := by simp only [qIn, ho, edgeCrossPt_zero]
          rw [hmid_eq, hq]
          exact split_interior_facet hfv hIn_mem (by norm_num) (by norm_num) hs'_k hsne
    · rw [F.loMid_read h h2] at hsne ⊢
      by_cases hsk : s' = .arrLine k
      · subst hsk
        simp only [suppSign_arrLine, updateSign_self, EdgeSupport.toLine_arrLine,
          getLine_eq_getElem hk, lineSat_true]
        rw [halfEdge_midPt_eq rfl rfl, Line2D.eval_affine_comb]
        obtain ⟨ho, hd⟩ := F.loMid_signs h h2; linarith
      · have hs'_k : ValidSupport k s' := by
          cases s' with
          | arrLine i =>
            simp only [validSupport_arrLine] at hs' ⊢; have : i ≠ k :=
                fun h ↦ hsk (by rw [h]); omega
          | _ => trivial
        rw [split_suppSign_old σ k true hs'_k]
        exact hfv.edge_facet h (hloMid_mem h h2) s' hs'_k hsne
    · obtain ⟨ho, hor, hds, hsu, _, _, _⟩ := hout_ep h h3
      have hmid_eq := halfEdge_midPt_eq hor hds
      obtain ⟨ht0, ht1, hq_eq⟩ := hqOut_t ho.ne'
      by_cases hsk : s' = .arrLine k
      · subst hsk
        simp only [suppSign_arrLine, updateSign_self, EdgeSupport.toLine_arrLine,
          getLine_eq_getElem hk, lineSat_true, hmid_eq, Line2D.eval_affine_comb]
        dsimp only [s] at ho hqOut_s0; linarith
      · have hs'_k : ValidSupport k s' := by
          cases s' with
          | arrLine i =>
            simp only [validSupport_arrLine] at hs' ⊢; have : i ≠ k :=
                fun h ↦ hsk (by rw [h]); omega
          | _ => trivial
        rw [split_suppSign_old σ k true hs'_k]; rw [hsu] at hsne
        have hm2 : (D'.hedges[h]!).midPt =
            (1 - (s eOut.origPt / (s eOut.origPt - s eOut.dstPt) / 2)) • eOut.origPt +
            (s eOut.origPt / (s eOut.origPt - s eOut.dstPt) / 2) • eOut.dstPt := by
          rw [hmid_eq, hq_eq]; apply pt_ext <;>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
        rw [hm2]
        exact split_interior_facet hfv hOut_mem (by linarith) (by linarith) hs'_k hsne
    · rw [hcLo_read] at hsne ⊢
      have hs'_k : ValidSupport k s' := by
        cases s' with
        | arrLine i =>
          simp only [validSupport_arrLine] at hs' ⊢
          have : i ≠ k := fun heq ↦ hsne (by rw [heq]); omega
        | _ => trivial
      rw [split_suppSign_old σ k true hs'_k]
      exact split_chord_mid_facet hk hq₀ hq₀_on hqIn_s0 hqOut_s0 hqIn_cl hqOut_cl hqIn_lt
        hqOut_gt hs'_k
  · -- `edge_ccw`
    intro h hh q hq; rw [hfaces_f] at hh; rw [hxm, hym] at hq
    obtain ⟨hq_old, hq_k⟩ := split_cellOpen_downgrade hk true hq
    simp only [lineSat_iff_eval, ↓reduceIte] at hq_k
    simp only [List.mem_append, List.mem_singleton] at hh
    rcases hh with ((h1 | h2) | h3) | rfl
    · obtain ⟨hor, hds, _, _, _, _⟩ := hlo_ep h h1; rw [hor, hds]
      have hccw := hfv.edge_ccw hIn hIn_mem q hq_old
      rcases hIn_ent with ⟨ho, _⟩ | ⟨ho, _⟩
      · obtain ⟨_, ht1, hq_eq⟩ := hqIn_t ho.ne
        have hdet_eq : det2 (eIn.dstPt - qIn) (q - qIn) =
            (1 - s eIn.origPt / (s eIn.origPt - s eIn.dstPt)) *
            det2 (eIn.dstPt - eIn.origPt) (q - eIn.origPt) := by
          rw [hq_eq]; simp only [det2_coords, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul]; ring
        rw [hdet_eq]; exact mul_pos (by linarith) hccw
      · have hq : qIn = eIn.origPt := by simp only [qIn, ho, edgeCrossPt_zero]
        rw [hq]; exact hccw
    · rw [F.loMid_read h h2]; exact hfv.edge_ccw h (hloMid_mem h h2) q hq_old
    · obtain ⟨ho, hor, hds, _, _, _, _⟩ := hout_ep h h3; rw [hor, hds]
      obtain ⟨ht0, _, hq_eq⟩ := hqOut_t ho.ne'
      have hccw := hfv.edge_ccw hOut hOut_mem q hq_old
      have hdet_eq : det2 (qOut - eOut.origPt) (q - eOut.origPt) =
          (s eOut.origPt / (s eOut.origPt - s eOut.dstPt)) *
          det2 (eOut.dstPt - eOut.origPt) (q - eOut.origPt) := by
        rw [hq_eq]; simp only [det2_coords, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
      rw [hdet_eq]; exact mul_pos ht0 hccw
    · rw [hcLo_read]
      simp only [HalfEdge.origPt_eq, HalfEdge.dstPt_eq, hqOut_mk, hqIn_mk]
      have hdet_eq : det2 (qIn - qOut) (q - qOut) =
          (qOut 0 - qIn 0) * (Ls[k]).toLine2D.eval q := by
        have hy : ∀ p : Pt, s p = 0 → p 1 = (Ls[k]).slope * p 0 + (Ls[k]).intercept := by
          intro p hp; simp only [s, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
            NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hp; linarith
        simp only [det2_coords, PiLp.sub_apply, NonVerticalLine.toLine2D_a,
          NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c, Line2D.eval_coords,
            hy qIn hqIn_s0, hy qOut hqOut_s0]; ring
      rw [hdet_eq]; exact mul_pos (by linarith) hq_k
  · -- `cyc_chain`
    intro idx hidx
    have hget_idx : (D'.faces[f]!)[idx] = (D'.faces[f]!)[idx]! := (getElem!_pos _ idx hidx).symm
    rw [hget_idx, hfaces_f]; rw [hfaces_f] at hidx
    set cycLo := inLo ++ loMid ++ outLo ++ [hCLo]
    have hinL : inLo.length = 1 := by
      rcases hIn_ent with ⟨ho, _⟩ | ⟨ho, _⟩
      · obtain ⟨_, _, _, hloL, _⟩ := F.in_neg ho; rw [hloL]; rfl
      · obtain ⟨_, hloL, _⟩ := F.in_zero ho; rw [hloL]; rfl
    have hloL : loMid.length = jOut - 1 := by
      dsimp only [loMid]; rw [List.length_drop, List.length_take, hcycRot_len]; omega
    have houtL : outLo.length = if 0 < s eOut.origPt then 1 else 0 := by
      rcases hOut_ex with ⟨ho, _⟩ | ⟨ho, _⟩
      · obtain ⟨_, _, _, hloL, _⟩ := F.out_pos ho; simp [ho, hloL]
      · obtain ⟨_, hloL, _⟩ := F.out_zero ho
        have hnp : ¬ 0 < s eOut.origPt := by linarith
        simp [hnp, hloL]
    have houtL_le : outLo.length ≤ 1 := by split_ifs at houtL <;> omega
    have hcyc_chain : ∀ j, j < cyc.length →
        (D.hedges[cycRot[j]!]!).dstPt =
          (D.hedges[cycRot[(j + 1) % cyc.length]!]!).origPt := F.cycRot_chain
    have hlen_lo : cycLo.length = jOut + outLo.length + 1 := by
      simp only [cycLo, List.length_append, List.length_singleton, hinL, hloL]; omega
    have hloMid_get : ∀ m (hm : m < loMid.length), loMid[m] = cycRot[m + 1]! := by
      intro m hm
      simp only [loMid, List.getElem_drop, List.getElem_take]
      rw [getElem!_pos cycRot (m + 1) (by omega)]; congr 1; omega
    have hget_in : cycLo[0]! = inLo[0]! := by
      simp only [cycLo, List.append_assoc]
      rw [getElem!_pos _ 0 (by simp [hinL]), List.getElem_append_left (by omega),
        getElem!_pos inLo 0 (by omega)]
    have hget_mid : ∀ m (hm : m < loMid.length), cycLo[m + 1]! = loMid[m] := by
      intro m hm
      simp only [cycLo, List.append_assoc]
      rw [getElem!_pos _ (m + 1) (by simp [hinL]; omega),
        List.getElem_append_right (by omega), List.getElem_append_left (by omega)]
      congr 1; omega
    have hget_out : outLo.length = 1 → cycLo[jOut]! = outLo[0]! := by
      intro ho1
      rw [getElem!_pos cycLo jOut (by omega)]
      dsimp only [cycLo]
      rw [List.getElem_append_left (by simp [hinL, hloL, ho1]; omega),
        List.getElem_append_right (by simp [hinL, hloL]; omega),
        getElem!_pos outLo 0 (by omega)]
      congr 1; simp [hinL, hloL]; omega
    have hget_chord : cycLo[jOut + outLo.length]! = hCLo := by
      rw [getElem!_pos cycLo _ (by omega)]
      dsimp only [cycLo]
      rw [List.getElem_append_right (by simp [hinL, hloL]; omega)]
      simp
    by_cases h0 : idx = 0
    · subst h0
      rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < cycLo.length), hget_in]
      have hin0_mem : inLo[0]! ∈ inLo := by
        rw [getElem!_pos inLo 0 (by omega)]; exact List.getElem_mem _
      rw [(hlo_ep _ hin0_mem).2.1]
      by_cases hmid_pos : 0 < loMid.length
      · rw [hget_mid 0 hmid_pos, F.loMid_read _ (List.getElem_mem hmid_pos), hloMid_get 0 hmid_pos]
        have hch0 := hcyc_chain 0 (by omega)
        rw [Nat.mod_eq_of_lt (by omega)] at hch0; exact hch0
      · have hj1 : jOut = 1 := by omega
        have hch0 := hcyc_chain 0 (by omega)
        rw [Nat.mod_eq_of_lt (by omega)] at hch0
        have heq_dst : eIn.dstPt = eOut.origPt := by simpa [eIn, eOut, hIn, hOut, hj1] using hch0
        rcases hOut_ex with ⟨ho, _⟩ | ⟨ho, _⟩
        · have ho1 : outLo.length = 1 := by simp [houtL, ho]
          rw [zero_add, ← hj1, hget_out ho1]
          have hm : outLo[0]! ∈ outLo := by
            rw [getElem!_pos outLo 0 (by omega)]; exact List.getElem_mem _
          rw [(hout_ep _ hm).2.1]; exact heq_dst
        · have ho0 : outLo.length = 0 := by
            have hnp : ¬ 0 < s eOut.origPt := by linarith
            simp [houtL, hnp]
          have hg1 : cycLo[1]! = hCLo := by simpa [hj1, ho0] using hget_chord
          rw [zero_add, hg1, hcLo_read]
          have hq : qOut = eOut.origPt := by simp only [qOut, ho, edgeCrossPt_zero]
          change eIn.dstPt = mkPt (qOut 0) (qOut 1)
          rw [hqOut_mk, hq]; exact heq_dst
    · by_cases hmid : idx < jOut
      · set m := idx - 1
        have hm : m < loMid.length := by omega
        have hidx_eq : idx = m + 1 := by omega
        rw [hidx_eq, hget_mid m hm, F.loMid_read _ (List.getElem_mem hm), hloMid_get m hm]
        have hch := hcyc_chain (m + 1) (by omega)
        rw [Nat.mod_eq_of_lt (by omega)] at hch; rw [hch]
        rw [Nat.mod_eq_of_lt (by omega : m + 1 + 1 < cycLo.length)]
        by_cases hm2 : m + 1 < loMid.length
        · rw [show m + 1 + 1 = (m + 1) + 1 by omega, hget_mid (m + 1) hm2,
            F.loMid_read _ (List.getElem_mem hm2), hloMid_get (m + 1) hm2]
        · have hm_last : m + 1 + 1 = jOut := by omega
          rw [hm_last]
          rcases hOut_ex with ⟨ho, _⟩ | ⟨ho, _⟩
          · have ho1 : outLo.length = 1 := by simp [houtL, ho]
            rw [hget_out ho1]
            have hm0 : outLo[0]! ∈ outLo := by
              rw [getElem!_pos outLo 0 (by omega)]; exact List.getElem_mem _
            rw [(hout_ep _ hm0).2.1]
          · have ho0 : outLo.length = 0 := by
              have hnp : ¬ 0 < s eOut.origPt := by linarith
              simp [houtL, hnp]
            have hgj : cycLo[jOut]! = hCLo := by simpa [ho0] using hget_chord
            rw [hgj, hcLo_read]
            have hq : qOut = eOut.origPt := by simp only [qOut, ho, edgeCrossPt_zero]
            change eOut.origPt = mkPt (qOut 0) (qOut 1)
            rw [hqOut_mk, hq]
      · by_cases hlast : idx = jOut + outLo.length
        · rw [hlast, hget_chord, hcLo_read]
          have hmod0 : (jOut + outLo.length + 1) % cycLo.length = 0 := by
            rw [← hlen_lo, Nat.mod_self]
          rw [hmod0, hget_in]
          have hin0_mem : inLo[0]! ∈ inLo := by
            rw [getElem!_pos inLo 0 (by omega)]; exact List.getElem_mem _
          rw [(hlo_ep _ hin0_mem).1]; exact hqIn_mk
        · have hidx_j : idx = jOut := by omega
          have ho1 : outLo.length = 1 := by omega
          rw [hidx_j, hget_out ho1]
          have hmod : (jOut + 1) % cycLo.length = jOut + outLo.length := by
            rw [ho1, Nat.mod_eq_of_lt (by omega)]
          rw [hmod, hget_chord, hcLo_read]
          have hm0 : outLo[0]! ∈ outLo := by
            rw [getElem!_pos outLo 0 (by omega)]; exact List.getElem_mem _
          rw [(hout_ep _ hm0).2.2.1]; exact hqOut_mk.symm
  · -- `facet_covered`
    intro s' hs' ⟨p, hp0, hp_other⟩
    rw [hfaces_f]; rw [hxm, hym] at hp0 hp_other
    by_cases hsk : s' = .arrLine k
    · subst hsk; exact ⟨hCLo, by simp, by rw [hcLo_read]⟩
    · have hs'_k : ValidSupport k s' := by
        cases s' with
        | arrLine i =>
          simp only [validSupport_arrLine] at hs' ⊢
          have : i ≠ k := fun h ↦ hsk (by rw [h]); omega
        | _ => trivial
      have hpk : 0 < s p := by
        have h1 := hp_other (.arrLine k) (Nat.lt_succ_self k) (Ne.symm hsk)
        simpa [s, getLine_eq_getElem hk] using h1
      obtain ⟨h, hh, hsupp⟩ := hfv.facet_covered s' hs'_k ⟨p, hp0, fun s'' hs'' hne ↦ by
        have := hp_other s'' (validSupport_succ_of_valid hs'') hne
        rwa [split_suppSign_old σ k true hs''] at this⟩
      have hp_cl : cellClosed Ls k D.xm D.ym σ p := by
        intro s'' hs''
        by_cases heq : s'' = s'
        · subst heq; rw [lineSatClosed_iff_eval, hp0]; split_ifs <;> rfl
        · have h1 := hp_other s'' (validSupport_succ_of_valid hs'') heq
          rw [split_suppSign_old σ k true hs'', lineSat_iff_eval] at h1
          rw [lineSatClosed_iff_eval]; split_ifs at h1 ⊢ <;> linarith
      obtain ⟨t, ht0, ht1, hp_seg⟩ := face_edge_subset_segment hfv hh hp_cl (hsupp ▸ hp0)
      have hsp_comb : s p = (1 - t) * s (D.hedges[h]!).origPt + t * s (D.hedges[h]!).dstPt := by
        rw [hp_seg]; exact Line2D.eval_affine_comb _ _ _ _
      have hmem_rot : h ∈ [hIn] ++ loMid ++ [hOut] ++ hiMid :=
        hdecomp ▸ hperm.symm.subset hh
      simp only [List.mem_append, List.mem_singleton] at hmem_rot
      rcases hmem_rot with ((rfl | hlo) | rfl) | hhi
      · obtain ⟨h0, hh0⟩ : ∃ h0, h0 ∈ inLo := by
          rcases hIn_ent with ⟨ho, _⟩ | ⟨ho, _⟩
          · obtain ⟨_, hInLo, _, hloL, _⟩ := F.in_neg ho; exact ⟨hInLo, by simp [hloL]⟩
          · obtain ⟨_, hloL, _⟩ := F.in_zero ho
            have hloL' : inLo = [hIn] := hloL
            exact ⟨hIn, by simp [hloL']⟩
        exact ⟨h0, by simp [hh0], by rw [(hlo_ep h0 hh0).2.2.1]; exact hsupp⟩
      · exact ⟨h, by simp [hlo], by rw [F.loMid_read h hlo]; exact hsupp⟩
      · rcases hOut_ex with ⟨ho, _⟩ | ⟨ho, hd⟩
        · obtain ⟨_, hOutLo, _, hloL, _, _, _, _, _, _, hloE, _⟩ := F.out_pos ho
          exact ⟨hOutLo, by simp [hloL], by rw [hloE]; exact hsupp⟩
        · exfalso; dsimp only [eOut] at ho hd; nlinarith
      · exfalso; obtain ⟨ho, hd⟩ := F.hiMid_signs h hhi; dsimp only [s] at hsp_comb; nlinarith

/-! ### Part 2: Upper child face `fNew = D.faces.size` (`updateSign σ k false`) -/

theorem splitFaceM_faceValid_hi {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    (hk : k < Ls.length) {q₀ : Pt}
    (hq₀ : cellOpen Ls k D.xm D.ym σ q₀) (hq₀_on : (Ls[k]).toLine2D.eval q₀ = 0)
    {prevTwinPair : Option (ℕ × ℕ)} {inLo inHi outLo outHi : List ℕ} {hCLo hCHi : ℕ}
    (F : SplitFrame Ls k hk D f σ q₀ prevTwinPair inLo inHi outLo outHi hCLo hCHi) :
    let res := (splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle
    FaceValid Ls (k + 1) res.dcel D.faces.size (updateSign σ k false) := by
  intro res
  set D' := res.dcel
  set cyc := D.faces[f]!
  set s : Pt → ℝ := (Ls[k]).toLine2D.eval
  set ann := cyc.map (classifyEdgePure D Ls[k])
  set iIn := findIdxPure (fun a : EdgeAnnot ℝ ↦ isEntryCode a.2.2.2.1 a.2.2.2.2) ann
  set cycRot := cyc.drop iIn ++ cyc.take iIn
  set jOut := findIdxPure (fun a : EdgeAnnot ℝ ↦ isExitCode a.2.2.2.1 a.2.2.2.2)
    (ann.drop iIn ++ ann.take iIn)
  set hIn := cycRot[0]!
  set hOut := cycRot[jOut]!
  set loMid := (cycRot.take jOut).drop 1
  set hiMid := cycRot.drop (jOut + 1)
  set eIn := D.hedges[hIn]!
  set eOut := D.hedges[hOut]!
  set qIn := edgeCrossPt eIn (s eIn.origPt) (s eIn.dstPt)
  set qOut := edgeCrossPt eOut (s eOut.origPt) (s eOut.dstPt)
  set fNew := D.faces.size
  have hiIn_lt : iIn < cyc.length := F.iIn_lt
  have hjOut_pos : 0 < jOut := F.jOut_pos
  have hjOut_lt : jOut < cyc.length := F.jOut_lt
  have hdecomp : cycRot = [hIn] ++ loMid ++ [hOut] ++ hiMid := F.cycRot_decomp
  have hperm : cycRot.Perm cyc := F.cycRot_perm
  have hcycRot_len : cycRot.length = cyc.length := by
    simp only [cycRot, List.length_append, List.length_drop, List.length_take]; omega
  have hIn_mem : hIn ∈ cyc := hperm.subset (by rw [hdecomp]; simp)
  have hOut_mem : hOut ∈ cyc := hperm.subset (by rw [hdecomp]; simp)
  have hhiMid_mem : ∀ h ∈ hiMid, h ∈ cyc := fun h hh ↦ hperm.subset (by rw [hdecomp]; simp [hh])
  have hIn_ent : isEntrySign (s eIn.origPt) (s eIn.dstPt) := F.hIn_ent
  have hOut_ex : isExitSign (s eOut.origPt) (s eOut.dstPt) := F.hOut_ex
  have hqIn_lt : qIn 0 < q₀ 0 := F.qIn_lt
  have hqOut_gt : q₀ 0 < qOut 0 := F.qOut_gt
  have hqIn_spec : s qIn = 0 ∧ cellClosed Ls k D.xm D.ym σ qIn ∧
      (eIn.supp.toLine Ls D.xm D.ym).eval qIn = 0 ∧
      (s eIn.origPt ≠ 0 →
        let t := s eIn.origPt / (s eIn.origPt - s eIn.dstPt)
        0 < t ∧ t < 1 ∧ qIn = (1 - t) • eIn.origPt + t • eIn.dstPt) := F.qIn_spec
  have hqOut_spec : s qOut = 0 ∧ cellClosed Ls k D.xm D.ym σ qOut ∧
      (eOut.supp.toLine Ls D.xm D.ym).eval qOut = 0 ∧
      (s eOut.origPt ≠ 0 →
        let t := s eOut.origPt / (s eOut.origPt - s eOut.dstPt)
        0 < t ∧ t < 1 ∧ qOut = (1 - t) • eOut.origPt + t • eOut.dstPt) := F.qOut_spec
  obtain ⟨hqIn_s0, hqIn_cl, hqIn_on, hqIn_t⟩ := hqIn_spec
  obtain ⟨hqOut_s0, hqOut_cl, hqOut_on, hqOut_t⟩ := hqOut_spec
  have hxm : D'.xm = D.xm := F.xm_eq
  have hym : D'.ym = D.ym := F.ym_eq
  have hfsz : D'.faces.size = D.faces.size + 1 := F.faces_sz
  have hhsz : D.hedges.size + 2 ≤ D'.hedges.size := F.hedges_sz
  have hfaces_new : D'.faces[fNew]! = [hCHi] ++ outHi ++ hiMid ++ inHi := F.faces_new
  have hcHi_read : D'.hedges[hCHi]! =
      HalfEdge.mk (qIn 0) (qIn 1) (qOut 0) (qOut 1) (.arrLine k) false (some hCLo) fNew :=
    F.chordHi_read
  have hqIn_mk : mkPt (qIn 0) (qIn 1) = qIn := pt_ext (mkPt_zero _ _) (mkPt_one _ _)
  have hqOut_mk : mkPt (qOut 0) (qOut 1) = qOut := pt_ext (mkPt_zero _ _) (mkPt_one _ _)
  have hout_ep : ∀ h ∈ outHi,
      (D'.hedges[h]!).origPt = qOut ∧ (D'.hedges[h]!).dstPt = eOut.dstPt ∧
      (D'.hedges[h]!).supp = eOut.supp ∧ (D'.hedges[h]!).sign = eOut.sign ∧
      (D'.hedges[h]!).face = fNew ∧ h < D'.hedges.size := by
    intro h hh
    rcases hOut_ex with ⟨ho, _⟩ | ⟨ho, _⟩
    · obtain ⟨hOutHi, _, _, _, hhiL, _, _, hlt, _, _, _, hhiE⟩ := F.out_pos ho
      rw [hhiL, List.mem_singleton] at hh; subst hh
      rw [hhiE]; exact ⟨hqOut_mk, rfl, rfl, rfl, rfl, hlt⟩
    · obtain ⟨_, _, hhiL, hEq⟩ := F.out_zero ho
      have hhiL' : outHi = [hOut] := hhiL
      rw [hhiL', List.mem_singleton] at hh; subst hh
      rw [hEq]
      have hq : qOut = eOut.origPt := by simp only [qOut, ho, edgeCrossPt_zero]
      have hv := hfv.hedges_valid hOut hOut_mem
      exact ⟨hq.symm, rfl, rfl, rfl, rfl, by omega⟩
  have hin_ep : ∀ h ∈ inHi,
      s eIn.origPt < 0 ∧ (D'.hedges[h]!).origPt = eIn.origPt ∧ (D'.hedges[h]!).dstPt = qIn ∧
      (D'.hedges[h]!).supp = eIn.supp ∧ (D'.hedges[h]!).sign = eIn.sign ∧
      (D'.hedges[h]!).face = fNew ∧ h < D'.hedges.size := by
    intro h hh
    rcases hIn_ent with ⟨ho, _⟩ | ⟨ho, _⟩
    · obtain ⟨hInHi, _, _, _, hhiL, _, _, hlt, _, _, hhiE, _, _⟩ := F.in_neg ho
      rw [hhiL, List.mem_singleton] at hh; subst hh
      rw [hhiE]; exact ⟨ho, rfl, hqIn_mk, rfl, rfl, rfl, hlt⟩
    · obtain ⟨_, _, hhiL, _⟩ := F.in_zero ho; rw [hhiL] at hh; cases hh
  refine ⟨by omega, by rw [hxm, hym]; exact cellOpen_updateSign_nonempty hk hq₀ hq₀_on false,
    by rw [hfaces_new]; simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `hedges_valid`
    intro h hh; rw [hfaces_new] at hh
    simp only [List.mem_append, List.mem_singleton] at hh
    rcases hh with ((rfl | h1) | h2) | h3
    · rw [hcHi_read]; exact ⟨F.chord_bounds.2.2.2.1, rfl⟩
    · obtain ⟨_, _, _, _, hf, hlt⟩ := hout_ep h h1; exact ⟨hlt, hf⟩
    · rw [F.hiMid_read h h2]; have hv := hfv.hedges_valid h (hhiMid_mem h h2)
      exact ⟨by omega, rfl⟩
    · obtain ⟨_, _, _, _, _, hf, hlt⟩ := hin_ep h h3; exact ⟨hlt, hf⟩
  · -- `supp_valid`
    intro h hh; rw [hfaces_new] at hh
    simp only [List.mem_append, List.mem_singleton] at hh
    rcases hh with ((rfl | h1) | h2) | h3
    · rw [hcHi_read]; exact ⟨Nat.lt_succ_self k, by simp⟩
    · obtain ⟨_, _, hsu, hsi, _, _⟩ := hout_ep h h1
      have hv := hfv.supp_valid hOut hOut_mem
      rw [hsu, hsi, split_suppSign_old σ k false hv.1]
      exact ⟨validSupport_succ_of_valid hv.1, hv.2⟩
    · rw [F.hiMid_read h h2]
      have hv := hfv.supp_valid h (hhiMid_mem h h2)
      rw [split_suppSign_old σ k false hv.1]
      exact ⟨validSupport_succ_of_valid hv.1, hv.2⟩
    · obtain ⟨_, _, _, hsu, hsi, _, _⟩ := hin_ep h h3
      have hv := hfv.supp_valid hIn hIn_mem
      rw [hsu, hsi, split_suppSign_old σ k false hv.1]
      exact ⟨validSupport_succ_of_valid hv.1, hv.2⟩
  · -- `supp_nodup`
    rw [hfaces_new]
    have hsup_rot : (cycRot.map fun h ↦ (D.hedges[h]!).supp).Nodup :=
      (hperm.map _).nodup_iff.2 hfv.supp_nodup
    rw [hdecomp] at hsup_rot
    have hmap_out : outHi.map (fun h ↦ (D'.hedges[h]!).supp) = [eOut.supp] := by
      rcases hOut_ex with ⟨ho, _⟩ | ⟨ho, _⟩
      · obtain ⟨_, _, _, _, hhiL, _, _, _, _, _, _, hhiE⟩ := F.out_pos ho
        rw [hhiL]; simp only [List.map_singleton]; rw [hhiE]
      · obtain ⟨_, _, hhiL, hEq⟩ := F.out_zero ho
        rw [hhiL]; simp only [List.map_singleton]; rw [hEq]
    have hmap_mid : hiMid.map (fun h ↦ (D'.hedges[h]!).supp) =
        hiMid.map (fun h ↦ (D.hedges[h]!).supp) :=
      List.map_congr_left fun h hh ↦ by rw [F.hiMid_read h hh]
    have hmap_in : inHi.map (fun h ↦ (D'.hedges[h]!).supp) =
        if s eIn.origPt < 0 then [eIn.supp] else [] := by
      rcases hIn_ent with ⟨ho, _⟩ | ⟨ho, _⟩
      · obtain ⟨_, _, _, _, hhiL, _, _, _, _, _, hhiE, _, _⟩ := F.in_neg ho
        rw [hhiL]; simp only [ho, ↓reduceIte, List.map_singleton]; rw [hhiE]
      · obtain ⟨_, _, hhiL, _⟩ := F.in_zero ho
        have hnn : ¬ s eIn.origPt < 0 := by linarith
        simp [hnn, hhiL]
    have hbase_sub : ∀ s' ∈ ([eOut.supp] ++ hiMid.map (fun h ↦ (D.hedges[h]!).supp) ++
        if s eIn.origPt < 0 then [eIn.supp] else []), ValidSupport k s' := by
      intro s' hs'; simp only [List.mem_append, List.mem_singleton] at hs'
      rcases hs' with (rfl | h2) | h3
      · exact (hfv.supp_valid hOut hOut_mem).1
      · obtain ⟨h, hh, rfl⟩ := List.mem_map.1 h2; exact (hfv.supp_valid h (hhiMid_mem h hh)).1
      · split_ifs at h3
        · simp only [List.mem_singleton] at h3; subst h3; exact (hfv.supp_valid hIn hIn_mem).1
        · cases h3
    have hbase_nd : ([eOut.supp] ++ hiMid.map (fun h ↦ (D.hedges[h]!).supp) ++
        if s eIn.origPt < 0 then [eIn.supp] else []).Nodup := by
      simp only [List.map_append, List.append_assoc, List.singleton_append] at hsup_rot
      have htail : (eOut.supp :: hiMid.map (fun h ↦ (D.hedges[h]!).supp)).Nodup :=
        (List.nodup_append.1 (List.nodup_cons.1 hsup_rot).2).2.1
      split_ifs
      · rw [List.singleton_append]
        have hnot_in : eIn.supp ∉ eOut.supp :: hiMid.map (fun h ↦ (D.hedges[h]!).supp) := fun hm ↦
          (List.nodup_cons.1 hsup_rot).1 (List.mem_append_right _ hm)
        exact List.nodup_append.2 ⟨htail, List.nodup_singleton _, fun x hx y hy hxy ↦ by
          simp only [List.mem_singleton] at hy; subst hy; subst hxy; exact hnot_in hx⟩
      · simpa using htail
    simp only [List.map_append, List.map_singleton, hmap_out, hmap_mid, hmap_in, hcHi_read]
    simp only [List.append_assoc, List.cons_append]
    rw [List.nodup_cons]
    refine ⟨fun hm ↦ ?_, by simpa [List.append_assoc] using hbase_nd⟩
    have hv := hbase_sub (.arrLine k) (by simpa [List.append_assoc] using hm)
    simp only [validSupport_arrLine] at hv; omega
  · -- `edge_geom`
    intro h hh; rw [hfaces_new] at hh; rw [hxm, hym]
    simp only [List.mem_append, List.mem_singleton] at hh
    rcases hh with ((rfl | h1) | h2) | h3
    · rw [hcHi_read]
      have hne : qIn ≠ qOut := fun heq ↦ by have := congrArg (fun p : Pt ↦ p 0) heq; linarith
      simp only [HalfEdge.origPt_eq, HalfEdge.dstPt_eq, hqOut_mk, hqIn_mk,
        EdgeSupport.toLine_arrLine, getLine_eq_getElem hk]
      exact ⟨hne, hqIn_s0, hqOut_s0,
        split_cellClosed_upgrade hk false hqIn_cl
          (by simp only [lineSatClosed_iff_eval, Bool.false_eq_true, ↓reduceIte]; linarith),
        split_cellClosed_upgrade hk false hqOut_cl
          (by simp only [lineSatClosed_iff_eval, Bool.false_eq_true, ↓reduceIte]; linarith)⟩
    · obtain ⟨hor, hds, hsu, _, _, _⟩ := hout_ep h h1
      rw [hor, hds, hsu]
      have hg := hfv.edge_geom hOut hOut_mem
      have hd_neg : s eOut.dstPt < 0 := by rcases hOut_ex with ⟨_, hd⟩ | ⟨_, hd⟩ <;> exact hd
      have hne : qOut ≠ eOut.dstPt := fun heq ↦ by rw [← heq] at hd_neg; linarith
      refine ⟨hne, hqOut_on, hg.2.2.1,
        split_cellClosed_upgrade hk false hqOut_cl
          (by simp only [lineSatClosed_iff_eval, Bool.false_eq_true, ↓reduceIte]; linarith),
        split_cellClosed_upgrade hk false hg.2.2.2.2
          (by simp only [lineSatClosed_iff_eval, Bool.false_eq_true, ↓reduceIte]; linarith)⟩
    · rw [F.hiMid_read h h2]
      have hg := hfv.edge_geom h (hhiMid_mem h h2)
      obtain ⟨ho, hd⟩ := F.hiMid_signs h h2
      exact ⟨hg.1, hg.2.1, hg.2.2.1,
        split_cellClosed_upgrade hk false hg.2.2.2.1
          (by simp only [lineSatClosed_iff_eval, Bool.false_eq_true,
            ↓reduceIte]; exact le_of_lt ho),
        split_cellClosed_upgrade hk false hg.2.2.2.2
          (by simp only [lineSatClosed_iff_eval, Bool.false_eq_true, ↓reduceIte]; exact hd)⟩
    · obtain ⟨ho, hor, hds, hsu, _, _, _⟩ := hin_ep h h3
      rw [hor, hds, hsu]
      have hg := hfv.edge_geom hIn hIn_mem
      have hne : eIn.origPt ≠ qIn := fun heq ↦ by rw [heq] at ho; linarith
      refine ⟨hne, hg.2.1, hqIn_on,
        split_cellClosed_upgrade hk false hg.2.2.2.1
          (by simp only [lineSatClosed_iff_eval, Bool.false_eq_true, ↓reduceIte]; linarith),
        split_cellClosed_upgrade hk false hqIn_cl
          (by simp only [lineSatClosed_iff_eval, Bool.false_eq_true, ↓reduceIte]; linarith)⟩
  · -- `edge_facet`
    intro h hh s' hs' hsne; rw [hfaces_new] at hh; rw [hxm, hym]
    simp only [List.mem_append, List.mem_singleton] at hh
    rcases hh with ((rfl | h1) | h2) | h3
    · rw [hcHi_read] at hsne ⊢
      have hmid_comm :
          (HalfEdge.mk (qIn 0) (qIn 1) (qOut 0) (qOut 1) (.arrLine k) false (some hCLo)
            fNew).midPt = mkPt ((qOut 0 + qIn 0) / 2) ((qOut 1 + qIn 1) / 2) := by
        apply pt_ext <;> simp [HalfEdge.midPt_eq] <;> ring
      rw [hmid_comm]
      have hs'_k : ValidSupport k s' := by
        cases s' with
        | arrLine i =>
          simp only [validSupport_arrLine] at hs' ⊢
          have : i ≠ k := fun heq ↦ hsne (by rw [heq]); omega
        | _ => trivial
      rw [split_suppSign_old σ k false hs'_k]
      exact split_chord_mid_facet hk hq₀ hq₀_on hqIn_s0 hqOut_s0 hqIn_cl hqOut_cl hqIn_lt
        hqOut_gt hs'_k
    · obtain ⟨hor, hds, hsu, _, _, _⟩ := hout_ep h h1
      have hmid_eq := halfEdge_midPt_eq hor hds
      by_cases hsk : s' = .arrLine k
      · subst hsk
        simp only [suppSign_arrLine, updateSign_self, EdgeSupport.toLine_arrLine,
          getLine_eq_getElem hk, lineSat_false, hmid_eq, Line2D.eval_affine_comb]
        have hd : s eOut.dstPt < 0 := by rcases hOut_ex with ⟨_, hd⟩ | ⟨_, hd⟩ <;> exact hd
        dsimp only [s] at hqOut_s0 hd; linarith
      · have hs'_k : ValidSupport k s' := by
          cases s' with
          | arrLine i =>
            simp only [validSupport_arrLine] at hs' ⊢; have : i ≠ k :=
                fun h ↦ hsk (by rw [h]); omega
          | _ => trivial
        rw [split_suppSign_old σ k false hs'_k]; rw [hsu] at hsne
        rcases hOut_ex with ⟨ho, _⟩ | ⟨ho, _⟩
        · obtain ⟨ht0, ht1, hq_eq⟩ := hqOut_t ho.ne'
          have hm2 : (D'.hedges[h]!).midPt =
              (1 - ((1 + s eOut.origPt / (s eOut.origPt - s eOut.dstPt)) / 2)) • eOut.origPt +
              ((1 + s eOut.origPt / (s eOut.origPt - s eOut.dstPt)) / 2) • eOut.dstPt := by
            rw [hmid_eq, hq_eq]; apply pt_ext <;>
              simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
          rw [hm2]
          exact split_interior_facet hfv hOut_mem (by linarith) (by linarith) hs'_k hsne
        · have hq : qOut = eOut.origPt := by simp only [qOut, ho, edgeCrossPt_zero]
          rw [hmid_eq, hq]
          exact split_interior_facet hfv hOut_mem (by norm_num) (by norm_num) hs'_k hsne
    · rw [F.hiMid_read h h2] at hsne ⊢
      by_cases hsk : s' = .arrLine k
      · subst hsk
        simp only [suppSign_arrLine, updateSign_self, EdgeSupport.toLine_arrLine,
          getLine_eq_getElem hk, lineSat_false]
        have hmeq : ({ D.hedges[h]! with face := fNew }).midPt = (D.hedges[h]!).midPt := rfl
        rw [hmeq, halfEdge_midPt_eq rfl rfl, Line2D.eval_affine_comb]
        obtain ⟨ho, hd⟩ := F.hiMid_signs h h2; linarith
      · have hs'_k : ValidSupport k s' := by
          cases s' with
          | arrLine i =>
            simp only [validSupport_arrLine] at hs' ⊢; have : i ≠ k :=
                fun h ↦ hsk (by rw [h]); omega
          | _ => trivial
        rw [split_suppSign_old σ k false hs'_k]
        exact hfv.edge_facet h (hhiMid_mem h h2) s' hs'_k hsne
    · obtain ⟨ho, hor, hds, hsu, _, _, _⟩ := hin_ep h h3
      have hmid_eq := halfEdge_midPt_eq hor hds
      obtain ⟨ht0, ht1, hq_eq⟩ := hqIn_t ho.ne
      by_cases hsk : s' = .arrLine k
      · subst hsk
        simp only [suppSign_arrLine, updateSign_self, EdgeSupport.toLine_arrLine,
          getLine_eq_getElem hk, lineSat_false, hmid_eq, Line2D.eval_affine_comb]
        dsimp only [s] at ho hqIn_s0; linarith
      · have hs'_k : ValidSupport k s' := by
          cases s' with
          | arrLine i =>
            simp only [validSupport_arrLine] at hs' ⊢; have : i ≠ k :=
                fun h ↦ hsk (by rw [h]); omega
          | _ => trivial
        rw [split_suppSign_old σ k false hs'_k]; rw [hsu] at hsne
        have hm2 : (D'.hedges[h]!).midPt =
            (1 - (s eIn.origPt / (s eIn.origPt - s eIn.dstPt) / 2)) • eIn.origPt +
            (s eIn.origPt / (s eIn.origPt - s eIn.dstPt) / 2) • eIn.dstPt := by
          rw [hmid_eq, hq_eq]; apply pt_ext <;>
            simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring
        rw [hm2]
        exact split_interior_facet hfv hIn_mem (by linarith) (by linarith) hs'_k hsne
  · -- `edge_ccw`
    intro h hh q hq; rw [hfaces_new] at hh; rw [hxm, hym] at hq
    obtain ⟨hq_old, hq_k⟩ := split_cellOpen_downgrade hk false hq
    simp only [lineSat_iff_eval, Bool.false_eq_true, ↓reduceIte] at hq_k
    simp only [List.mem_append, List.mem_singleton] at hh
    rcases hh with ((rfl | h1) | h2) | h3
    · rw [hcHi_read]
      simp only [HalfEdge.origPt_eq, HalfEdge.dstPt_eq, hqOut_mk, hqIn_mk]
      have hdet_eq : det2 (qOut - qIn) (q - qIn) =
          (qOut 0 - qIn 0) * (-(Ls[k]).toLine2D.eval q) := by
        have hy : ∀ p : Pt, s p = 0 → p 1 = (Ls[k]).slope * p 0 + (Ls[k]).intercept := by
          intro p hp; simp only [s, NonVerticalLine.toLine2D_a, NonVerticalLine.toLine2D_b,
            NonVerticalLine.toLine2D_c, Line2D.eval_coords] at hp; linarith
        simp only [det2_coords, PiLp.sub_apply, NonVerticalLine.toLine2D_a,
          NonVerticalLine.toLine2D_b, NonVerticalLine.toLine2D_c, Line2D.eval_coords,
            hy qIn hqIn_s0, hy qOut hqOut_s0]; ring
      rw [hdet_eq]; exact mul_pos (by linarith) (by linarith)
    · obtain ⟨hor, hds, _, _, _, _⟩ := hout_ep h h1; rw [hor, hds]
      have hccw := hfv.edge_ccw hOut hOut_mem q hq_old
      rcases hOut_ex with ⟨ho, _⟩ | ⟨ho, _⟩
      · obtain ⟨_, ht1, hq_eq⟩ := hqOut_t ho.ne'
        have hdet_eq : det2 (eOut.dstPt - qOut) (q - qOut) =
            (1 - s eOut.origPt / (s eOut.origPt - s eOut.dstPt)) *
            det2 (eOut.dstPt - eOut.origPt) (q - eOut.origPt) := by
          rw [hq_eq]; simp only [det2_coords, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul]; ring
        rw [hdet_eq]; exact mul_pos (by linarith) hccw
      · have hq : qOut = eOut.origPt := by simp only [qOut, ho, edgeCrossPt_zero]
        rw [hq]; exact hccw
    · rw [F.hiMid_read h h2]; exact hfv.edge_ccw h (hhiMid_mem h h2) q hq_old
    · obtain ⟨ho, hor, hds, _, _, _, _⟩ := hin_ep h h3; rw [hor, hds]
      obtain ⟨ht0, _, hq_eq⟩ := hqIn_t ho.ne
      have hccw := hfv.edge_ccw hIn hIn_mem q hq_old
      have hdet_eq : det2 (qIn - eIn.origPt) (q - eIn.origPt) =
          (s eIn.origPt / (s eIn.origPt - s eIn.dstPt)) *
          det2 (eIn.dstPt - eIn.origPt) (q - eIn.origPt) := by
        rw [hq_eq]; simp only [det2_coords, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
          smul_eq_mul]; ring
      rw [hdet_eq]; exact mul_pos ht0 hccw
  · -- `cyc_chain`
    intro idx hidx
    have hget_idx : (D'.faces[fNew]!)[idx] = (D'.faces[fNew]!)[idx]! :=
      (getElem!_pos _ idx hidx).symm
    rw [hget_idx, hfaces_new]; rw [hfaces_new] at hidx
    set cycHi := [hCHi] ++ outHi ++ hiMid ++ inHi
    have houtL : outHi.length = 1 := by
      rcases hOut_ex with ⟨ho, _⟩ | ⟨ho, _⟩
      · obtain ⟨_, _, _, _, hhiL, _⟩ := F.out_pos ho; rw [hhiL]; rfl
      · obtain ⟨_, _, hhiL, _⟩ := F.out_zero ho; rw [hhiL]; rfl
    have hhiL : hiMid.length = cyc.length - (jOut + 1) := by
      dsimp only [hiMid]; rw [List.length_drop, hcycRot_len]
    have hinL : inHi.length = if s eIn.origPt < 0 then 1 else 0 := by
      rcases hIn_ent with ⟨ho, _⟩ | ⟨ho, _⟩
      · obtain ⟨_, _, _, _, hhiL, _⟩ := F.in_neg ho; simp [ho, hhiL]
      · obtain ⟨_, _, hhiL, _⟩ := F.in_zero ho
        have hnn : ¬ s eIn.origPt < 0 := by linarith
        simp [hnn, hhiL]
    have hinL_le : inHi.length ≤ 1 := by split_ifs at hinL <;> omega
    have hcyc_chain : ∀ j, j < cyc.length →
        (D.hedges[cycRot[j]!]!).dstPt =
          (D.hedges[cycRot[(j + 1) % cyc.length]!]!).origPt := F.cycRot_chain
    have hlen_hi : cycHi.length = 2 + hiMid.length + inHi.length := by
      simp only [cycHi, List.length_append, List.length_singleton, houtL]
    have hhiMid_get : ∀ m (hm : m < hiMid.length), hiMid[m] = cycRot[jOut + 1 + m]! := by
      intro m hm
      simp only [hiMid, List.getElem_drop]
      rw [getElem!_pos cycRot (jOut + 1 + m) (by omega)]
    have hget0 : cycHi[0]! = hCHi := by simp [cycHi]
    have hget1 : cycHi[1]! = outHi[0]! := by
      dsimp only [cycHi]
      rw [getElem!_pos _ 1 (by simp [houtL]),
        List.getElem_append_left (by simp [houtL]),
        List.getElem_append_left (by simp [houtL]),
        List.getElem_append_right (by simp), getElem!_pos outHi 0 (by omega)]
      rfl
    have hget_mid : ∀ m (hm : m < hiMid.length), cycHi[m + 2]! = hiMid[m] := by
      intro m hm
      dsimp only [cycHi]
      rw [getElem!_pos _ (m + 2) (by simp [houtL]; omega),
        List.getElem_append_left (by simp [houtL]; omega),
        List.getElem_append_right (by simp [houtL])]
      congr 1; simp [houtL]
    have hget_in : inHi.length = 1 → cycHi[2 + hiMid.length]! = inHi[0]! := by
      intro h1
      dsimp only [cycHi]
      rw [getElem!_pos _ (2 + hiMid.length) (by simp [houtL, h1]; omega),
        List.getElem_append_right (by simp [houtL]),
        getElem!_pos inHi 0 (by omega)]
      congr 1; simp [houtL]; omega
    by_cases h0 : idx = 0
    · subst h0
      rw [Nat.mod_eq_of_lt (by omega : 0 + 1 < cycHi.length), hget0, hget1, hcHi_read]
      have hm0 : outHi[0]! ∈ outHi := by
        rw [getElem!_pos outHi 0 (by omega)]; exact List.getElem_mem _
      rw [(hout_ep _ hm0).1]; exact hqOut_mk
    · by_cases h1 : idx = 1
      · subst h1
        rw [hget1]
        have hm0 : outHi[0]! ∈ outHi := by
          rw [getElem!_pos outHi 0 (by omega)]; exact List.getElem_mem _
        rw [(hout_ep _ hm0).2.1]
        by_cases hmid_pos : 0 < hiMid.length
        · rw [Nat.mod_eq_of_lt (by omega : 1 + 1 < cycHi.length), hget_mid 0 hmid_pos,
            F.hiMid_read _ (List.getElem_mem hmid_pos), hhiMid_get 0 hmid_pos]
          have hch := hcyc_chain jOut hjOut_lt
          rw [Nat.mod_eq_of_lt (by omega)] at hch; exact hch
        · have hj_last : jOut + 1 = cyc.length := by omega
          have hch := hcyc_chain jOut hjOut_lt
          rw [hj_last, Nat.mod_self] at hch
          have heq_dst : eOut.dstPt = eIn.origPt := hch
          rcases hIn_ent with ⟨ho, _⟩ | ⟨ho, _⟩
          · have hin1 : inHi.length = 1 := by simp [hinL, ho]
            have hm2 : (1 + 1) % cycHi.length = 2 + hiMid.length := by
              have hz : hiMid.length = 0 := by omega
              rw [hz, add_zero, Nat.mod_eq_of_lt (by omega)]
            rw [hm2, hget_in hin1]
            have hmi : inHi[0]! ∈ inHi := by
              rw [getElem!_pos inHi 0 (by omega)]; exact List.getElem_mem _
            rw [(hin_ep _ hmi).2.1]; exact heq_dst
          · have hin0 : inHi.length = 0 := by
              have hnn : ¬ s eIn.origPt < 0 := by linarith
              simp [hinL, hnn]
            have hm2 : (1 + 1) % cycHi.length = 0 := by
              have : cycHi.length = 2 := by omega
              rw [this, Nat.mod_self]
            rw [hm2, hget0, hcHi_read]
            have hq : qIn = eIn.origPt := by simp only [qIn, ho, edgeCrossPt_zero]
            change eOut.dstPt = mkPt (qIn 0) (qIn 1)
            rw [hqIn_mk, hq]; exact heq_dst
      · by_cases hmid : idx < 2 + hiMid.length
        · set m := idx - 2
          have hm : m < hiMid.length := by omega
          have hidx_eq : idx = m + 2 := by omega
          rw [hidx_eq, hget_mid m hm, F.hiMid_read _ (List.getElem_mem hm), hhiMid_get m hm]
          have hch := hcyc_chain (jOut + 1 + m) (by omega)
          by_cases hm2 : m + 1 < hiMid.length
          · rw [Nat.mod_eq_of_lt (by omega : jOut + 1 + m + 1 < cyc.length)] at hch
            rw [Nat.mod_eq_of_lt (by omega : m + 2 + 1 < cycHi.length),
              show m + 2 + 1 = (m + 1) + 2 by omega, hget_mid (m + 1) hm2,
              F.hiMid_read _ (List.getElem_mem hm2), hhiMid_get (m + 1) hm2]
            have hidx_r : jOut + 1 + (m + 1) = jOut + 1 + m + 1 := by omega
            rw [hidx_r]; exact hch
          · have hlast_rot : jOut + 1 + m + 1 = cyc.length := by omega
            rw [hlast_rot, Nat.mod_self] at hch
            have heq_dst : (D.hedges[cycRot[jOut + 1 + m]!]!).dstPt = eIn.origPt := hch
            rcases hIn_ent with ⟨ho, _⟩ | ⟨ho, _⟩
            · have hin1 : inHi.length = 1 := by simp [hinL, ho]
              have hmod_hi : (m + 2 + 1) % cycHi.length = 2 + hiMid.length := by
                have : m + 2 + 1 = 2 + hiMid.length := by omega
                rw [this, Nat.mod_eq_of_lt (by omega)]
              rw [hmod_hi, hget_in hin1]
              have hmi : inHi[0]! ∈ inHi := by
                rw [getElem!_pos inHi 0 (by omega)]; exact List.getElem_mem _
              rw [(hin_ep _ hmi).2.1]; exact heq_dst
            · have hin0 : inHi.length = 0 := by
                have hnn : ¬ s eIn.origPt < 0 := by linarith
                simp [hinL, hnn]
              have hmod_hi : (m + 2 + 1) % cycHi.length = 0 := by
                have : m + 2 + 1 = cycHi.length := by omega
                rw [this, Nat.mod_self]
              rw [hmod_hi, hget0, hcHi_read]
              have hq : qIn = eIn.origPt := by simp only [qIn, ho, edgeCrossPt_zero]
              change (D.hedges[cycRot[jOut + 1 + m]!]!).dstPt = mkPt (qIn 0) (qIn 1)
              rw [hqIn_mk, hq]; exact heq_dst
        · have hidx_eq : idx = 2 + hiMid.length := by omega
          have hin1 : inHi.length = 1 := by omega
          rw [hidx_eq, hget_in hin1]
          have hmod0 : (2 + hiMid.length + 1) % cycHi.length = 0 := by
            have : 2 + hiMid.length + 1 = cycHi.length := by omega
            rw [this, Nat.mod_self]
          rw [hmod0, hget0, hcHi_read]
          have hmi : inHi[0]! ∈ inHi := by
            rw [getElem!_pos inHi 0 (by omega)]; exact List.getElem_mem _
          rw [(hin_ep _ hmi).2.2.1]; exact hqIn_mk.symm
  · -- `facet_covered`
    intro s' hs' ⟨p, hp0, hp_other⟩
    rw [hfaces_new]; rw [hxm, hym] at hp0 hp_other
    by_cases hsk : s' = .arrLine k
    · subst hsk; exact ⟨hCHi, by simp, by rw [hcHi_read]⟩
    · have hs'_k : ValidSupport k s' := by
        cases s' with
        | arrLine i =>
          simp only [validSupport_arrLine] at hs' ⊢
          have : i ≠ k := fun h ↦ hsk (by rw [h]); omega
        | _ => trivial
      have hpk : s p < 0 := by
        have h1 := hp_other (.arrLine k) (Nat.lt_succ_self k) (Ne.symm hsk)
        simpa [s, getLine_eq_getElem hk] using h1
      obtain ⟨h, hh, hsupp⟩ := hfv.facet_covered s' hs'_k ⟨p, hp0, fun s'' hs'' hne ↦ by
        have := hp_other s'' (validSupport_succ_of_valid hs'') hne
        rwa [split_suppSign_old σ k false hs''] at this⟩
      have hp_cl : cellClosed Ls k D.xm D.ym σ p := by
        intro s'' hs''
        by_cases heq : s'' = s'
        · subst heq; rw [lineSatClosed_iff_eval, hp0]; split_ifs <;> rfl
        · have h1 := hp_other s'' (validSupport_succ_of_valid hs'') heq
          rw [split_suppSign_old σ k false hs'', lineSat_iff_eval] at h1
          rw [lineSatClosed_iff_eval]; split_ifs at h1 ⊢ <;> linarith
      obtain ⟨t, ht0, ht1, hp_seg⟩ := face_edge_subset_segment hfv hh hp_cl (hsupp ▸ hp0)
      have hsp_comb : s p = (1 - t) * s (D.hedges[h]!).origPt + t * s (D.hedges[h]!).dstPt := by
        rw [hp_seg]; exact Line2D.eval_affine_comb _ _ _ _
      have hmem_rot : h ∈ [hIn] ++ loMid ++ [hOut] ++ hiMid :=
        hdecomp ▸ hperm.symm.subset hh
      simp only [List.mem_append, List.mem_singleton] at hmem_rot
      rcases hmem_rot with ((rfl | hlo) | rfl) | hhi
      · rcases hIn_ent with ⟨ho, _⟩ | ⟨ho, hd⟩
        · obtain ⟨hInHi, _, _, _, hhiL, _, _, _, _, _, hhiE, _, _⟩ := F.in_neg ho
          exact ⟨hInHi, by simp [hhiL], by rw [hhiE]; exact hsupp⟩
        · exfalso; dsimp only [eIn] at ho hd; nlinarith
      · exfalso; obtain ⟨ho, hd⟩ := F.loMid_signs h hlo; dsimp only [s] at hsp_comb; nlinarith
      · obtain ⟨h0, hh0⟩ : ∃ h0, h0 ∈ outHi := by
          rcases hOut_ex with ⟨ho, _⟩ | ⟨ho, _⟩
          · obtain ⟨hOutHi, _, _, _, hhiL, _⟩ := F.out_pos ho; exact ⟨hOutHi, by simp [hhiL]⟩
          · obtain ⟨_, _, hhiL, _⟩ := F.out_zero ho
            have hhiL' : outHi = [hOut] := hhiL
            exact ⟨hOut, by simp [hhiL']⟩
        exact ⟨h0, by simp [hh0], by rw [(hout_ep h0 hh0).2.2.1]; exact hsupp⟩
      · exact ⟨h, by simp [hhi], by rw [F.hiMid_read h hhi]; exact hsupp⟩

/-! ### Part 3: Combined `eval_splitFaceM` theorem -/

/-- **Complete Correctness & Frame Theorem for `splitFaceM`**. -/
theorem eval_splitFaceM {Ls : List NonVerticalLine} {k : ℕ} {D : LineArrDCEL ℝ}
    {f : ℕ} {σ : ℕ → Bool} (hfv : FaceValid Ls k D f σ)
    (hk : k < Ls.length) (hnodup : Ls.Nodup) (hB : BBoxValid Ls D.xm D.ym)
    {q₀ : Pt} (hq₀ : cellOpen Ls k D.xm D.ym σ q₀) (hq₀_on : (Ls[k]).toLine2D.eval q₀ = 0)
    (prevTwinPair : Option (ℕ × ℕ))
    (hprev_ok : ∀ th tl, prevTwinPair = some (th, tl) →
      th < D.hedges.size ∧ tl < D.hedges.size ∧ th ≠ tl ∧
      th ∉ D.faces[f]! ∧ tl ∉ D.faces[f]!) :
    ∃ inLo inHi outLo outHi hCLo hCHi,
      SplitFrame Ls k hk D f σ q₀ prevTwinPair inLo inHi outLo outHi hCLo hCHi ∧
      FaceValid Ls (k + 1)
        ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).dcel
        f (updateSign σ k true) ∧
      FaceValid Ls (k + 1)
        ((splitFaceM D k (Ls[k]).toData f prevTwinPair).eval realGeomOracle).dcel
        D.faces.size (updateSign σ k false) := by
  obtain ⟨inLo, inHi, outLo, outHi, hCLo, hCHi, F⟩ :=
    exists_splitFrame hfv hk hnodup hB hq₀ hq₀_on prevTwinPair hprev_ok
  exact ⟨inLo, inHi, outLo, outHi, hCLo, hCHi, F,
    splitFaceM_faceValid_lo hfv hk hq₀ hq₀_on F,
    splitFaceM_faceValid_hi hfv hk hq₀ hq₀_on F⟩

end Papers.arxiv_2604_23330

end
