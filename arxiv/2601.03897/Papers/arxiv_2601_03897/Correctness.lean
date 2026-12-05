module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziad Ismaili Alaoui, Detlef Plump,
   "Implementing Binary Search Trees in GP 2 (Extended Abstract)", arXiv:2601.03897v1,
   https://arxiv.org/abs/2601.03897v1, DOI: https://doi.org/10.4204/EPTCS.440.2. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_03897.LoopSteps
import Mathlib.Tactic.Linarith

/-!
# Deletion Correctness and End-to-End Correctness of `repairedMainProg`

This module proves termination, correctness, and telescoping height-linear step/work bounds for
`repairedDeleteProg` (all three deletion cases, including all six `swap1`–`swap6` LKCLS rules) and
assembles the end-to-end whole-program correctness theorem `repairedMain_correct`.

## Main results

- `repairedDelete_correct`: full existence, universal soundness, exact `eraseLeftMax` BST update,
  dashed-edge preservation, and telescoping bound `steps ≤ nt.height + 10`,
  `work ≤ steps * (4 * ruleWorkConst)`.
- `repairedMain_correct`: end-to-end correctness of `repairedMainProg` on every `IsValidInput`,
  yielding exact agreement with `execOps`, `SearchDashedSpec`, and the garbage-node reachability
  characterization (`GraphState.unmarkedReach_from_green_iff`).
-/

public section

namespace Papers.arxiv_2601_03897

open Cslib.DataStructure

private theorem ruleSetCost_swap1234_le {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {nt : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase) :
    ruleSetCost rootedMatchWork G [ruleSwap1, ruleSwap2, ruleSwap3, ruleSwap4] ≤
      4 * ruleWorkConst := by
  have h := ruleSetCost_le_of_forall (cost := rootedMatchWork) (G := G)
    (rs := [ruleSwap1, ruleSwap2, ruleSwap3, ruleSwap4]) (B := ruleWorkConst) (fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
        exact hs.rootedMatchWork_le_const (by simp))
  simpa using h

private theorem ruleSetCost_swap56_le {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {nt : NodeTree} {phase : Phase}
    (hs : GraphState G instIds ops idx g nt phase) :
    ruleSetCost rootedMatchWork G [ruleSwap5, ruleSwap6] ≤ 2 * ruleWorkConst := by
  have h := ruleSetCost_le_of_forall (cost := rootedMatchWork) (G := G)
    (rs := [ruleSwap5, ruleSwap6]) (B := ruleWorkConst) (fun r hr ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl <;>
        exact hs.rootedMatchWork_le_const (by simp))
  simpa using h

/-! ### `Case1`, `Case2`, `Case3`, and `repairedDeleteProg` -/

/-- Helper evaluating `try repairedCase1Prog else repairedCase2Prog` on a `.cursor v` state whose
right subtree is empty. -/
private theorem eval_case12_of_nil_right {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g v : ℕ} {kv : ℤ} {lv nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.cursor v))
    (hsub : NodeTree.subtreeAt v nt = some (.node (v, kv) lv .nil)) :
    (∃ H steps work,
      Eval rootedMatchWork (.tryElse repairedCase1Prog repairedCase2Prog) G (.ok H) steps work) ∧
    (∀ res steps work,
      Eval rootedMatchWork (.tryElse repairedCase1Prog repairedCase2Prog) G res steps work →
      ∃ H, res = .ok H ∧
        GraphState H instIds ops idx g (NodeTree.removeNode v nt) .quiescent ∧
        steps ≤ 2 ∧ work ≤ steps * ruleWorkConst ∧
        (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
          SearchDashedSpec H instIds ops processed hLen)) := by
  have hLeaf := ruleDeleteLeaf_spec hs hsub
  have hMidl := ruleDeleteMidl_spec hs hsub
  have hCostL : rootedMatchWork G ruleDeleteLeaf ≤ ruleWorkConst :=
    hs.rootedMatchWork_le_const (by simp)
  have hCostM : rootedMatchWork G ruleDeleteMidl ≤ ruleWorkConst :=
    hs.rootedMatchWork_le_const (by simp)
  constructor
  · cases lv with
    | nil =>
      obtain ⟨H, hstep⟩ := hLeaf.1.mpr ⟨rfl, rfl⟩
      exact ⟨H, _, _, .tryOk (.tryOk (.ruleOk hstep) (.skip H)) (.skip H)⟩
    | node _ _ _ =>
      have hnoL : ¬ RuleApplicable ruleDeleteLeaf G := by rw [hLeaf.1]; simp
      obtain ⟨H, hstep⟩ := hMidl.1.mpr (Or.inl ⟨by simp, rfl⟩)
      exact ⟨H, _, _, .tryFail (.tryFail (.ruleFail hnoL) (.fail G))
        (.tryOk (.ruleOk hstep) (.skip H))⟩
  · intro res steps work hev
    cases hev with
    | tryBrk hc =>
      cases hc with
      | tryOk hl hsk => cases hl; cases hsk
      | tryFail _ hf => cases hf
      | tryBrk hl => cases hl
    | tryOk hc hsk =>
      cases hsk with
      | skip _ =>
        cases hc with
        | tryOk hl hsk' =>
          cases hsk' with
          | skip _ =>
            cases hl with
            | ruleOk hstep =>
              obtain ⟨_, _, hs', hsd'⟩ := hLeaf.2 _ hstep
              exact ⟨_, rfl, hs', by omega, by omega, hsd'⟩
        | tryFail _ hf => cases hf
    | tryFail hc h2 =>
      cases hc with
      | tryOk _ hsk => cases hsk
      | tryFail hl hf =>
        cases hf with
        | fail _ =>
          cases hl with
          | ruleFail hnoL =>
            have hlvNe : lv ≠ .nil := fun h ↦ hnoL (hLeaf.1.mpr ⟨h, rfl⟩)
            cases h2 with
            | tryBrk hm => cases hm
            | tryFail hm hf' =>
              cases hm with
              | ruleFail hnoM => exact absurd (hMidl.1.mpr (Or.inl ⟨hlvNe, rfl⟩)) hnoM
            | tryOk hm hsk =>
              cases hsk with
              | skip _ =>
                cases hm with
                | ruleOk hstep =>
                  obtain ⟨_, hs', hsd'⟩ := hMidl.2 _ hstep
                  refine ⟨_, rfl, hs', by omega, ?_, hsd'⟩
                  nlinarith

/-- Helper evaluating `repairedCase3Prog` on a two-child cursor node `v`. -/
private theorem eval_repairedCase3 {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g v : ℕ} {kv : ℤ} {pl pr : ℕ × ℤ} {ll lr rl rr nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt (.cursor v))
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hsub : NodeTree.subtreeAt v nt = some (.node (v, kv) (.node pl ll lr) (.node pr rl rr))) :
    (∃ H steps work, Eval rootedMatchWork repairedCase3Prog G (.ok H) steps work) ∧
    (∀ res steps work, Eval rootedMatchWork repairedCase3Prog G res steps work →
      let m := NodeTree.rightmost pl lr
      ∃ H, res = .ok H ∧
        GraphState H instIds ops idx g
          (NodeTree.removeNode v (NodeTree.swapNodes v kv m.1 m.2 nt)) .quiescent ∧
        steps ≤ NodeTree.subHeight v nt + 5 ∧
        work ≤ steps * (4 * ruleWorkConst) ∧
        (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
          SearchDashedSpec H instIds ops processed hLen)) := by
  have hndS := NodeTree.idsDistinct_of_subtreeAt hs.nt_distinct hsub
  have hv_ne_pl : v ≠ pl.1 := fun h ↦ hndS.2.2.1 (h ▸ by simp)
  have hsubPl : NodeTree.subtreeAt pl.1 nt = some (.node pl ll lr) :=
    NodeTree.subtreeAt_trans hs.nt_distinct hsub (by simp [NodeTree.subtreeAt_node, hv_ne_pl])
  have hltPl : NodeTree.subHeight pl.1 nt + 1 ≤ NodeTree.subHeight v nt :=
    subHeight_lt_of_child hs.nt_distinct hsub ⟨Or.inl rfl, rfl⟩
  have hSave := ruleSaveNode_spec hs
  have hCostSave : rootedMatchWork G ruleSaveNode ≤ ruleWorkConst :=
    hs.rootedMatchWork_le_const (by simp)
  have hMspec := NodeTree.rightmost_spec pl ll lr hndS.1
  have hv_ne_m : v ≠ (NodeTree.rightmost pl lr).1 := fun h ↦ hndS.2.2.1 (h ▸ hMspec.1)
  constructor
  · obtain ⟨G₁, hstepS⟩ := hSave.1
    obtain ⟨r, hs₁, _⟩ := hSave.2 G₁ hstepS
    have hGL2 := ruleGoLeft2_spec hs₁ ho hsub
    obtain ⟨G₂, hstepL2⟩ := hGL2.1.mpr (by simp)
    obtain ⟨vl, htopL, hs₂, _⟩ := hGL2.2 G₂ hstepL2
    simp only [NodeTree.topId_node, Option.some.injEq] at htopL; subst htopL
    have hGR2 := ruleGoRight2_spec hs₂ ho hsubPl
    cases hlr : lr with
    | nil =>
      have hnoR2 : ¬ RuleApplicable ruleGoRight2 G₂ := by rw [hGR2.1, hlr]; simp
      have hsub' : NodeTree.subtreeAt v nt =
          some (.node (v, kv) (.node pl ll .nil) (.node pr rl rr)) := hlr ▸ hsub
      obtain ⟨rule, hrmem, G₃, hstepSw⟩ := ruleSwap56_applicable hs₂ hsub'
      have hsubPl' : NodeTree.subtreeAt pl.1 nt = some (.node (pl.1, pl.2) ll .nil) := by
        simpa [hlr] using hsubPl
      obtain ⟨hs₃, _⟩ := ruleSwap56_step hs₂ hv_ne_pl hsub' hsubPl' hrmem hstepSw
      have hsubSw : NodeTree.subtreeAt v (NodeTree.swapNodes v kv pl.1 pl.2 nt) =
          some (.node (v, kv) (NodeTree.swapNodes v kv pl.1 pl.2 ll) .nil) :=
        NodeTree.subtreeAt_swapNodes_of_nil_right hs.nt_distinct hv_ne_pl hsubPl'
      obtain ⟨H, _, _, hev12⟩ := (eval_case12_of_nil_right hs₃ hsubSw).1
      exact ⟨H, _, _, .seqOk (.ruleOk hstepS) (.seqOk (.ruleOk hstepL2)
        (.seqOk (.ifFail (.ruleFail hnoR2) (.ruleSetOk hrmem hstepSw)) hev12))⟩
    | node qr lrl lrr =>
      have hlrNe : lr ≠ .nil := by rw [hlr]; simp
      obtain ⟨G₂', hstepR2⟩ := hGR2.1.mpr hlrNe
      have hLoop := eval_goRight2Loop hs₂ ho hsub (Or.inl rfl)
      obtain ⟨G₃, sR, wR, hevR⟩ := hLoop.1
      obtain ⟨_, lm, hok, hs₃, hsubM, _, _, _⟩ := hLoop.2 _ _ _ hevR
      cases hok
      have hmInLr : (NodeTree.rightmost pl lr).1 ∈ NodeTree.ids lr := by
        rw [hlr, NodeTree.rightmost_node]
        exact (NodeTree.rightmost_spec qr lrl lrr (hlr ▸ hndS.1).2.1).1
      obtain ⟨rule, hrmem, G₄, hstepSw⟩ := ruleSwap1234_applicable hs₃ hsub hmInLr hsubM
      obtain ⟨hs₄, _⟩ := ruleSwap1234_step hs₃ hv_ne_m hsub hsubM hrmem hstepSw
      have hsubSw : NodeTree.subtreeAt v
            (NodeTree.swapNodes v kv (NodeTree.rightmost pl lr).1 (NodeTree.rightmost pl lr).2 nt) =
          some (.node (v, kv)
            (NodeTree.swapNodes v kv (NodeTree.rightmost pl lr).1 (NodeTree.rightmost pl lr).2 lm)
            .nil) :=
        NodeTree.subtreeAt_swapNodes_of_nil_right hs.nt_distinct hv_ne_m hsubM
      obtain ⟨H, _, _, hev12⟩ := (eval_case12_of_nil_right hs₄ hsubSw).1
      exact ⟨H, _, _, .seqOk (.ruleOk hstepS) (.seqOk (.ruleOk hstepL2)
        (.seqOk (.ifOk (.ruleOk hstepR2) (.seqOk hevR (.ruleSetOk hrmem hstepSw))) hev12))⟩
  · intro res steps work hev
    cases hev with
    | seqFail h1 =>
      cases h1 with
      | ruleFail hnf => exact absurd hSave.1 hnf
    | seqBrk h1 => cases h1
    | seqOk h1 hrest1 =>
      cases h1 with
      | ruleOk hstepS =>
        obtain ⟨r, hs₁, hsd₁⟩ := hSave.2 _ hstepS
        have hGL2 := ruleGoLeft2_spec hs₁ ho hsub
        have hCostL2 : rootedMatchWork _ ruleGoLeft2 ≤ ruleWorkConst :=
          hs₁.rootedMatchWork_le_const (by simp)
        cases hrest1 with
        | seqFail h2 =>
          cases h2 with
          | ruleFail hnf => exact absurd (hGL2.1.mpr (by simp)) hnf
        | seqBrk h2 => cases h2
        | seqOk h2 hrest2 =>
          cases h2 with
          | ruleOk hstepL2 =>
            obtain ⟨vl, htopL, hs₂, hsd₂⟩ := hGL2.2 _ hstepL2
            simp only [NodeTree.topId_node, Option.some.injEq] at htopL; subst htopL
            have hGR2 := ruleGoRight2_spec hs₂ ho hsubPl
            have hCostR2 : rootedMatchWork _ ruleGoRight2 ≤ ruleWorkConst :=
              hs₂.rootedMatchWork_le_const (by simp)
            cases hrest2 with
            | seqBrk h3 =>
              cases h3 with
              | ifBrk hc => cases hc
              | ifOk _ hth =>
                cases hth with
                | seqBrk hlp =>
                  obtain ⟨_, _, hc, _, _, _, _, _⟩ :=
                    (eval_goRight2Loop hs₂ ho hsub (Or.inl rfl)).2 _ _ _ hlp
                  cases hc
                | seqOk _ hsw => cases hsw
              | ifFail _ hel => cases hel
            | seqFail h3 =>
              cases h3 with
              | ifOk hc hth =>
                cases hc with
                | ruleOk hstepR2 =>
                  have hlrNe : lr ≠ .nil := hGR2.1.mp ⟨_, hstepR2⟩
                  have hLoop := eval_goRight2Loop hs₂ ho hsub (Or.inl rfl)
                  cases hth with
                  | seqFail hlp =>
                    obtain ⟨_, _, hc', _, _, _, _, _⟩ := hLoop.2 _ _ _ hlp
                    cases hc'
                  | seqOk hlp hsw =>
                    obtain ⟨G₃, lm, hok, hs₃, hsubM, _, _, _⟩ := hLoop.2 _ _ _ hlp
                    cases hok
                    cases hsw with
                    | ruleSetFail hfail =>
                      have hmInLr : (NodeTree.rightmost pl lr).1 ∈ NodeTree.ids lr := by
                        cases lr with
                        | nil => exact absurd rfl hlrNe
                        | node qr lrl lrr =>
                          exact (NodeTree.rightmost_spec qr lrl lrr hndS.1.2.1).1
                      obtain ⟨rule, hrm, happ⟩ := ruleSwap1234_applicable hs₃ hsub hmInLr hsubM
                      exact absurd happ (hfail rule hrm)
              | ifFail hc hel =>
                cases hc with
                | ruleFail hnoR2 =>
                  have hlrNil : lr = .nil := by by_contra hne; exact hnoR2 (hGR2.1.mpr hne)
                  subst hlrNil
                  cases hel with
                  | ruleSetFail hfail =>
                    obtain ⟨rule, hrm, happ⟩ := ruleSwap56_applicable hs₂ hsub
                    exact absurd happ (hfail rule hrm)
            | seqOk h3 h12 =>
              cases h3 with
              | ifOk hc hth =>
                cases hc with
                | ruleOk hstepR2 =>
                  have hLoop := eval_goRight2Loop hs₂ ho hsub (Or.inl rfl)
                  cases hth with
                  | seqOk hlp hsw =>
                    obtain ⟨G₃, lm, hok, hs₃, hsubM, hstepsR, hworkR, hsd₃⟩ := hLoop.2 _ _ _ hlp
                    cases hok
                    have hCostSw := ruleSetCost_swap1234_le hs₃
                    cases hsw with
                    | ruleSetOk hrm hstepSw =>
                      obtain ⟨hs₄, hsd₄⟩ := ruleSwap1234_step hs₃ hv_ne_m hsub hsubM hrm hstepSw
                      have hsubSw : NodeTree.subtreeAt v
                            (NodeTree.swapNodes v kv (NodeTree.rightmost pl lr).1
                              (NodeTree.rightmost pl lr).2 nt) =
                          some (.node (v, kv)
                            (NodeTree.swapNodes v kv (NodeTree.rightmost pl lr).1
                              (NodeTree.rightmost pl lr).2 lm) .nil) :=
                        NodeTree.subtreeAt_swapNodes_of_nil_right hs.nt_distinct hv_ne_m hsubM
                      obtain ⟨H, rfl, hs₅, hsteps12, hwork12, hsd₅⟩ :=
                        (eval_case12_of_nil_right hs₄ hsubSw).2 _ _ _ h12
                      have hposM := NodeTree.subHeight_pos_of_mem hs₃.phase_spec.2.1
                      refine ⟨H, rfl, hs₅, by omega, ?_,
                        fun q hl' hsd ↦
                          hsd₅ q hl' (hsd₄ q hl' (hsd₃ q hl' (hsd₂ q hl' (hsd₁ q hl' hsd))))⟩
                      nlinarith
              | ifFail hc hel =>
                cases hc with
                | ruleFail hnoR2 =>
                  have hlrNil : lr = .nil := by by_contra hne; exact hnoR2 (hGR2.1.mpr hne)
                  subst hlrNil
                  have hCostSw := ruleSetCost_swap56_le hs₂
                  cases hel with
                  | ruleSetOk hrm hstepSw =>
                    have hsubPl' : NodeTree.subtreeAt pl.1 nt = some (.node (pl.1, pl.2) ll .nil) :=
                      hsubPl
                    obtain ⟨hs₃, hsd₃⟩ := ruleSwap56_step hs₂ hv_ne_pl hsub hsubPl' hrm hstepSw
                    have hsubSw : NodeTree.subtreeAt v (NodeTree.swapNodes v kv pl.1 pl.2 nt) =
                        some (.node (v, kv) (NodeTree.swapNodes v kv pl.1 pl.2 ll) .nil) :=
                      NodeTree.subtreeAt_swapNodes_of_nil_right hs.nt_distinct hv_ne_pl hsubPl'
                    obtain ⟨H, rfl, hs₄, hsteps12, hwork12, hsd₄⟩ :=
                      (eval_case12_of_nil_right hs₃ hsubSw).2 _ _ _ h12
                    have hposPl := NodeTree.subHeight_pos_of_mem hs₂.phase_spec.2.1
                    refine ⟨H, rfl, hs₄, by omega, ?_,
                      fun q hl' hsd ↦ hsd₄ q hl' (hsd₃ q hl' (hsd₂ q hl' (hsd₁ q hl' hsd)))⟩
                    nlinarith

/-- Full correctness, termination, and height-linear step/work bound of `repairedDeleteProg`. -/
public theorem repairedDelete_correct {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {k : ℤ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt .quiescent)
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hop : ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt) = .delete k) :
    (∃ H steps work, Eval rootedMatchWork repairedDeleteProg G (.ok H) steps work) ∧
    (∀ res steps work, Eval rootedMatchWork repairedDeleteProg G res steps work →
      ∃ H nt', res = .ok H ∧
        GraphState H instIds ops idx g nt' .quiescent ∧
        NodeTree.keys nt' = eraseLeftMax k (NodeTree.keys nt) ∧
        steps ≤ nt.height + 10 ∧
        work ≤ steps * (4 * ruleWorkConst) ∧
        (∀ processed hLen, SearchDashedSpec G instIds ops processed hLen →
          SearchDashedSpec H instIds ops processed hLen)) := by
  have hRoot := ruleRoot_spec hs
  have hCostRoot : rootedMatchWork G ruleRoot ≤ ruleWorkConst :=
    hs.rootedMatchWork_le_const (by simp)
  have hKeyEq : (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key = k := by rw [hop]; rfl
  cases nt with
  | nil =>
    have hNoRoot : ¬ RuleApplicable ruleRoot G := by rw [hRoot.1]; simp
    constructor
    · exact ⟨G, 1 + 0, _, .tryFail (.ruleFail hNoRoot) (.skip G)⟩
    · intro res steps work hev
      cases hev with
      | tryOk hc _ =>
        cases hc with
        | ruleOk hstep => exact absurd ⟨_, hstep⟩ hNoRoot
      | tryFail hc hq =>
        cases hc with
        | ruleFail _ =>
          cases hq with
          | skip _ =>
            refine ⟨G, .nil, rfl, hs, rfl, by simp [BinaryTree.height], ?_, fun _ _ hsd ↦ hsd⟩
            nlinarith
      | tryBrk hc => cases hc
  | node p l r =>
    have hne : BinaryTree.node p l r ≠ .nil := by simp
    have hpathTop : NodeTree.OnSearchPath
        (ops[idx]'(hs.inst.len_eq ▸ hs.idx_lt)).key p.1 (.node p l r) := Or.inl rfl
    have hsubTop : NodeTree.subHeight p.1 (.node p l r) = (BinaryTree.node p l r).height :=
      NodeTree.subHeight_top p.1 p.2 l r
    constructor
    · obtain ⟨G₁, hstepR⟩ := hRoot.1.mpr hne
      obtain ⟨top, htop, hs₁, _⟩ := hRoot.2 G₁ hstepR
      simp only [NodeTree.topId_node, Option.some.injEq] at htop; subst htop
      have hLoop := eval_searchLoop hs₁ ho hpathTop
      obtain ⟨G₂, sL, wL, hevL⟩ := hLoop.1
      obtain ⟨_, v, hok, hs₂, hstop, _, _, _⟩ := hLoop.2 _ _ _ hevL
      cases hok
      obtain ⟨_, b, lb, rb, hsubV, _⟩ := hstop
      have hkeyV : NodeTree.keyAt v (.node p l r) = some b := NodeTree.keyAt_of_subtreeAt_node hsubV
      have hM := ruleMatch_spec hs₂ hkeyV
      by_cases hkb : b = k
      · obtain ⟨G₃, hstepM⟩ := hM.1.mpr (hkb.trans hKeyEq.symm)
        have hLeaf := ruleDeleteLeaf_spec hs₂ hsubV
        have hMidl := ruleDeleteMidl_spec hs₂ hsubV
        cases lb with
        | nil =>
          cases rb with
          | nil =>
            obtain ⟨H, hstepL⟩ := hLeaf.1.mpr ⟨rfl, rfl⟩
            exact ⟨H, _, _, .tryOk (.ruleOk hstepR) (.seqOk hevL
              (.ifOk (.ruleOk hstepM) (.tryOk (.tryOk (.ruleOk hstepL) (.skip H)) (.skip H))))⟩
          | node pr rl rr =>
            have hnoL : ¬ RuleApplicable ruleDeleteLeaf G₂ := by rw [hLeaf.1]; simp
            obtain ⟨H, hstepMd⟩ := hMidl.1.mpr (Or.inr ⟨rfl, by simp⟩)
            exact ⟨H, _, _, .tryOk (.ruleOk hstepR) (.seqOk hevL
              (.ifOk (.ruleOk hstepM) (.tryFail (.tryFail (.ruleFail hnoL) (.fail G₂))
                (.tryOk (.tryOk (.ruleOk hstepMd) (.skip H)) (.skip H)))))⟩
        | node pl ll lr =>
          cases rb with
          | nil =>
            have hnoL : ¬ RuleApplicable ruleDeleteLeaf G₂ := by rw [hLeaf.1]; simp
            obtain ⟨H, hstepMd⟩ := hMidl.1.mpr (Or.inl ⟨by simp, rfl⟩)
            exact ⟨H, _, _, .tryOk (.ruleOk hstepR) (.seqOk hevL
              (.ifOk (.ruleOk hstepM) (.tryFail (.tryFail (.ruleFail hnoL) (.fail G₂))
                (.tryOk (.tryOk (.ruleOk hstepMd) (.skip H)) (.skip H)))))⟩
          | node pr rl rr =>
            have hnoL : ¬ RuleApplicable ruleDeleteLeaf G₂ := by rw [hLeaf.1]; simp
            have hnoM' : ¬ RuleApplicable ruleDeleteMidl G₂ := by rw [hMidl.1]; simp
            obtain ⟨H, _, _, hev3⟩ := (eval_repairedCase3 hs₂ ho hsubV).1
            exact ⟨H, _, _, .tryOk (.ruleOk hstepR) (.seqOk hevL
              (.ifOk (.ruleOk hstepM) (.tryFail (.tryFail (.ruleFail hnoL) (.fail G₂))
                (.tryFail (.tryFail (.ruleFail hnoM') (.fail G₂)) hev3))))⟩
      · have hnoM : ¬ RuleApplicable ruleMatch G₂ := fun h' ↦ hkb ((hM.1.mp h').trans hKeyEq)
        obtain ⟨H, hstepU⟩ := (ruleUnrootGrey_spec hs₂).1
        exact ⟨H, _, _, .tryOk (.ruleOk hstepR)
          (.seqOk hevL (.ifFail (.ruleFail hnoM) (.ruleOk hstepU)))⟩
    · intro res steps work hev
      cases hev with
      | tryFail hc _ =>
        cases hc with
        | ruleFail hnf => exact absurd (hRoot.1.mpr hne) hnf
      | tryBrk hc => cases hc
      | tryOk hc hp =>
        cases hc with
        | ruleOk hstepR =>
          obtain ⟨top, htop, hs₁, hsd₁⟩ := hRoot.2 _ hstepR
          simp only [NodeTree.topId_node, Option.some.injEq] at htop; subst htop
          have hLoop := eval_searchLoop hs₁ ho hpathTop
          cases hp with
          | seqFail hl =>
            obtain ⟨_, _, hc', _, _, _, _, _⟩ := hLoop.2 _ _ _ hl
            cases hc'
          | seqBrk hl =>
            obtain ⟨_, _, hc', _, _, _, _, _⟩ := hLoop.2 _ _ _ hl
            cases hc'
          | seqOk hl htail =>
            rename_i G₂ _ _ _ _
            obtain ⟨_, v, hok, hs₂, hstop, hstepsL, hworkL, hsd₂⟩ := hLoop.2 _ _ _ hl
            cases hok
            obtain ⟨hpathV, b, lb, rb, hsubV, hcases⟩ := hstop
            have hkeyV : NodeTree.keyAt v (.node p l r) = some b :=
              NodeTree.keyAt_of_subtreeAt_node hsubV
            have hM := ruleMatch_spec hs₂ hkeyV
            have hCostM : rootedMatchWork G₂ ruleMatch ≤ ruleWorkConst :=
              hs₂.rootedMatchWork_le_const (by simp)
            have hposV := NodeTree.subHeight_pos_of_mem (NodeTree.mem_ids_of_onSearchPath hpathV)
            cases htail with
            | ifBrk hm => cases hm
            | ifFail hm helse =>
              cases hm with
              | ruleFail hnoM =>
                have hbk : b ≠ k := fun h ↦ hnoM (hM.1.mpr (h.trans hKeyEq.symm))
                have hstop' : (k < b ∧ lb = .nil) ∨ (b < k ∧ rb = .nil) := by
                  rw [hKeyEq] at hcases
                  exact hcases.resolve_left (Ne.symm hbk)
                have hkNotMem : k ∉ SearchTree.elements (NodeTree.keys (.node p l r)) :=
                  NodeTree.notMem_elements_of_searchStop hs.nt_distinct ho
                    (hKeyEq ▸ hpathV) hsubV hstop'
                have hU := ruleUnrootGrey_spec hs₂
                have hCostU : rootedMatchWork G₂ ruleUnrootGrey ≤ ruleWorkConst :=
                  hs₂.rootedMatchWork_le_const (by simp)
                cases helse with
                | ruleFail hnf => exact absurd hU.1 hnf
                | ruleOk hstepU =>
                  obtain ⟨hs₃, hsd₃⟩ := hU.2 _ hstepU
                  refine ⟨_, .node p l r, rfl, hs₃,
                    (eraseLeftMax_eq_self_of_notMem ho hkNotMem).symm,
                    by omega, ?_, fun q hl' hsd ↦ hsd₃ q hl' (hsd₂ q hl' (hsd₁ q hl' hsd))⟩
                  nlinarith
            | ifOk hm hcases123 =>
              cases hm with
              | ruleOk hstepM =>
                have hbk : b = k := (hM.2 _ hstepM).1.trans hKeyEq
                subst hbk
                have hLeaf := ruleDeleteLeaf_spec hs₂ hsubV
                have hMidl := ruleDeleteMidl_spec hs₂ hsubV
                have hCostL : rootedMatchWork G₂ ruleDeleteLeaf ≤ ruleWorkConst :=
                  hs₂.rootedMatchWork_le_const (by simp)
                have hCostMd : rootedMatchWork G₂ ruleDeleteMidl ≤ ruleWorkConst :=
                  hs₂.rootedMatchWork_le_const (by simp)
                cases hcases123 with
                | tryBrk h1 =>
                  cases h1 with
                  | tryOk h' hsk => cases h'; cases hsk
                  | tryFail _ hf => cases hf
                  | tryBrk h' => cases h'
                | tryOk h1 hsk =>
                  cases hsk with
                  | skip _ =>
                    cases h1 with
                    | tryOk hdl hsk' =>
                      cases hsk' with
                      | skip _ =>
                        cases hdl with
                        | ruleOk hstepL =>
                          obtain ⟨hlNil, hrNil, hs₃, hsd₃⟩ := hLeaf.2 _ hstepL
                          refine ⟨_, NodeTree.removeNode v (.node p l r), rfl, hs₃,
                            NodeTree.keys_removeNode_eq_eraseLeftMax hs.nt_distinct ho hsubV
                              (Or.inl hlNil),
                            by omega, ?_,
                            fun q hl' hsd ↦ hsd₃ q hl' (hsd₂ q hl' (hsd₁ q hl' hsd))⟩
                          nlinarith
                    | tryFail _ hf => cases hf
                | tryFail h1 h23 =>
                  cases h1 with
                  | tryOk _ hsk => cases hsk
                  | tryFail hdl hf1 =>
                    cases hf1 with
                    | fail _ =>
                      cases hdl with
                      | ruleFail hnoL =>
                        cases h23 with
                        | tryBrk h2 =>
                          cases h2 with
                          | tryOk h' hsk => cases h'; cases hsk
                          | tryFail _ hf => cases hf
                          | tryBrk h' => cases h'
                        | tryOk h2 hsk =>
                          cases hsk with
                          | skip _ =>
                            cases h2 with
                            | tryOk hdm hsk' =>
                              cases hsk' with
                              | skip _ =>
                                cases hdm with
                                | ruleOk hstepMd =>
                                  obtain ⟨h1ch, hs₃, hsd₃⟩ := hMidl.2 _ hstepMd
                                  have hdeg : lb = .nil ∨ rb = .nil := by
                                    rcases h1ch with ⟨_, hr'⟩ | ⟨hl', _⟩
                                    · exact Or.inr hr'
                                    · exact Or.inl hl'
                                  refine ⟨_, NodeTree.removeNode v (.node p l r), rfl, hs₃,
                                    NodeTree.keys_removeNode_eq_eraseLeftMax hs.nt_distinct ho
                                      hsubV hdeg,
                                    by omega, ?_,
                                    fun q hl' hsd ↦ hsd₃ q hl' (hsd₂ q hl' (hsd₁ q hl' hsd))⟩
                                  nlinarith
                            | tryFail _ hf => cases hf
                        | tryFail h2 h3 =>
                          cases h2 with
                          | tryOk _ hsk => cases hsk
                          | tryFail hdm hf2 =>
                            cases hf2 with
                            | fail _ =>
                              cases hdm with
                              | ruleFail hnoM' =>
                                cases lb with
                                | nil =>
                                  cases rb with
                                  | nil => exact absurd (hLeaf.1.mpr ⟨rfl, rfl⟩) hnoL
                                  | node _ _ _ =>
                                    exact absurd (hMidl.1.mpr (Or.inr ⟨rfl, by simp⟩)) hnoM'
                                | node pl ll lr =>
                                  cases rb with
                                  | nil =>
                                    exact absurd (hMidl.1.mpr (Or.inl ⟨by simp, rfl⟩)) hnoM'
                                  | node pr rl rr =>
                                    obtain ⟨H, rfl, hs₃, hsteps3, hwork3, hsd₃⟩ :=
                                      (eval_repairedCase3 hs₂ ho hsubV).2 _ _ _ h3
                                    refine ⟨H, _, rfl, hs₃,
                                      NodeTree.keys_removeNode_swapNodes_eq_eraseLeftMax
                                        hs.nt_distinct ho hsubV,
                                      by omega, ?_,
                                      fun q hl' hsd ↦ hsd₃ q hl' (hsd₂ q hl' (hsd₁ q hl' hsd))⟩
                                    nlinarith

/-! ### Main Program Dispatch and End-to-End Correctness -/

/-- One iteration of the outer `Main` loop body (dispatching on `insert`/`search`/`delete`, then
advancing via `try next_op else break`). -/
private def mainBodyProg : Prog :=
  .seq
    (.tryThenElse (.rule ruleInsert) repairedInsertProg
      (.tryThenElse (.rule ruleSearch) repairedSearchProg
        (.tryThenElse (.rule ruleDelete) repairedDeleteProg .fail)))
    (.tryElse (.rule ruleNextOp) .brk)

private theorem eval_mainBody {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    {idx g : ℕ} {nt : NodeTree}
    (hs : GraphState G instIds ops idx g nt .quiescent)
    (ho : SearchTree.Ordered (NodeTree.keys nt))
    (hkeys : NodeTree.keys nt = (execOps .nil (ops.take idx)).1)
    (hsd : SearchDashedSpec G instIds ops idx hs.inst.len_eq) :
    (∃ H res steps work,
      (res = .ok H ∧ idx + 1 < instIds.length ∨ res = .broken H ∧ idx + 1 = instIds.length) ∧
      Eval rootedMatchWork mainBodyProg G res steps work) ∧
    (∀ res steps work, Eval rootedMatchWork mainBodyProg G res steps work →
      ∃ H nt',
        (if idx + 1 < instIds.length
          then res = .ok H ∧ GraphState H instIds ops (idx + 1) g nt' .quiescent
          else res = .broken H ∧ GraphState H instIds ops idx g nt' .quiescent) ∧
        NodeTree.keys nt' = (execOps .nil (ops.take (idx + 1))).1 ∧
        SearchDashedSpec H instIds ops (idx + 1) hs.inst.len_eq ∧
        steps ≤ nt.height + 14 ∧
        work ≤ steps * (4 * ruleWorkConst)) := by
  have hIns := ruleInsert_spec hs
  have hSea := ruleSearch_spec hs
  have hDel := ruleDelete_spec hs
  have hCostI : rootedMatchWork G ruleInsert ≤ ruleWorkConst :=
    hs.rootedMatchWork_le_const (by simp)
  have hCostS : rootedMatchWork G ruleSearch ≤ ruleWorkConst :=
    hs.rootedMatchWork_le_const (by simp)
  have hCostD : rootedMatchWork G ruleDelete ≤ ruleWorkConst :=
    hs.rootedMatchWork_le_const (by simp)
  have hIdxOps : idx < ops.length := hs.inst.len_eq ▸ hs.idx_lt
  have hTakeSucc := execOps_take_succ hIdxOps
  let Pdisp : Prog :=
    .tryThenElse (.rule ruleInsert) repairedInsertProg
      (.tryThenElse (.rule ruleSearch) repairedSearchProg
        (.tryThenElse (.rule ruleDelete) repairedDeleteProg .fail))
  have hDisp :
      (∃ H steps work, Eval rootedMatchWork Pdisp G (.ok H) steps work) ∧
      (∀ res steps work, Eval rootedMatchWork Pdisp G res steps work →
        ∃ H nt', res = .ok H ∧
          GraphState H instIds ops idx g nt' .quiescent ∧
          NodeTree.keys nt' = (execOps .nil (ops.take (idx + 1))).1 ∧
          SearchDashedSpec H instIds ops (idx + 1) hs.inst.len_eq ∧
          steps ≤ nt.height + 13 ∧
          work ≤ steps * (4 * ruleWorkConst)) := by
    cases hop : ops[idx]'hIdxOps with
    | insert k =>
      have htag : (ops[idx]'hIdxOps).tag = 'i' := by rw [hop]; rfl
      have hResNone : (execOps .nil ops).2[idx]? = some none := by
        simpa [hop] using hTakeSucc.2
      constructor
      · obtain ⟨G₁, hstepI⟩ := hIns.1.mpr htag
        obtain ⟨hs₁, _⟩ := hIns.2 G₁ hstepI
        obtain ⟨H, s₁, w₁, hev₁⟩ := (repairedInsert_correct hs₁ ho hop).1
        exact ⟨H, _, _, .tryOk (.ruleOk hstepI) hev₁⟩
      · intro res steps work hev
        dsimp only [Pdisp] at hev
        cases hev with
        | tryBrk hc => cases hc
        | tryFail hc _ =>
          cases hc with
          | ruleFail hnf => exact absurd (hIns.1.mpr htag) hnf
        | tryOk hc hp =>
          cases hc with
          | ruleOk hstepI =>
            obtain ⟨hs₁, hsd₁⟩ := hIns.2 _ hstepI
            obtain ⟨H, nt', rfl, hs', hkeys', hsB, hwB, hsd'⟩ :=
              (repairedInsert_correct hs₁ ho hop).2 _ _ _ hp
            have hkeysNext : NodeTree.keys nt' = (execOps .nil (ops.take (idx + 1))).1 := by
              rw [hTakeSucc.1, ← hkeys, hop]; exact hkeys'
            refine ⟨H, nt', rfl, hs', hkeysNext,
              (hsd' idx hs.inst.len_eq (hsd₁ idx hs.inst.len_eq hsd)).advance_none hResNone,
              by omega, ?_⟩
            nlinarith
    | search k =>
      have htag : (ops[idx]'hIdxOps).tag = 's' := by rw [hop]; rfl
      have hnoI : ¬ RuleApplicable ruleInsert G := by rw [hIns.1, hop]; simp
      constructor
      · obtain ⟨G₁, hstepS⟩ := hSea.1.mpr htag
        obtain ⟨hs₁, hsd₁⟩ := hSea.2 G₁ hstepS
        obtain ⟨H, s₁, w₁, hev₁⟩ :=
          (repairedSearch_correct hs₁ ho hop hkeys (hsd₁ idx hs.inst.len_eq hsd)).1
        exact ⟨H, _, _, .tryFail (.ruleFail hnoI) (.tryOk (.ruleOk hstepS) hev₁)⟩
      · intro res steps work hev
        dsimp only [Pdisp] at hev
        cases hev with
        | tryBrk hc => cases hc
        | tryOk hc _ =>
          cases hc with
          | ruleOk hstep => exact absurd ⟨_, hstep⟩ hnoI
        | tryFail hc hrest =>
          cases hc with
          | ruleFail _ =>
            cases hrest with
            | tryBrk hc2 => cases hc2
            | tryFail hc2 _ =>
              cases hc2 with
              | ruleFail hnf => exact absurd (hSea.1.mpr htag) hnf
            | tryOk hc2 hp =>
              cases hc2 with
              | ruleOk hstepS =>
                obtain ⟨hs₁, hsd₁⟩ := hSea.2 _ hstepS
                obtain ⟨H, rfl, hs', hsd', hsB, hwB⟩ :=
                  (repairedSearch_correct hs₁ ho hop hkeys
                    (hsd₁ idx hs.inst.len_eq hsd)).2 _ _ _ hp
                have hkeysNext : NodeTree.keys nt = (execOps .nil (ops.take (idx + 1))).1 := by
                  rw [hTakeSucc.1, ← hkeys, hop]; rfl
                refine ⟨H, nt, rfl, hs', hkeysNext, hsd', by omega, ?_⟩
                nlinarith
    | delete k =>
      have htag : (ops[idx]'hIdxOps).tag = 'd' := by rw [hop]; rfl
      have hnoI : ¬ RuleApplicable ruleInsert G := by rw [hIns.1, hop]; simp
      have hnoS : ¬ RuleApplicable ruleSearch G := by rw [hSea.1, hop]; simp
      have hResNone : (execOps .nil ops).2[idx]? = some none := by
        simpa [hop] using hTakeSucc.2
      constructor
      · obtain ⟨G₁, hstepD⟩ := hDel.1.mpr htag
        obtain ⟨hs₁, _⟩ := hDel.2 G₁ hstepD
        obtain ⟨H, s₁, w₁, hev₁⟩ := (repairedDelete_correct hs₁ ho hop).1
        exact ⟨H, _, _, .tryFail (.ruleFail hnoI)
          (.tryFail (.ruleFail hnoS) (.tryOk (.ruleOk hstepD) hev₁))⟩
      · intro res steps work hev
        dsimp only [Pdisp] at hev
        cases hev with
        | tryBrk hc => cases hc
        | tryOk hc _ =>
          cases hc with
          | ruleOk hstep => exact absurd ⟨_, hstep⟩ hnoI
        | tryFail hc hrest1 =>
          cases hc with
          | ruleFail _ =>
            cases hrest1 with
            | tryBrk hc2 => cases hc2
            | tryOk hc2 _ =>
              cases hc2 with
              | ruleOk hstep => exact absurd ⟨_, hstep⟩ hnoS
            | tryFail hc2 hrest2 =>
              cases hc2 with
              | ruleFail _ =>
                cases hrest2 with
                | tryBrk hc3 => cases hc3
                | tryFail hc3 _ =>
                  cases hc3 with
                  | ruleFail hnf => exact absurd (hDel.1.mpr htag) hnf
                | tryOk hc3 hp =>
                  cases hc3 with
                  | ruleOk hstepD =>
                    obtain ⟨hs₁, hsd₁⟩ := hDel.2 _ hstepD
                    obtain ⟨H, nt', rfl, hs', hkeys', hsB, hwB, hsd'⟩ :=
                      (repairedDelete_correct hs₁ ho hop).2 _ _ _ hp
                    have hkeysNext :
                        NodeTree.keys nt' = (execOps .nil (ops.take (idx + 1))).1 := by
                      rw [hTakeSucc.1, ← hkeys, hop]; exact hkeys'
                    refine ⟨H, nt', rfl, hs', hkeysNext,
                      (hsd' idx hs.inst.len_eq (hsd₁ idx hs.inst.len_eq hsd)).advance_none hResNone,
                      by omega, ?_⟩
                    nlinarith
  constructor
  · obtain ⟨G₁, s₁, w₁, hev₁⟩ := hDisp.1
    obtain ⟨_, nt', hok, hs₁, _, _, _, _⟩ := hDisp.2 _ _ _ hev₁
    cases hok
    have hNext := ruleNextOp_spec hs₁
    by_cases hlt : idx + 1 < instIds.length
    · obtain ⟨H, hstepN⟩ := hNext.1.mpr hlt
      exact ⟨H, .ok H, _, _, Or.inl ⟨rfl, hlt⟩,
        .seqOk hev₁ (.tryOk (.ruleOk hstepN) (.skip H))⟩
    · have heq : idx + 1 = instIds.length := by have := hs.idx_lt; omega
      have hnoN : ¬ RuleApplicable ruleNextOp G₁ := mt hNext.1.mp hlt
      exact ⟨G₁, .broken G₁, _, _, Or.inr ⟨rfl, heq⟩,
        .seqOk hev₁ (.tryFail (.ruleFail hnoN) (.brk G₁))⟩
  · intro res steps work hev
    cases hev with
    | seqFail h1 =>
      obtain ⟨_, _, hc, _, _, _, _, _⟩ := hDisp.2 _ _ _ h1
      cases hc
    | seqBrk h1 =>
      obtain ⟨_, _, hc, _, _, _, _, _⟩ := hDisp.2 _ _ _ h1
      cases hc
    | seqOk h1 h2 =>
      rename_i G₁ _ _ _ _
      obtain ⟨_, nt', hok, hs₁, hkeys', hsd', hsB, hwB⟩ := hDisp.2 _ _ _ h1
      cases hok
      have hNext := ruleNextOp_spec hs₁
      have hCostN : rootedMatchWork G₁ ruleNextOp ≤ ruleWorkConst :=
        hs₁.rootedMatchWork_le_const (by simp)
      cases h2 with
      | tryBrk hn => cases hn
      | tryOk hn hsk =>
        cases hn with
        | ruleOk hstepN =>
          cases hsk with
          | skip _ =>
            obtain ⟨hlt, hs₂, hsd₂⟩ := hNext.2 _ hstepN
            refine ⟨_, nt', ?_, hkeys', hsd₂ (idx + 1) hs.inst.len_eq hsd', by omega, ?_⟩
            · simp [hlt, hs₂]
            · nlinarith
      | tryFail hn hbrk =>
        cases hn with
        | ruleFail hnoN =>
          cases hbrk with
          | brk _ =>
            have hnotLt : ¬ idx + 1 < instIds.length := fun hlt ↦ hnoN (hNext.1.mpr hlt)
            refine ⟨G₁, nt', ?_, hkeys', hsd', by omega, ?_⟩
            · simp [hnotLt, hs₁]
            · nlinarith

private theorem eval_mainLoop {instIds : List ℕ} {ops : List Op} {g : ℕ}
    (hLen : instIds.length = ops.length) :
    ∀ (rem : ℕ) {idx : ℕ} {G : HostGraph} {nt : NodeTree}
      (hs : GraphState G instIds ops idx g nt .quiescent)
      (_hrem : instIds.length - idx = rem + 1)
      (_ho : SearchTree.Ordered (NodeTree.keys nt))
      (_hkeys : NodeTree.keys nt = (execOps .nil (ops.take idx)).1)
      (_hsd : SearchDashedSpec G instIds ops idx hs.inst.len_eq),
      (∃ H steps work, Eval rootedMatchWork (.loop mainBodyProg) G (.ok H) steps work) ∧
      (∀ res steps work, Eval rootedMatchWork (.loop mainBodyProg) G res steps work →
        ∃ H nt', res = .ok H ∧
          GraphState H instIds ops (instIds.length - 1) g nt' .quiescent ∧
          NodeTree.keys nt' = (execOps .nil ops).1 ∧
          SearchDashedSpec H instIds ops ops.length hLen ∧
          work ≤ steps * (4 * ruleWorkConst)) := by
  intro rem
  induction rem with
  | zero =>
    intro idx G nt hs hrem ho hkeys hsd
    have hidxEq : idx = instIds.length - 1 := by have := hs.idx_lt; omega
    have hnotLt : ¬ idx + 1 < instIds.length := by omega
    have htakeAll : ops.take (idx + 1) = ops := List.take_of_length_le (by omega)
    have hidxSucc : idx + 1 = ops.length := by omega
    have hBody := eval_mainBody hs ho hkeys hsd
    constructor
    · obtain ⟨H, res, s, w, hcase, hev⟩ := hBody.1
      rcases hcase with ⟨_, hlt⟩ | ⟨rfl, _⟩
      · exact absurd hlt hnotLt
      · exact ⟨H, s, w, .loopBrk hev⟩
    · intro res steps work hev
      cases hev with
      | loopStep hb _ =>
        obtain ⟨_, _, hcond, _, _, _, _⟩ := hBody.2 _ _ _ hb
        simp only [hnotLt, ↓reduceIte] at hcond
        cases hcond.1
      | loopFail hb =>
        obtain ⟨_, _, hcond, _, _, _, _⟩ := hBody.2 _ _ _ hb
        simp only [hnotLt, ↓reduceIte] at hcond
        cases hcond.1
      | loopBrk hb =>
        rename_i H
        obtain ⟨_, nt', hcond, hkeys', hsd', _, hwork⟩ := hBody.2 _ _ _ hb
        simp only [hnotLt, ↓reduceIte] at hcond
        rcases hcond with ⟨hok, hs'⟩
        cases hok
        rw [htakeAll] at hkeys'
        refine ⟨H, nt', rfl, hidxEq ▸ hs', hkeys', ?_, hwork⟩
        convert hsd' using 1
        exact hidxSucc.symm
  | succ rem ih =>
    intro idx G nt hs hrem ho hkeys hsd
    have hlt : idx + 1 < instIds.length := by omega
    have hBody := eval_mainBody hs ho hkeys hsd
    constructor
    · obtain ⟨G₁, res₁, s₁, w₁, hcase, hev₁⟩ := hBody.1
      rcases hcase with ⟨rfl, _⟩ | ⟨_, heq⟩
      · obtain ⟨_, nt', hcond, hkeys', hsd', _, _⟩ := hBody.2 _ _ _ hev₁
        simp only [hlt, ↓reduceIte] at hcond
        rcases hcond with ⟨hok, hs₁⟩
        cases hok
        have ho' : SearchTree.Ordered (NodeTree.keys nt') := by
          rw [hkeys']; exact ordered_execOps (t := .nil) trivial _
        obtain ⟨H, s₂, w₂, hev₂⟩ := (ih hs₁ (by omega) ho' hkeys' hsd').1
        exact ⟨H, s₁ + s₂, w₁ + w₂, .loopStep hev₁ hev₂⟩
      · omega
    · intro res steps work hev
      cases hev with
      | loopFail hb =>
        obtain ⟨_, _, hcond, _, _, _, _⟩ := hBody.2 _ _ _ hb
        simp only [hlt, ↓reduceIte] at hcond
        cases hcond.1
      | loopBrk hb =>
        obtain ⟨_, _, hcond, _, _, _, _⟩ := hBody.2 _ _ _ hb
        simp only [hlt, ↓reduceIte] at hcond
        cases hcond.1
      | loopStep hb hrec =>
        obtain ⟨_, nt', hcond, hkeys', hsd', _, hw₁⟩ := hBody.2 _ _ _ hb
        simp only [hlt, ↓reduceIte] at hcond
        rcases hcond with ⟨hok, hs₁⟩
        cases hok
        have ho' : SearchTree.Ordered (NodeTree.keys nt') := by
          rw [hkeys']; exact ordered_execOps (t := .nil) trivial _
        obtain ⟨H, ntFinal, rfl, hsF, hkeysF, hsdF, hw₂⟩ :=
          (ih hs₁ (by omega) ho' hkeys' hsd').2 _ _ _ hrec
        refine ⟨H, ntFinal, rfl, hsF, hkeysF, hsdF, ?_⟩
        nlinarith

/-- End-to-end correctness and termination of `repairedMainProg` on every valid input graph:
1. A terminating `.ok H` derivation exists.
2. Every derivation terminates normally with `.ok H` representing `(execOps .nil ops).1` under the
   strict BST invariant, exact dashed-edge search witness specification `SearchDashedSpec`,
   exact garbage-node reachability characterization (`UnmarkedReach H g v ↔ v ∈ NodeTree.ids nt`),
   and bounded per-step rooted-matching work `work ≤ steps * (4 * ruleWorkConst)`. -/
public theorem repairedMain_correct {G : HostGraph} {instIds : List ℕ} {ops : List Op}
    (hin : IsValidInput G instIds ops) :
    (∃ H steps work, Eval rootedMatchWork repairedMainProg G (.ok H) steps work) ∧
    (∀ res steps work, Eval rootedMatchWork repairedMainProg G res steps work →
      ∃ H g nt, res = .ok H ∧
        GraphState H instIds ops (instIds.length - 1) g nt .quiescent ∧
        SearchTree.Ordered (NodeTree.keys nt) ∧
        NodeTree.keys nt = (execOps .nil ops).1 ∧
        SearchDashedSpec H instIds ops ops.length hin.inst.len_eq ∧
        (∀ v, H.nodeMark v = .grey → (UnmarkedReach H g v ↔ v ∈ NodeTree.ids nt)) ∧
        work ≤ steps * (4 * ruleWorkConst)) := by
  have hMkApp := ruleMakeRoot_applicable hin
  have hCostMk : rootedMatchWork G ruleMakeRoot ≤ ruleWorkConst := by
    rw [rootedMatchWork_of_lhsNodes_nil ruleMakeRoot_lhsNodes]
    simp only [ruleMakeRoot_rhsNodes, ruleMakeRoot_rhsEdges, List.length_cons, List.length_nil]
    exact three_le_ruleWorkConst
  have hlenPos : 0 < instIds.length := List.length_pos_of_ne_nil hin.inst.nonempty
  constructor
  · obtain ⟨G₁, hstepMk⟩ := hMkApp
    obtain ⟨g, hs₁, hsd₁⟩ := ruleMakeRoot_step hin hstepMk
    obtain ⟨H, s, w, hev⟩ :=
      (eval_mainLoop hin.inst.len_eq (instIds.length - 1) hs₁ (by omega)
        (by simp [SearchTree.Ordered])
        (by simp) hsd₁).1
    exact ⟨H, 1 + s, _, .seqOk (.ruleOk hstepMk) hev⟩
  · intro res steps work hev
    cases hev with
    | seqFail h1 =>
      cases h1 with
      | ruleFail hnf => exact absurd hMkApp hnf
    | seqBrk h1 => cases h1
    | seqOk h1 h2 =>
      cases h1 with
      | ruleOk hstepMk =>
        obtain ⟨g, hs₁, hsd₁⟩ := ruleMakeRoot_step hin hstepMk
        obtain ⟨H, nt, rfl, hsF, hkeysF, hsdF, hw₂⟩ :=
          (eval_mainLoop hin.inst.len_eq (instIds.length - 1) hs₁ (by omega)
            (by simp [SearchTree.Ordered])
            (by simp) hsd₁).2 _ _ _ h2
        have hoF : SearchTree.Ordered (NodeTree.keys nt) := by
          rw [hkeysF]; exact ordered_execOps (t := .nil) trivial ops
        refine ⟨H, g, nt, rfl, hsF, hoF, hkeysF, hsdF,
          fun v hv ↦ hsF.unmarkedReach_from_green_iff hv, ?_⟩
        nlinarith

end Papers.arxiv_2601_03897

end
