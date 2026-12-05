module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nader H. Bshouty, "Sublinear Time
   Algorithms for Abelian Group Property Testing", arXiv:2606.23162,
   https://arxiv.org/abs/2606.23162. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/


public import Papers.arxiv_2606_23162.RandHandleOracle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Stochastic Correctness of `Random-Generators` (`Lemma \ref{AlgGabelian21}`)

Proves the probabilistic correctness of the shared BSGS generator-discovery RAM phase
(`genBSGSPhaseProg`), the size-oblivious PS-model doubling program (`randomGeneratorsPS`,
`Lemma \ref{AlgGabelian21}`, `main.tex:206-218`), and the single-phase FS-model wrapper
(`randomGeneratorsFSProg n`) used in Algorithm 2 (`TestersTwoSided.lean`).

## Main results

* `genBSGSPhaseProg_prob_spec`: early-phase soundness (valid output whenever `regDone = 1`, without
  assuming `|G| ≤ B²`) and full-phase completeness (`|G| ≤ B²`) for `genBSGSPhaseProg`.
* `randomGeneratorsPS_spec`: `Lemma \ref{AlgGabelian21}` (PS-model part) — size-oblivious
  `randomGeneratorsPS` halts within `psPhaseStar |G|` phases in `Õ(√|G|)` queries and RAM steps
  with probability at least `11 / 12`.
* `randomGeneratorsFSProg_spec`: single-phase FS-model `randomGeneratorsFSProg n` succeeds with
  probability at least `11 / 12` on every abelian group `(Fin n, op)` in worst-case `Õ(√n)`
  queries and RAM steps.
-/

public section

namespace Papers.arxiv_2606_23162

open Cslib
open scoped ENNReal

/-! ### Stochastic Analysis of the Sample Loop (`genBSGSSampleBody`) -/

/-- The seven phase-parameter registers preserved across `genBSGSPhaseProg`. -/
abbrev phaseParamReg (r : ℕ) : Prop :=
  r = regPSB ∨ r = regBitsB ∨ r = regB2 ∨ r = regBitsB2 ∨
  r = regPhase ∨ r = regSamples ∨ r = regStageLim

private def SampleInv {G : Type} [CommGroup G] [Fintype G] [Nonempty G]
    (O : RandHandleOracle G (· * ·)) (s₀ : RAMState) (ω₀ : O.Ω)
    (inv : GenPSInv O.toDetHandleOracle s₀ ω₀) (s : RAMState) (ω : O.Ω) : Prop :=
  (∀ h g, O.decode ω₀ h = some g → O.decode ω h = some g) ∧
  (∀ a, a ≠ arrPSCoord → s.arrs a = s₀.arrs a) ∧
  (∀ r, (r < 97 ∨ (100 ≤ r ∧ r < 110)) → r ≠ regFoundNew → r ≠ regCand →
    r ≠ regSampleIdx → r ≠ regSampleLim → s.regs r = s₀.regs r) ∧
  (s.regs regFoundNew = 0 ∨
    (s.regs regFoundNew = 1 ∧ ∃ x : G, O.decode ω (s.regs regCand) = some x ∧ x ∉ inv.subgroup))

private theorem genBSGSSampleBody_step_spec {G : Type} [CommGroup G] [Fintype G] [Nonempty G]
    (O : RandHandleOracle G (· * ·)) (s₀ : RAMState) (ω₀ : O.Ω)
    (inv : GenPSInv O.toDetHandleOracle s₀ ω₀) (hSB : SplitBoxReady O.toDetHandleOracle s₀ ω₀ inv)
    (s : RAMState) (ω : O.Ω) (hSI : SampleInv O s₀ ω₀ inv s ω) :
    (∀ r ∈ (genBSGSSampleBody.runRandH O s ω).support,
      r.1.regs regSampleIdx = s.regs regSampleIdx ∧
      r.1.regs regSampleLim = s.regs regSampleLim ∧
      SampleInv O s₀ ω₀ inv r.1 r.2.1 ∧
      (s.regs regFoundNew = 1 → r.1.regs regFoundNew = 1)) ∧
    (s.regs regFoundNew = 0 → inv.subgroup ≠ ⊤ →
      (genBSGSSampleBody.runRandH O s ω).toOuterMeasure
        {r | r.1.regs regFoundNew = 0} ≤ (2⁻¹ : ENNReal)) := by
  obtain ⟨hMono, hArr, hReg, hF⟩ := hSI
  have hSBu := hSB.transport hMono hArr fun r hr => hReg r
    (by rcases hr with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact Or.inl (by decide)
        · exact Or.inl (by decide)
        · exact Or.inl (by omega)
        · exact Or.inr (by omega))
    (by
      have : regFoundNew = 90 := rfl
      rcases hr with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [decide; decide; omega; omega])
    (by
      have : regCand = 91 := rfl
      rcases hr with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [decide; decide; omega; omega])
    (by
      have : regSampleIdx = 88 := rfl
      rcases hr with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [decide; decide; omega; omega])
    (by
      have : regSampleLim = 89 := rfl
      rcases hr with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [decide; decide; omega; omega])
  by_cases hF0 : s.regs regFoundNew = 0
  · have hcond : (RAMExpr.eq (.reg regFoundNew) (.const 0)).eval s ≠ 0 := by
      simp [hF0]
    let stepFn : G → RAMState × O.Ω × ℕ × ℕ := fun x =>
      let (h, ω1) := O.sampleStep ω x
      let s1 := s.setReg regCand h
      let (s2, ω2, c2, q2) := (memberHProg regCand).execDetH O.toDetHandleOracle s1 ω1
      if s2.regs regMemFound = 0 then
        (s2.setReg regFoundNew 1, ω2, 3 + (1 + (c2 + 5)), O.sampleQ + (q2 + 0))
      else
        (s2, ω2, 3 + (1 + (c2 + 4)), O.sampleQ + (q2 + 0))
    have hrun : genBSGSSampleBody.runRandH O s ω =
        (Probability.PMF.uniformOfFintype G).map stepFn := by
      rw [genBSGSSampleBody_eq, runRandH_ite]
      split_ifs
      simp only [ramSeq_cons_cons, ramSeq_singleton, runRandH_seq, runRandH_oracleSample,
        PMF.map, PMF.bind_bind, PMF.pure_bind]
      congr 1; funext x
      dsimp only [Function.comp_apply, stepFn]
      rcases hsx : O.sampleStep ω x with ⟨h, ω1⟩
      simp only [hsx, PMF.pure_bind]
      rw [RAMStmt.runRandH_of_isDetFS O (memberHProg_isDetFS regCand), PMF.pure_bind]
      rcases hm : (memberHProg regCand).execDetH O.toDetHandleOracle (s.setReg regCand h) ω1 with
        ⟨s2, ω2, c2, q2⟩
      simp only [runRandH_ite, runRandH_assign, runRandH_skip, RAMExpr.eval_const,
        RAMExpr.eval_reg, RAMExpr.eval_eq, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_eq]
      by_cases hm0 : s2.regs regMemFound = 0
      · simp [hm0]
      · simp [hm0]
    have hEach : ∀ x : G,
        let r := stepFn x
        r.1.regs regSampleIdx = s.regs regSampleIdx ∧
        r.1.regs regSampleLim = s.regs regSampleLim ∧
        SampleInv O s₀ ω₀ inv r.1 r.2.1 ∧
        (r.1.regs regFoundNew = 0 → x ∈ inv.subgroup) := by
      intro x
      dsimp only [stepFn]
      have hSamp := O.sample_spec ω x
      rcases hsx : O.sampleStep ω x with ⟨h, ω1⟩
      simp only [hsx] at hSamp ⊢
      obtain ⟨hDecX, hMono1⟩ := hSamp
      have hMono01 : ∀ k y, O.decode ω₀ k = some y → O.decode ω1 k = some y :=
        fun k y hk => hMono1 k y (hMono k y hk)
      have hSBu1 := hSBu.transport (s' := s.setReg regCand h) hMono1 (fun _ _ => by simp)
        fun r hr => RAMState.setReg_regs_ne _ (by
          have : regCand = 91 := rfl
          rcases hr with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [decide; decide; omega; omega]) _
      have hMem := memberHProg_spec O.toDetHandleOracle (regZ := regCand) (Or.inl (by decide))
        (s.setReg regCand h) ω1 _ hSBu1 x (by simp [hDecX])
      rcases hm : (memberHProg regCand).execDetH O.toDetHandleOracle (s.setReg regCand h) ω1 with
        ⟨s2, ω2, c2, q2⟩
      simp only [hm] at hMem ⊢
      obtain ⟨hM01, hMIff, _, hMMono, hMArr, hMReg⟩ := hMem
      have hMono02 : ∀ k y, O.decode ω₀ k = some y → O.decode ω2 k = some y :=
        fun k y hk => hMMono k y (hMono01 k y hk)
      have hs2Idx : s2.regs regSampleIdx = s.regs regSampleIdx := by
        rw [hMReg regSampleIdx (Or.inl (by decide))]
        exact RAMState.setReg_regs_ne _ (by decide) _
      have hs2Lim : s2.regs regSampleLim = s.regs regSampleLim := by
        rw [hMReg regSampleLim (Or.inl (by decide))]
        exact RAMState.setReg_regs_ne _ (by decide) _
      have hs2F : s2.regs regFoundNew = 0 := by
        rw [hMReg regFoundNew (Or.inl (by decide)),
          RAMState.setReg_regs_ne _ (by decide : regFoundNew ≠ regCand)]
        exact hF0
      have hs2Cand : O.decode ω2 (s2.regs regCand) = some x := by
        rw [hMReg regCand (Or.inl (by decide))]
        simpa using hMMono h x hDecX
      split_ifs with hm0
      · have hxNot : x ∉ inv.subgroup := by
          intro hx
          have h1 : s2.regs regMemFound = 1 := hMIff.mpr hx
          omega
        refine ⟨by rw [RAMState.setReg_regs_ne _ (by decide)]; exact hs2Idx,
          by rw [RAMState.setReg_regs_ne _ (by decide)]; exact hs2Lim,
          ⟨hMono02, fun a ha => by
             rw [RAMState.setReg_arrs, hMArr a ha, RAMState.setReg_arrs, hArr a ha],
           fun r hr hrf hrc hri hrl => by
             rw [RAMState.setReg_regs_ne _ hrf,
               hMReg r (hr.elim Or.inl (fun h => Or.inr (Or.inl h)))]
             rw [RAMState.setReg_regs_ne _ hrc]; exact hReg r hr hrf hrc hri hrl,
           Or.inr ⟨RAMState.setReg_regs_same _ _ _, x,
             by rw [RAMState.setReg_regs_ne _ (by decide)]; exact hs2Cand, hxNot⟩⟩,
          fun h => by simp at h⟩
      · have hm1 : s2.regs regMemFound = 1 := by omega
        have hxIn : x ∈ inv.subgroup := hMIff.mp hm1
        refine ⟨hs2Idx, hs2Lim,
          ⟨hMono02, fun a ha => by rw [hMArr a ha, RAMState.setReg_arrs, hArr a ha],
           fun r hr hrf hrc hri hrl => by
             rw [hMReg r (hr.elim Or.inl (fun h => Or.inr (Or.inl h)))]
             rw [RAMState.setReg_regs_ne _ hrc]; exact hReg r hr hrf hrc hri hrl,
           Or.inl hs2F⟩,
          fun _ => hxIn⟩
    constructor
    · intro r hr
      rw [hrun, PMF.mem_support_map_iff] at hr
      obtain ⟨x, _, rfl⟩ := hr
      have hx := hEach x
      exact ⟨hx.1, hx.2.1, hx.2.2.1, fun h => by omega⟩
    · intro _ hHne
      rw [hrun, PMF.toOuterMeasure_map_apply]
      exact (MeasureTheory.measure_mono
        (μ := (Probability.PMF.uniformOfFintype G).toOuterMeasure)
        fun x hx => (hEach x).2.2.2 hx).trans (uniformOfFintype_subgroup_le_half inv.subgroup hHne)
  · have hrun : genBSGSSampleBody.runRandH O s ω = PMF.pure (s, ω, 4, 0) := by
      simp [genBSGSSampleBody_eq, runRandH_ite, runRandH_skip, hF0]
    constructor
    · intro r hr
      rw [hrun, PMF.mem_support_pure_iff] at hr
      subst hr
      exact ⟨rfl, rfl, ⟨hMono, hArr, hReg, hF⟩, fun h => h⟩
    · intro h0; exact absurd h0 hF0

private theorem genBSGSSampleLoop_spec {G : Type} [CommGroup G] [Fintype G] [Nonempty G]
    (O : RandHandleOracle G (· * ·)) (s₀ : RAMState) (ω₀ : O.Ω)
    (inv : GenPSInv O.toDetHandleOracle s₀ ω₀) (hSB : SplitBoxReady O.toDetHandleOracle s₀ ω₀ inv)
    (hF0 : s₀.regs regFoundNew = 0) :
    let P := (forUpProg regSampleIdx regSampleLim (.reg regSamples) genBSGSSampleBody).runRandH
      O s₀ ω₀
    (∀ r ∈ P.support, SampleInv O s₀ ω₀ inv r.1 r.2.1) ∧
    (inv.subgroup ≠ ⊤ →
      P.toOuterMeasure {r | r.1.regs regFoundNew = 0} ≤ (2⁻¹ : ENNReal) ^ s₀.regs regSamples) := by
  dsimp only
  rw [runRandH_forUpProg_step O (by decide : regSampleIdx ≠ regSampleLim)]
  set L := s₀.regs regSamples
  set s1 := (s₀.setReg regSampleLim L).setReg regSampleIdx 0
  have hSI1 : SampleInv O s₀ ω₀ inv s1 ω₀ := by
    refine ⟨fun _ _ h => h, fun _ _ => by simp [s1], fun r _ _ _ hri hrl => ?_, ?_⟩
    · simp [s1, RAMState.setReg_regs_ne _ hri, RAMState.setReg_regs_ne _ hrl]
    · left
      simp only [s1, RAMState.setReg_regs_ne _ (by decide : regFoundNew ≠ regSampleIdx),
        RAMState.setReg_regs_ne _ (by decide : regFoundNew ≠ regSampleLim), hF0]
  have hLoop : ∀ (k m : ℕ) (s : RAMState) (ω : O.Ω),
      m + k = L → s.regs regSampleIdx = m → s.regs regSampleLim = L →
      SampleInv O s₀ ω₀ inv s ω →
      let Q := RAMStmt.runRandHLoop O
        (fun st ω' =>
          (genBSGSSampleBody.seq
            (.assign regSampleIdx (.add (.reg regSampleIdx) (.const 1)))).runRandH O st ω')
        (.lt (.reg regSampleIdx) (.reg regSampleLim)) k s ω
      (∀ r ∈ Q.support, SampleInv O s₀ ω₀ inv r.1 r.2.1 ∧
        (s.regs regFoundNew = 1 → r.1.regs regFoundNew = 1)) ∧
      (inv.subgroup ≠ ⊤ →
        Q.toOuterMeasure {r | r.1.regs regFoundNew = 0} ≤
          (if s.regs regFoundNew = 0 then (2⁻¹ : ENNReal) ^ k else 0)) := by
    intro k
    induction k with
    | zero =>
      intro m s ω _ _ _ hSI
      rw [runRandHLoop_zero]
      constructor
      · intro r hr
        rw [PMF.mem_support_pure_iff] at hr; subst hr
        exact ⟨hSI, fun h => h⟩
      · intro _
        rw [PMF.toOuterMeasure_pure_apply]
        by_cases h0 : s.regs regFoundNew = 0 <;> simp [h0]
    | succ k ih =>
      intro m s ω hmk hI hL hSI
      have hcond : (RAMExpr.lt (.reg regSampleIdx) (.reg regSampleLim)).eval s ≠ 0 := by
        simp [hI, hL]; omega
      have hUnf : RAMStmt.runRandHLoop O
          (fun st ω' =>
            (genBSGSSampleBody.seq
              (.assign regSampleIdx (.add (.reg regSampleIdx) (.const 1)))).runRandH O st ω')
          (.lt (.reg regSampleIdx) (.reg regSampleLim)) (k + 1) s ω =
          ((genBSGSSampleBody.seq
              (.assign regSampleIdx (.add (.reg regSampleIdx) (.const 1)))).runRandH O s ω).bind
            fun (s₁, ω₁, c₁, q₁) =>
              (RAMStmt.runRandHLoop O
                (fun st ω' =>
                  (genBSGSSampleBody.seq
                    (.assign regSampleIdx (.add (.reg regSampleIdx) (.const 1)))).runRandH O st ω')
                (.lt (.reg regSampleIdx) (.reg regSampleLim)) k s₁ ω₁).bind fun (s₂, ω₂, c₂, q₂) =>
                  PMF.pure (s₂, ω₂, (RAMExpr.lt (.reg regSampleIdx) (.reg regSampleLim)).cost +
                    c₁ + c₂, q₁ + q₂) := by
        rw [runRandHLoop_succ]; split_ifs; rfl
      dsimp only
      rw [hUnf]
      have hStep := genBSGSSampleBody_step_spec O s₀ ω₀ inv hSB s ω hSI
      have hSeqMap :
          (genBSGSSampleBody.seq (.assign regSampleIdx
              (.add (.reg regSampleIdx) (.const 1)))).runRandH O s ω =
            (genBSGSSampleBody.runRandH O s ω).map fun x =>
              (x.1.setReg regSampleIdx (x.1.regs regSampleIdx + 1), x.2.1,
                x.2.2.1 + 4, x.2.2.2 + 0) := by
        simp only [runRandH_seq, runRandH_assign, RAMExpr.eval_const, RAMExpr.eval_reg,
          RAMExpr.eval_add, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_add, PMF.pure_bind]
        rfl
      have hMid : ∀ r ∈ ((genBSGSSampleBody.seq (.assign regSampleIdx
          (.add (.reg regSampleIdx) (.const 1)))).runRandH O s ω).support,
          r.1.regs regSampleIdx = m + 1 ∧ r.1.regs regSampleLim = L ∧
          SampleInv O s₀ ω₀ inv r.1 r.2.1 ∧
          (s.regs regFoundNew = 1 → r.1.regs regFoundNew = 1) := by
        intro r hr
        rw [hSeqMap, PMF.mem_support_map_iff] at hr
        obtain ⟨x, hx, rfl⟩ := hr
        obtain ⟨hxI, hxL, hxSI, hxF⟩ := hStep.1 x hx
        refine ⟨by simp [hxI, hI],
          by rw [RAMState.setReg_regs_ne _ (by decide)]; exact hxL.trans hL,
          ⟨hxSI.1, fun a ha => by simpa [RAMState.setReg_arrs] using hxSI.2.1 a ha,
           fun y hy hrf hrc hri hrl => by
             rw [RAMState.setReg_regs_ne _ hri]; exact hxSI.2.2.1 y hy hrf hrc hri hrl,
           by rw [RAMState.setReg_regs_ne _ (by decide : regFoundNew ≠ regSampleIdx),
               RAMState.setReg_regs_ne _ (by decide : regCand ≠ regSampleIdx)]; exact hxSI.2.2.2⟩,
          fun h1 => by rw [RAMState.setReg_regs_ne _ (by decide)]; exact hxF h1⟩
      have hSup : ∀ r ∈
          (((genBSGSSampleBody.seq
              (.assign regSampleIdx (.add (.reg regSampleIdx) (.const 1)))).runRandH O s ω).bind
            fun (s₁, ω₁, c₁, q₁) =>
              (RAMStmt.runRandHLoop O
                (fun st ω' =>
                  (genBSGSSampleBody.seq
                    (.assign regSampleIdx (.add (.reg regSampleIdx) (.const 1)))).runRandH O st ω')
                (.lt (.reg regSampleIdx) (.reg regSampleLim)) k s₁ ω₁).bind fun (s₂, ω₂, c₂, q₂) =>
                  PMF.pure (s₂, ω₂, (RAMExpr.lt (.reg regSampleIdx) (.reg regSampleLim)).cost +
                    c₁ + c₂, q₁ + q₂)).support,
          SampleInv O s₀ ω₀ inv r.1 r.2.1 ∧
            (s.regs regFoundNew = 1 → r.1.regs regFoundNew = 1) := by
        intro r hr
        obtain ⟨⟨s₁, ω₁, c₁, q₁⟩, h₁, h₂⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
        obtain ⟨h1I, h1L, h1SI, h1F⟩ := hMid _ h₁
        obtain ⟨⟨s₂, ω₂, c₂, q₂⟩, h₃, h₄⟩ := (PMF.mem_support_bind_iff _ _ _).mp h₂
        rw [PMF.mem_support_pure_iff] at h₄; subst h₄
        have hRest := (ih (m + 1) s₁ ω₁ (by omega) h1I h1L h1SI).1 _ h₃
        exact ⟨hRest.1, fun h => hRest.2 (h1F h)⟩
      refine ⟨hSup, fun hHne => ?_⟩
      by_cases hF0s : s.regs regFoundNew = 0
      · simp only [hF0s, ↓reduceIte]
        have h1Le : ((genBSGSSampleBody.seq (.assign regSampleIdx
            (.add (.reg regSampleIdx) (.const 1)))).runRandH O s ω).toOuterMeasure
            {r | r.1.regs regFoundNew = 0} ≤ 2⁻¹ := by
          rw [hSeqMap, PMF.toOuterMeasure_map_apply]
          have hset : (fun x : RAMState × O.Ω × ℕ × ℕ =>
              (x.1.setReg regSampleIdx (x.1.regs regSampleIdx + 1), x.2.1,
                x.2.2.1 + 4, x.2.2.2 + 0)) ⁻¹' {r | r.1.regs regFoundNew = 0} =
              {r | r.1.regs regFoundNew = 0} := by
            ext x; simp
          rw [hset]
          exact hStep.2 hF0s hHne
        have hMul := Cslib.Probability.PMF.toOuterMeasure_bind_le_mul_ennreal
          ((genBSGSSampleBody.seq (.assign regSampleIdx
            (.add (.reg regSampleIdx) (.const 1)))).runRandH O s ω)
          (fun (s₁, ω₁, c₁, q₁) =>
            (RAMStmt.runRandHLoop O
              (fun st ω' =>
                (genBSGSSampleBody.seq (.assign regSampleIdx
                  (.add (.reg regSampleIdx) (.const 1)))).runRandH O st ω')
              (.lt (.reg regSampleIdx) (.reg regSampleLim)) k s₁ ω₁).bind
              fun (s₂, ω₂, c₂, q₂) =>
                PMF.pure (s₂, ω₂, (RAMExpr.lt (.reg regSampleIdx) (.reg regSampleLim)).cost +
                  c₁ + c₂, q₁ + q₂))
          {r | r.1.regs regFoundNew = 0}
          {r | r.1.regs regFoundNew = 0}
          h1Le
          (fun ⟨s₁, ω₁, c₁, q₁⟩ h₁ hs₁0 => by
            change s₁.regs regFoundNew = 0 at hs₁0
            obtain ⟨h1I, h1L, h1SI, _⟩ := hMid _ h₁
            have hRest := (ih (m + 1) s₁ ω₁ (by omega) h1I h1L h1SI).2 hHne
            simp only [hs₁0, ↓reduceIte] at hRest
            change ((RAMStmt.runRandHLoop _ _ _ k s₁ ω₁).map fun (s₂, ω₂, c₂, q₂) =>
              (s₂, ω₂, (RAMExpr.lt (.reg regSampleIdx) (.reg regSampleLim)).cost + c₁ + c₂,
                q₁ + q₂)).toOuterMeasure _ ≤ _
            rw [PMF.toOuterMeasure_map_apply]; exact hRest)
          (fun ⟨s₁, ω₁, c₁, q₁⟩ h₁ hs₁nz => by
            change s₁.regs regFoundNew ≠ 0 at hs₁nz
            obtain ⟨h1I, h1L, h1SI, _⟩ := hMid _ h₁
            have hRest := (ih (m + 1) s₁ ω₁ (by omega) h1I h1L h1SI).2 hHne
            simp only [hs₁nz, ↓reduceIte] at hRest
            have hle : ((RAMStmt.runRandHLoop O
                (fun st ω' =>
                  (genBSGSSampleBody.seq (.assign regSampleIdx
                    (.add (.reg regSampleIdx) (.const 1)))).runRandH O st ω')
                (.lt (.reg regSampleIdx) (.reg regSampleLim)) k s₁ ω₁).bind
                fun (s₂, ω₂, c₂, q₂) =>
                  PMF.pure (s₂, ω₂, (RAMExpr.lt (.reg regSampleIdx) (.reg regSampleLim)).cost +
                    c₁ + c₂, q₁ + q₂)).toOuterMeasure {r | r.1.regs regFoundNew = 0} ≤ 0 := by
              change ((RAMStmt.runRandHLoop _ _ _ k s₁ ω₁).map _).toOuterMeasure _ ≤ 0
              rw [PMF.toOuterMeasure_map_apply]; exact hRest
            exact le_antisymm hle zero_le)
        simpa only [pow_succ'] using hMul
      · simp only [hF0s, ↓reduceIte]
        have hF1s : s.regs regFoundNew = 1 := by
          rcases hSI.2.2.2 with h | ⟨h, _⟩
          · exact absurd h hF0s
          · exact h
        refine (toOuterMeasure_le_of_support _ (T := ∅) fun r hr h0 => ?_).trans (by simp)
        have h1 : r.1.regs regFoundNew = 1 := (hSup r hr).2 hF1s
        change r.1.regs regFoundNew = 0 at h0
        omega
  have hFinal := hLoop L 0 s1 ω₀ (zero_add L)
    (by simp [s1])
    (by simp [s1]) hSI1
  have hMapEq :
      ((RAMStmt.runRandHLoop O
        (fun st ω' =>
          (genBSGSSampleBody.seq
            (.assign regSampleIdx (.add (.reg regSampleIdx) (.const 1)))).runRandH O st ω')
        (.lt (.reg regSampleIdx) (.reg regSampleLim)) L s1 ω₀).bind fun (st, ω', c, q) =>
          PMF.pure (st, ω', 1 + (RAMExpr.reg regSamples).cost + (2 + (1 + c)), q)) =
      (RAMStmt.runRandHLoop O
        (fun st ω' =>
          (genBSGSSampleBody.seq
            (.assign regSampleIdx (.add (.reg regSampleIdx) (.const 1)))).runRandH O st ω')
        (.lt (.reg regSampleIdx) (.reg regSampleLim)) L s1 ω₀).map fun (st, ω', c, q) =>
          (st, ω', 1 + (RAMExpr.reg regSamples).cost + (2 + (1 + c)), q) := rfl
  simp only [RAMExpr.eval_reg]
  rw [hMapEq]
  refine ⟨fun r hr => ?_, fun hHne => ?_⟩
  · rw [PMF.mem_support_map_iff] at hr
    obtain ⟨x, hx, rfl⟩ := hr
    exact (hFinal.1 x hx).1
  · rw [PMF.toOuterMeasure_map_apply]
    have hF1 : s1.regs regFoundNew = 0 := by
      simp [s1, hF0]
    have h2 := hFinal.2 hHne
    simp only [hF1, ↓reduceIte] at h2
    exact h2

/-! ### Stochastic Analysis of `genBSGSStageBody` and `genBSGSPhaseProg` -/

private def StageOK {G : Type} [CommGroup G] [Fintype G] [Nonempty G]
    (O : RandHandleOracle G (· * ·)) (s₀ : RAMState) (fullPhase : Prop) (j : ℕ)
    (s : RAMState) (ω : O.Ω) : Prop :=
  GenPSArith s ∧
  (∀ r, phaseParamReg r → s.regs r = s₀.regs r) ∧
  (s.regs regDone = 0 ∨ s.regs regDone = 1) ∧
  (s.regs regGotId = 0 ∨ s.regs regGotId = 1) ∧
  (s.regs regDone = 1 → s.regs regGotId = 1) ∧
  (fullPhase → s.regs regGotId = 1) ∧
  (s.regs regGotId = 1 →
    ∃ inv : GenPSInv O.toDetHandleOracle s ω,
      (s.regs regDone = 1 → inv.subgroup = ⊤) ∧
      (s.regs regDone = 0 → j ≤ inv.t))

private theorem genPSArith_setReg_stageIdx {s : RAMState} (hA : GenPSArith s) (v : ℕ) :
    GenPSArith (s.setReg regStageIdx v) :=
  { hB1 := by simpa using hA.hB1
    hBbits := by simpa using hA.hBbits
    hB2 := by simpa using hA.hB2
    hB2bits := by simpa using hA.hB2bits
    hK2 := fun i hi => by
      rw [RAMState.setReg_regs_ne _ (by decide : regT ≠ regStageIdx)] at hi
      rw [RAMState.setReg_arrs]; exact hA.hK2 i hi
    hHSize := by
      simp only [RAMState.setReg_arrs,
        RAMState.setReg_regs_ne _ (by decide : regHSize ≠ regStageIdx),
        RAMState.setReg_regs_ne _ (by decide : regT ≠ regStageIdx)]
      exact hA.hHSize
    hHle := by simpa using hA.hHle
    ht_lt := by simpa using hA.ht_lt }

private theorem genPSArith_setReg_done {s : RAMState} (hA : GenPSArith s) (v : ℕ) :
    GenPSArith (s.setReg regDone v) :=
  { hB1 := by simpa using hA.hB1
    hBbits := by simpa using hA.hBbits
    hB2 := by simpa using hA.hB2
    hB2bits := by simpa using hA.hB2bits
    hK2 := fun i hi => by
      rw [RAMState.setReg_regs_ne _ (by decide : regT ≠ regDone)] at hi
      rw [RAMState.setReg_arrs]; exact hA.hK2 i hi
    hHSize := by
      simp only [RAMState.setReg_arrs,
        RAMState.setReg_regs_ne _ (by decide : regHSize ≠ regDone),
        RAMState.setReg_regs_ne _ (by decide : regT ≠ regDone)]
      exact hA.hHSize
    hHle := by simpa using hA.hHle
    ht_lt := by simpa using hA.ht_lt }

private theorem genBSGSStageBody_prob_step {G : Type} [CommGroup G] [Fintype G] [Nonempty G]
    (O : RandHandleOracle G (· * ·)) (s₀ : RAMState) (j : ℕ)
    (s : RAMState) (ω : O.Ω)
    (hOK : StageOK O s₀ (Fintype.card G ≤ s₀.regs regB2) j s ω) :
    (genBSGSStageBody.runRandH O s ω).toOuterMeasure
      {r | ¬ (r.1.regs regStageIdx = s.regs regStageIdx ∧
        r.1.regs regStageLim = s.regs regStageLim ∧
        StageOK O s₀ (Fintype.card G ≤ s₀.regs regB2) (j + 1)
          (r.1.setReg regStageIdx (r.1.regs regStageIdx + 1)) r.2.1)} ≤
      (2⁻¹ : ENNReal) ^ s₀.regs regSamples := by
  obtain ⟨hA, hP, hD01, hG01, hDG, hFullG, hInvG⟩ := hOK
  have liftStage : ∀ (u : RAMState) (ωu : O.Ω),
      StageOK O s₀ (Fintype.card G ≤ s₀.regs regB2) (j + 1) u ωu →
      StageOK O s₀ (Fintype.card G ≤ s₀.regs regB2) (j + 1)
        (u.setReg regStageIdx (u.regs regStageIdx + 1)) ωu := by
    intro u ωu ⟨huA, huP, huD, huG, huDG, huFG, huI⟩
    refine ⟨genPSArith_setReg_stageIdx huA _,
      fun r hr => by
        rw [RAMState.setReg_regs_ne _ (by
          rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
        exact huP r hr,
      by rw [RAMState.setReg_regs_ne _ (by decide : regDone ≠ regStageIdx)]; exact huD,
      by rw [RAMState.setReg_regs_ne _ (by decide : regGotId ≠ regStageIdx)]; exact huG,
      by rw [RAMState.setReg_regs_ne _ (by decide : regDone ≠ regStageIdx),
          RAMState.setReg_regs_ne _ (by decide : regGotId ≠ regStageIdx)]; exact huDG,
      by rw [RAMState.setReg_regs_ne _ (by decide : regGotId ≠ regStageIdx)]; exact huFG,
      fun h1 => ?_⟩
    rw [RAMState.setReg_regs_ne _ (by decide : regGotId ≠ regStageIdx)] at h1
    obtain ⟨inv, hTop, htLe⟩ := huI h1
    refine ⟨inv.transport (fun _ _ h => h)
        (RAMState.setReg_regs_ne _ (by decide) _) (RAMState.setReg_regs_ne _ (by decide) _)
        (RAMState.setReg_regs_ne _ (by decide) _) (RAMState.setReg_regs_ne _ (by decide) _)
        (by simp) (by simp) (by simp),
      fun hd => by
        rw [RAMState.setReg_regs_ne _ (by decide : regDone ≠ regStageIdx)] at hd
        exact hTop hd,
      fun hd => by
        rw [RAMState.setReg_regs_ne _ (by decide : regDone ≠ regStageIdx)] at hd
        exact htLe hd⟩
  by_cases hD0 : s.regs regDone = 0
  · by_cases hG1 : s.regs regGotId = 1
    · obtain ⟨inv, _, hjLe⟩ := hInvG hG1
      have hjt : j ≤ inv.t := hjLe hD0
      have hSBRes := buildSplitBoxProg_spec O.toDetHandleOracle s ω inv hA
      rcases hrB : buildSplitBoxProg.execDetH O.toDetHandleOracle s ω with ⟨s1, ω1, c1, q1⟩
      rw [hrB] at hSBRes; dsimp only at hSBRes
      obtain ⟨inv1, h1t, _, hSB1, _, h1R100⟩ := hSBRes
      set s2 := s1.setReg regFoundNew 0
      have hs1D : s1.regs regDone = 0 := (h1R100 regDone (by decide)).trans hD0
      have hs1G : s1.regs regGotId = 1 := (h1R100 regGotId (by decide)).trans hG1
      have hs1P : ∀ r, phaseParamReg r → s1.regs r = s₀.regs r := fun r hr =>
        (h1R100 r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans
          (hP r hr)
      have hSB2 := hSB1.transport (s' := s2) (fun _ _ h => h) (fun _ _ => by simp [s2]) fun r hr =>
        RAMState.setReg_regs_ne _ (by
          have : regFoundNew = 90 := rfl
          rcases hr with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [decide; decide; omega; omega]) _
      set inv2 := inv1.transport (s' := s2) (fun _ _ h => h)
        (RAMState.setReg_regs_ne _ (by decide) _) (RAMState.setReg_regs_ne _ (by decide) _)
        (RAMState.setReg_regs_ne _ (by decide) _) (RAMState.setReg_regs_ne _ (by decide) _)
        (by simp [s2]) (by simp [s2]) (by simp [s2])
      have hs2Sam : s2.regs regSamples = s₀.regs regSamples := by
        rw [RAMState.setReg_regs_ne _ (by decide : regSamples ≠ regFoundNew)]
        exact hs1P regSamples (by right; right; right; right; right; left; rfl)
      have hSamSpec := genBSGSSampleLoop_spec O s2 ω1 _ hSB2 (RAMState.setReg_regs_same _ _ _)
      rw [hs2Sam] at hSamSpec
      let tailFn : RAMState × O.Ω × ℕ × ℕ → RAMState × O.Ω × ℕ × ℕ := fun (s3, ω3, c3, q3) =>
        if s3.regs regFoundNew = 0 then
          (s3.setReg regDone 1, ω3, 3 + (3 + (c1 + (2 + (c3 + 5)))), q1 + (0 + (q3 + 0)))
        else
          let (s4, ω4, c4, q4) := bsgsOrderRelProg.execDetH O.toDetHandleOracle s3 ω3
          (s4, ω4, 3 + (3 + (c1 + (2 + (c3 + (3 + c4))))), q1 + (0 + (q3 + q4)))
      have hStageRun : genBSGSStageBody.runRandH O s ω =
          ((forUpProg regSampleIdx regSampleLim (.reg regSamples) genBSGSSampleBody).runRandH
            O s2 ω1).map tailFn := by
        have hcD : (RAMExpr.eq (.reg regDone) (.const 0)).eval s ≠ 0 := by simp [hD0]
        have hcG : (RAMExpr.eq (.reg regGotId) (.const 1)).eval s ≠ 0 := by simp [hG1]
        rw [genBSGSStageBody_eq, runRandH_ite]
        split_ifs
        rw [runRandH_ite]
        split_ifs
        simp only [ramSeq_cons_cons, ramSeq_singleton, runRandH_seq, runRandH_assign,
          RAMStmt.runRandH_of_isDetFS O buildSplitBoxProg_isDetFS, hrB, PMF.pure_bind,
          PMF.bind_bind, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_eq, s2, PMF.map]
        congr 1; funext ⟨s3, ω3, c3, q3⟩
        dsimp only [Function.comp_apply, tailFn]
        by_cases h3F : s3.regs regFoundNew = 0
        · simp [runRandH_ite, runRandH_assign, h3F]
        · simp only [runRandH_ite, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_eq,
            RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_eq, h3F, ↓reduceIte, ne_eq,
            not_true_eq_false, RAMStmt.runRandH_of_isDetFS O bsgsOrderRelProg_isDetFS,
            PMF.pure_bind]
      rw [hStageRun, PMF.toOuterMeasure_map_apply]
      have hGoodLift : ∀ (s3 : RAMState) (ω3 : O.Ω) (c3 q3 : ℕ),
          SampleInv O s2 ω1 inv2 s3 ω3 →
          (inv1.subgroup = ⊤ ∨ s3.regs regFoundNew = 1) →
          let r := tailFn (s3, ω3, c3, q3)
          r.1.regs regStageIdx = s.regs regStageIdx ∧
          r.1.regs regStageLim = s.regs regStageLim ∧
          StageOK O s₀ (Fintype.card G ≤ s₀.regs regB2) (j + 1)
            (r.1.setReg regStageIdx (r.1.regs regStageIdx + 1)) r.2.1 := by
        intro s3 ω3 c3 q3 hSI hCase
        obtain ⟨h3Mono, h3Arr, h3Reg, h3F⟩ := hSI
        have h3SB := hSB2.transport h3Mono h3Arr fun r hr => h3Reg r
          (by rcases hr with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩
              · exact Or.inl (by decide)
              · exact Or.inl (by decide)
              · exact Or.inl (by omega)
              · exact Or.inr (by omega))
          (by
            have : regFoundNew = 90 := rfl
            rcases hr with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [decide; decide; omega; omega])
          (by
            have : regCand = 91 := rfl
            rcases hr with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [decide; decide; omega; omega])
          (by
            have : regSampleIdx = 88 := rfl
            rcases hr with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [decide; decide; omega; omega])
          (by
            have : regSampleLim = 89 := rfl
            rcases hr with rfl | rfl | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> [decide; decide; omega; omega])
        have h3Idx : s3.regs regStageIdx = s.regs regStageIdx := by
          rw [h3Reg regStageIdx (Or.inl (by decide)) (by decide) (by decide) (by decide)
              (by decide),
            RAMState.setReg_regs_ne _ (by decide : regStageIdx ≠ regFoundNew)]
          exact h1R100 regStageIdx (by decide)
        have h3Lim : s3.regs regStageLim = s.regs regStageLim := by
          rw [h3Reg regStageLim (Or.inl (by decide)) (by decide) (by decide) (by decide)
              (by decide),
            RAMState.setReg_regs_ne _ (by decide : regStageLim ≠ regFoundNew)]
          exact h1R100 regStageLim (by decide)
        have h3P : ∀ r, phaseParamReg r → s3.regs r = s₀.regs r := fun r hr => by
          rw [h3Reg r
              (Or.inl (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide))
              (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
              (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
              (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
              (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
            RAMState.setReg_regs_ne _
              (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
          exact hs1P r hr
        have h3D : s3.regs regDone = 0 := by
          rw [h3Reg regDone (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide),
            RAMState.setReg_regs_ne _ (by decide : regDone ≠ regFoundNew)]
          exact hs1D
        have h3G : s3.regs regGotId = 1 := by
          rw [h3Reg regGotId (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide),
            RAMState.setReg_regs_ne _ (by decide : regGotId ≠ regFoundNew)]
          exact hs1G
        dsimp only [tailFn]
        split_ifs with h3F0
        · have hTop : inv1.subgroup = ⊤ := hCase.resolve_right (by omega)
          refine ⟨by rw [RAMState.setReg_regs_ne _ (by decide)]; exact h3Idx,
            by rw [RAMState.setReg_regs_ne _ (by decide)]; exact h3Lim,
            liftStage _ _ ⟨genPSArith_setReg_done h3SB.arith.arith 1,
              fun r hr => by
                rw [RAMState.setReg_regs_ne _
                  (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
                exact h3P r hr,
              Or.inr (RAMState.setReg_regs_same _ _ _),
              Or.inr (by rw [RAMState.setReg_regs_ne _ (by decide)]; exact h3G),
              fun _ => by rw [RAMState.setReg_regs_ne _ (by decide)]; exact h3G,
              fun _ => by rw [RAMState.setReg_regs_ne _ (by decide)]; exact h3G,
              fun _ => ⟨(inv2.transport h3Mono
                  (h3Reg regId (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide))
                  (h3Reg regT (Or.inl (by decide)) (by decide) (by decide) (by decide) (by decide))
                  (h3Reg regHSize (Or.inl (by decide)) (by decide) (by decide) (by decide)
                    (by decide))
                  (h3Reg regBitsB2 (Or.inl (by decide)) (by decide) (by decide) (by decide)
                    (by decide))
                  (h3Arr arrGen (by decide)) (h3Arr arrK (by decide))
                  (h3Arr arrLFlat (by decide))).transport (fun _ _ h => h)
                  (RAMState.setReg_regs_ne _ (by decide) _)
                  (RAMState.setReg_regs_ne _ (by decide) _)
                  (RAMState.setReg_regs_ne _ (by decide) _)
                  (RAMState.setReg_regs_ne _ (by decide) _)
                  (by simp) (by simp) (by simp),
                fun _ => hTop, fun h => by simp at h⟩⟩⟩
        · rcases h3F with h0 | ⟨_, x, hxDec, hxNot⟩
          · exact absurd h0 h3F0
          · have hExt := bsgsOrderRelProg_sound O.toDetHandleOracle s3 ω3 _ h3SB x hxDec hxNot
            rcases hrE : bsgsOrderRelProg.execDetH O.toDetHandleOracle s3 ω3 with
              ⟨s4, ω4, c4, q4⟩
            rw [hrE] at hExt; dsimp only at hExt
            obtain ⟨h4A, _, h4Reg, h4Case, h4Fin⟩ := hExt
            have h4Idx : s4.regs regStageIdx = s.regs regStageIdx :=
              (h4Reg regStageIdx (by right; right; decide)).trans h3Idx
            have h4Lim : s4.regs regStageLim = s.regs regStageLim :=
              (h4Reg regStageLim (by right; right; decide)).trans h3Lim
            have h4P : ∀ r, phaseParamReg r → s4.regs r = s₀.regs r := fun r hr =>
              (h4Reg r (by
                rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
                  right <;> right <;> decide)).trans (h3P r hr)
            have h4D : s4.regs regDone = 0 :=
              (h4Reg regDone (by right; right; decide)).trans h3D
            have h4Full : Fintype.card G ≤ s₀.regs regB2 → s4.regs regGotId = 1 := by
              intro hCard
              have hCard3 : Fintype.card G ≤ s3.regs regB2 := by
                rw [h3P regB2 (by right; right; left; rfl)]; exact hCard
              exact ((h4Fin ‹Fintype G› hCard3).1).trans h3G
            refine ⟨h4Idx, h4Lim, liftStage s4 ω4 ⟨h4A, h4P, Or.inl h4D, ?_, fun h => by omega,
              h4Full, ?_⟩⟩
            · rcases h4Case with h0 | ⟨hEq, _, _⟩
              · exact Or.inl h0
              · exact Or.inr (hEq.trans h3G)
            · intro h4G1
              rcases h4Case with h0 | ⟨_, inv4, h4t⟩
              · omega
              · refine ⟨inv4, fun h => by omega, fun _ => by
                  have : inv4.t = inv1.t + 1 := h4t
                  omega⟩
      by_cases hTop : inv1.subgroup = ⊤
      · refine (toOuterMeasure_le_of_support _ (T := ∅) fun ⟨s3, ω3, c3, q3⟩ hsup hbad =>
          hbad (hGoodLift s3 ω3 c3 q3 (hSamSpec.1 _ hsup) (Or.inl hTop))).trans (by simp)
      · refine (toOuterMeasure_le_of_support _ fun ⟨s3, ω3, c3, q3⟩ hsup hbad => ?_).trans
            (hSamSpec.2 hTop)
        have hSI := hSamSpec.1 _ hsup
        rcases hSI.2.2.2 with h0 | ⟨h1, _⟩
        · exact h0
        · exact absurd (hGoodLift s3 ω3 c3 q3 hSI (Or.inr h1)) hbad
    · have hG0 : s.regs regGotId = 0 := by omega
      have hrun : genBSGSStageBody.runRandH O s ω = PMF.pure (s, ω, 7, 0) := by
        simp [genBSGSStageBody_eq, runRandH_ite, runRandH_skip, hD0, hG0]
      rw [hrun, PMF.toOuterMeasure_pure_apply]
      have hOK' : StageOK O s₀ (Fintype.card G ≤ s₀.regs regB2) (j + 1) s ω :=
        ⟨hA, hP, hD01, hG01, hDG, hFullG, fun h => absurd h (by omega)⟩
      simp [liftStage s ω hOK']
  · have hD1 : s.regs regDone = 1 := by omega
    have hrun : genBSGSStageBody.runRandH O s ω = PMF.pure (s, ω, 4, 0) := by
      simp [genBSGSStageBody_eq, runRandH_ite, runRandH_skip, hD1]
    rw [hrun, PMF.toOuterMeasure_pure_apply]
    have hOK' : StageOK O s₀ (Fintype.card G ≤ s₀.regs regB2) (j + 1) s ω :=
      ⟨hA, hP, hD01, hG01, hDG, hFullG, fun h1 => by
        obtain ⟨inv, hTop, _⟩ := hInvG h1
        exact ⟨inv, hTop, fun h0 => absurd h0 (by omega)⟩⟩
    simp [liftStage s ω hOK']

private theorem genPSInv_empty {G : Type} [CommGroup G] (O : DetHandleOracle G (· * ·))
    (s : RAMState) (ω : O.Ω) (hId : O.decode ω (s.regs regId) = some 1)
    (hT : s.regs regT = 0) (hH : s.regs regHSize = 1) :
    ∃ inv : GenPSInv O s ω, inv.t = 0 := by
  refine ⟨{ t := 0
            K := fun i => Fin.elim0 i
            L := fun i _ => Fin.elim0 i
            a := fun i => Fin.elim0 i
            hK2 := fun i => Fin.elim0 i
            hLlt := fun i _ _ => Fin.elim0 i
            hLzero := fun i _ _ => Fin.elim0 i
            hrel := fun i => Fin.elim0 i
            hinj := fun u v _ => by ext i; exact Fin.elim0 i
            hId := hId
            hT := hT
            hHSize := by simp [hH]
            hGen := fun i => Fin.elim0 i
            hKarr := fun i => Fin.elim0 i
            hLFarr := fun i _ _ => Fin.elim0 i }, rfl⟩

private theorem fullGenPSInv_of_pack {G : Type} [CommGroup G] [Fintype G]
    (O : DetHandleOracle G (· * ·)) {s : RAMState} {ω : O.Ω} (inv : GenPSInv O s ω)
    (hTop : inv.subgroup = ⊤) (hD1 : s.regs regDone = 1) :
    let sp := (packLFlatToLProg.execPure s).1
    let sf := sp.setReg regN (sp.regs regHSize)
    IsFullGenPSInv O sf ω := by
  dsimp only
  set sp := (packLFlatToLProg.execPure s).1
  set sf := sp.setReg regN (sp.regs regHSize)
  have hPack := packLFlatToLProg_spec inv.hLzero s inv.hT inv.hKarr inv.hLFarr
  obtain ⟨hKLp, hArrp, hRegp, _⟩ := hPack
  have hKpos : ∀ i : Fin inv.t, 0 < inv.K i := fun i => by have := inv.hK2 i; omega
  have hsurj : Function.Surjective (evalHom inv.K inv.L hKpos inv.a inv.hrel) :=
    MonoidHom.range_eq_top.mp hTop
  have hbij : Function.Bijective (evalHom inv.K inv.L hKpos inv.a inv.hrel) :=
    ⟨inv.hinj, hsurj⟩
  have hprod : (∏ i : Fin inv.t, inv.K i) = Fintype.card G := by
    rw [← card_monomialGroup inv.K inv.L hKpos]
    exact Fintype.card_of_bijective hbij
  have htLog : inv.t ≤ Nat.log 2 (Fintype.card G) := by
    have hpow : 2 ^ inv.t ≤ Fintype.card G := by
      rw [← hprod]
      calc 2 ^ inv.t = ∏ _ : Fin inv.t, 2 := by simp
        _ ≤ ∏ i : Fin inv.t, inv.K i := Finset.prod_le_prod fun i _ => inv.hK2 i
    exact Nat.le_log_of_pow_le (by omega) hpow
  have hRegf : ∀ r < 125, r ≠ regN → sf.regs r = s.regs r := fun r hr hrN =>
    (RAMState.setReg_regs_ne _ hrN _).trans (hRegp r hr)
  let invF : GenPSInv O sf ω := inv.transport (fun _ _ h => h)
    (hRegf regId (by decide) (by decide)) (hRegf regT (by decide) (by decide))
    (hRegf regHSize (by decide) (by decide)) (hRegf regBitsB2 (by decide) (by decide))
    (by simpa [sf] using hArrp arrGen (by decide))
    (by simpa [sf] using hArrp arrK (by decide))
    (by simpa [sf] using hArrp arrLFlat (by decide))
  have hN : sf.regs regN = Fintype.card G := by
    rw [RAMState.setReg_regs_same, hRegp regHSize (by decide), inv.hHSize, hprod]
  have hKLf : RAMHasKL invF.K invF.L sf :=
    ⟨(RAMState.setReg_regs_ne _ (by decide : regT ≠ regN) _).trans hKLp.1,
     fun i => (congrFun (congrFun (RAMState.setReg_arrs _ _ _) arrK) i.val).trans (hKLp.2.1 i),
     fun i j =>
       (congrFun (congrFun (RAMState.setReg_arrs _ _ _) arrL) (i.val * inv.t + j.val)).trans
         (hKLp.2.2 i j)⟩
  exact ⟨invF, hTop, (hRegf regDone (by decide) (by decide)).trans hD1,
    hN, htLog, hprod, hKLf, hbij⟩

/-- Probabilistic specification of `genBSGSPhaseProg` for any finite abelian group `G` and
`RandHandleOracle G (· * ·)`:
1. **Early-phase and general soundness** (without assuming `|G| ≤ B²`): the probability of setting
   `regDone = 1` without a valid full-group `IsFullGenPSInv` or failing to preserve `phaseParamReg`
   is at most `stageLim / 2 ^ samples`.
2. **Full-phase completeness**: when `|G| ≤ B²` and `bitsB2 ≤ stageLim`, the probability of NOT
   ending with `IsFullGenPSInv` is at most `stageLim / 2 ^ samples`. -/
theorem genBSGSPhaseProg_prob_spec {G : Type} [CommGroup G] [Fintype G] [Nonempty G]
    (O : RandHandleOracle G (· * ·)) (s₀ : RAMState) (ω₀ : O.Ω)
    (hB1 : 1 ≤ s₀.regs regPSB) (hBbits : s₀.regs regPSB < 2 ^ s₀.regs regBitsB)
    (hB2 : s₀.regs regB2 = s₀.regs regPSB * s₀.regs regPSB)
    (hB2bits : s₀.regs regB2 < 2 ^ s₀.regs regBitsB2) (hBi2pos : 1 ≤ s₀.regs regBitsB2) :
    let P := genBSGSPhaseProg.runRandH O s₀ ω₀
    let err : ENNReal := (s₀.regs regStageLim : ENNReal) / (2 : ENNReal) ^ s₀.regs regSamples
    P.toOuterMeasure
      {r | ¬ ((∀ x, phaseParamReg x → r.1.regs x = s₀.regs x) ∧
        (r.1.regs regDone = 0 ∨ r.1.regs regDone = 1) ∧
        (r.1.regs regDone = 1 → IsFullGenPSInv O.toDetHandleOracle r.1 r.2.1) ∧
        (Fintype.card G ≤ s₀.regs regB2 → s₀.regs regBitsB2 ≤ s₀.regs regStageLim →
          IsFullGenPSInv O.toDetHandleOracle r.1 r.2.1))} ≤ err := by
  dsimp only
  set sPre0 := ((s₀.setReg regT 0).setReg regHSize 1).setReg regDone 0
  set stageLim := s₀.regs regStageLim
  set samples := s₀.regs regSamples
  have hsPre0P : ∀ r, phaseParamReg r → sPre0.regs r = s₀.regs r := fun r hr => by
    rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [sPre0]
  let postSample (x : G) : PMF (RAMState × O.Ω × ℕ × ℕ) :=
    let (h, ω1) := O.sampleStep ω₀ x
    let s1 := sPre0.setReg regCand h
    let (s5, ω5, c5, q5) := (bsgsIdProg regCand).execDetH O.toDetHandleOracle s1 ω1
    let stagePMF : PMF (RAMState × O.Ω × ℕ × ℕ) :=
      if s5.regs regGotId = 1 then
        ((forUpProg regStageIdx regStageLim (.reg regStageLim) genBSGSStageBody).runRandH
          O s5 ω5).bind fun (s6, ω6, c6, q6) => PMF.pure (s6, ω6, 3 + c6, q6)
      else PMF.pure (s5, ω5, 4, 0)
    stagePMF.bind fun (s6, ω6, c6, q6) =>
      if s6.regs regDone = 1 then
        let (sp, cp) := packLFlatToLProg.execPure s6
        PMF.pure (sp.setReg regN (sp.regs regHSize), ω6,
          2 + (2 + (2 + (1 + (c5 + (c6 + (3 + (cp + 2))))))), O.sampleQ + (q5 + (q6 + 0)))
      else
        PMF.pure (s6, ω6, 2 + (2 + (2 + (1 + (c5 + (c6 + 4))))), O.sampleQ + (q5 + (q6 + 0)))
  have hUnfold : genBSGSPhaseProg.runRandH O s₀ ω₀ =
      (Probability.PMF.uniformOfFintype G).bind postSample := by
    simp only [genBSGSPhaseProg_eq, ramSeq_cons_cons, ramSeq_singleton, runRandH_seq,
      runRandH_assign, runRandH_oracleSample, RAMExpr.cost_const, PMF.pure_bind, PMF.map,
      PMF.bind_bind, zero_add]
    congr 1; funext x
    dsimp only [Function.comp_apply, postSample]
    rcases hsx : O.sampleStep ω₀ x with ⟨h, ω1⟩
    simp only [hsx, PMF.pure_bind]
    rw [show ((s₀.setReg regT ((RAMExpr.const 0).eval s₀)).setReg regHSize
          ((RAMExpr.const 1).eval _)).setReg regDone ((RAMExpr.const 0).eval _) = sPre0 from rfl,
      RAMStmt.runRandH_of_isDetFS O (bsgsIdProg_isDetFS regCand), PMF.pure_bind]
    rcases hi : (bsgsIdProg regCand).execDetH O.toDetHandleOracle (sPre0.setReg regCand h) ω1 with
      ⟨s5, ω5, c5, q5⟩
    dsimp only
    rw [runRandH_ite]
    have hTail : ∀ (s6 : RAMState) (ω6 : O.Ω) (c6 q6 : ℕ),
        (((RAMStmt.ite (.eq (.reg regDone) (.const 1))
            (ramSeq [packLFlatToLProg, .assign regN (.reg regHSize)]) .skip).runRandH
            O s6 ω6).bind fun w =>
          PMF.pure (w.1, w.2.1, 2 + (2 + (2 + (1 + (c5 + (c6 + w.2.2.1))))),
            O.sampleQ + (q5 + (q6 + w.2.2.2)))) =
        (if s6.regs regDone = 1 then
          let (sp, cp) := packLFlatToLProg.execPure s6
          PMF.pure (sp.setReg regN (sp.regs regHSize), ω6,
            2 + (2 + (2 + (1 + (c5 + (c6 + (3 + (cp + 2))))))), O.sampleQ + (q5 + (q6 + 0)))
        else
          PMF.pure (s6, ω6, 2 + (2 + (2 + (1 + (c5 + (c6 + 4))))),
            O.sampleQ + (q5 + (q6 + 0)))) := by
      intro s6 ω6 c6 q6
      rw [runRandH_ite]
      by_cases hD : s6.regs regDone = 1
      · have hcD : (RAMExpr.eq (.reg regDone) (.const 1)).eval s6 ≠ 0 := by simp [hD]
        split_ifs
        simp only [ramSeq_cons_cons, ramSeq_singleton, runRandH_seq,
          RAMStmt.runRandH_of_isDetFS O packLFlatToLProg_isPure.isDetFS,
          RAMStmt.execDetH_pure O.toDetHandleOracle packLFlatToLProg_isPure, PMF.pure_bind,
          runRandH_assign, RAMExpr.eval_reg, RAMExpr.cost_const, RAMExpr.cost_reg,
          RAMExpr.cost_eq, add_zero]
      · have hcD : ¬ (RAMExpr.eq (.reg regDone) (.const 1)).eval s6 ≠ 0 := by
          simp [hD]
        split_ifs
        simp only [runRandH_skip, PMF.pure_bind, RAMExpr.cost_const, RAMExpr.cost_reg,
          RAMExpr.cost_eq, add_zero]
    by_cases hG : s5.regs regGotId = 1
    · have hcG : (RAMExpr.eq (.reg regGotId) (.const 1)).eval s5 ≠ 0 := by simp [hG]
      split_ifs
      simp only [PMF.bind_bind, RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_eq]
      congr 1; funext ⟨s6, ω6, c6, q6⟩
      simp only [PMF.pure_bind]
      exact hTail s6 ω6 (3 + c6) q6
    · have hcG : ¬ (RAMExpr.eq (.reg regGotId) (.const 1)).eval s5 ≠ 0 := by
        simp [hG]
      split_ifs
      simp only [runRandH_skip, PMF.pure_bind, RAMExpr.cost_const, RAMExpr.cost_reg,
        RAMExpr.cost_eq, add_zero]
      exact hTail s5 ω5 4 0
  rw [hUnfold]
  refine Cslib.Probability.PMF.toOuterMeasure_bind_le _ _ _ fun x => ?_
  dsimp only [postSample]
  have hSamp := O.sample_spec ω₀ x
  rcases hsx : O.sampleStep ω₀ x with ⟨h, ω1⟩
  simp only [hsx] at hSamp ⊢
  obtain ⟨hDecX, _⟩ := hSamp
  have hs1P : ∀ r, phaseParamReg r → (sPre0.setReg regCand h).regs r = s₀.regs r := fun r hr => by
    rw [RAMState.setReg_regs_ne _
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
    exact hsPre0P r hr
  have hIdS := bsgsIdProg_spec O.toDetHandleOracle (regX := regCand) (by decide) (by decide)
    (by decide) (by decide) (by decide) (sPre0.setReg regCand h) ω1 x
    (by rw [hs1P regPSB (Or.inl rfl)]; exact hB1)
    (by rw [hs1P regPSB (Or.inl rfl), hs1P regBitsB (Or.inr (Or.inl rfl))]; exact hBbits)
    (by rw [hs1P regPSB (Or.inl rfl), hs1P regBitsB2 (Or.inr (Or.inr (Or.inr (Or.inl rfl)))),
          ← hB2]; exact hB2bits)
    (by simp [hDecX])
  rcases hi : (bsgsIdProg regCand).execDetH O.toDetHandleOracle (sPre0.setReg regCand h) ω1 with
    ⟨s5, ω5, c5, q5⟩
  simp only [hi] at hIdS ⊢
  obtain ⟨h5G01, h5Id, h5Cmp, _, _, h5Reg, _, _⟩ := hIdS
  have hs5P : ∀ r, phaseParamReg r → s5.regs r = s₀.regs r := fun r hr =>
    (h5Reg r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
      (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)).trans (hs1P r hr)
  have hs5T : s5.regs regT = 0 := by
    rw [h5Reg regT (by decide) (by decide) (by decide) (by decide)]
    simp [sPre0]
  have hs5H : s5.regs regHSize = 1 := by
    rw [h5Reg regHSize (by decide) (by decide) (by decide) (by decide)]
    simp [sPre0]
  have hs5D : s5.regs regDone = 0 := by
    rw [h5Reg regDone (by decide) (by decide) (by decide) (by decide)]
    simp [sPre0]
  have h5Full : Fintype.card G ≤ s₀.regs regB2 → s5.regs regGotId = 1 := by
    intro hCard
    apply h5Cmp
    rw [hs1P regPSB (Or.inl rfl), ← hB2]
    exact ⟨orderOf_pos x, le_trans orderOf_le_card_univ hCard⟩
  have hFinalOfOK : ∀ (s6 : RAMState) (ω6 : O.Ω),
      StageOK O s₀ (Fintype.card G ≤ s₀.regs regB2) stageLim s6 ω6 →
      let rf : RAMState × O.Ω :=
        if s6.regs regDone = 1 then
          let sp := (packLFlatToLProg.execPure s6).1
          (sp.setReg regN (sp.regs regHSize), ω6)
        else (s6, ω6)
      (∀ r, phaseParamReg r → rf.1.regs r = s₀.regs r) ∧
      (rf.1.regs regDone = 0 ∨ rf.1.regs regDone = 1) ∧
      (rf.1.regs regDone = 1 → IsFullGenPSInv O.toDetHandleOracle rf.1 rf.2) ∧
      (Fintype.card G ≤ s₀.regs regB2 → s₀.regs regBitsB2 ≤ s₀.regs regStageLim →
        IsFullGenPSInv O.toDetHandleOracle rf.1 rf.2) := by
    intro s6 ω6 ⟨h6A, h6P, h6D01, _, h6DG, h6Full, h6Inv⟩
    dsimp only
    split_ifs with h6D1
    · obtain ⟨inv6, h6Top, _⟩ := h6Inv (h6DG h6D1)
      have hFull := fullGenPSInv_of_pack O.toDetHandleOracle inv6 (h6Top h6D1) h6D1
      have hPack := packLFlatToLProg_spec inv6.hLzero s6 inv6.hT inv6.hKarr inv6.hLFarr
      have hR := hPack.2.2.1
      refine ⟨fun r hr => ?_, Or.inr (by
          rw [RAMState.setReg_regs_ne _ (by decide : regDone ≠ regN), hR regDone (by decide)]
          exact h6D1), fun _ => hFull, fun _ _ => hFull⟩
      rw [RAMState.setReg_regs_ne _
        (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide),
        hR r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
      exact h6P r hr
    · have h6D0 : s6.regs regDone = 0 := by omega
      refine ⟨h6P, h6D01, fun h => absurd h h6D1, fun hCard hBiLe => ?_⟩
      exfalso
      obtain ⟨inv6, _, hLimLe⟩ := h6Inv (h6Full hCard)
      have h1 : stageLim ≤ inv6.t := hLimLe h6D0
      have h2 : inv6.t < s₀.regs regBitsB2 := by
        rw [← inv6.hT, ← h6P regBitsB2 (by right; right; right; left; rfl)]
        exact h6A.ht_lt
      dsimp only [stageLim] at h1
      omega
  by_cases h5G : s5.regs regGotId = 1
  · simp only [h5G, ↓reduceIte, PMF.bind_bind]
    have hs5A : GenPSArith s5 :=
      { hB1 := by rw [hs5P regPSB (Or.inl rfl)]; exact hB1
        hBbits := by
          rw [hs5P regPSB (Or.inl rfl), hs5P regBitsB (Or.inr (Or.inl rfl))]; exact hBbits
        hB2 := by
          rw [hs5P regB2 (Or.inr (Or.inr (Or.inl rfl))), hs5P regPSB (Or.inl rfl)]; exact hB2
        hB2bits := by
          rw [hs5P regB2 (Or.inr (Or.inr (Or.inl rfl))),
            hs5P regBitsB2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; exact hB2bits
        hK2 := fun _ hi => by rw [hs5T] at hi; omega
        hHSize := by rw [hs5H, hs5T]; simp
        hHle := by
          rw [hs5H, hs5P regB2 (Or.inr (Or.inr (Or.inl rfl))), hB2]; exact Nat.mul_pos hB1 hB1
        ht_lt := by
          rw [hs5T, hs5P regBitsB2 (Or.inr (Or.inr (Or.inr (Or.inl rfl))))]; omega }
    obtain ⟨inv0, hinv0t⟩ := genPSInv_empty O.toDetHandleOracle s5 ω5 (h5Id h5G) hs5T hs5H
    set s5L := (s5.setReg regStageLim stageLim).setReg regStageIdx 0
    have hLim5 : RAMExpr.eval s5 (.reg regStageLim) = stageLim :=
      hs5P regStageLim (by right; right; right; right; right; right; rfl)
    have hs5L_eq : ∀ r, r ≠ regStageIdx → s5L.regs r = s5.regs r := fun r hr => by
      by_cases hrl : r = regStageLim
      · subst hrl
        rw [RAMState.setReg_regs_ne _ hr, RAMState.setReg_regs_same]
        exact hLim5.symm
      · simp [s5L, RAMState.setReg_regs_ne _ hr, RAMState.setReg_regs_ne _ hrl]
    have hOK0 : StageOK O s₀ (Fintype.card G ≤ s₀.regs regB2) 0 s5L ω5 :=
      ⟨{ hB1 := by rw [hs5L_eq regPSB (by decide)]; exact hs5A.hB1
         hBbits := by
           rw [hs5L_eq regPSB (by decide), hs5L_eq regBitsB (by decide)]; exact hs5A.hBbits
         hB2 := by rw [hs5L_eq regB2 (by decide), hs5L_eq regPSB (by decide)]; exact hs5A.hB2
         hB2bits := by
           rw [hs5L_eq regB2 (by decide), hs5L_eq regBitsB2 (by decide)]; exact hs5A.hB2bits
         hK2 := fun i hi => by
           rw [hs5L_eq regT (by decide)] at hi
           simpa [s5L] using hs5A.hK2 i hi
         hHSize := by
           rw [hs5L_eq regHSize (by decide), hs5L_eq regT (by decide)]
           simpa [s5L] using hs5A.hHSize
         hHle := by rw [hs5L_eq regHSize (by decide), hs5L_eq regB2 (by decide)]; exact hs5A.hHle
         ht_lt := by
           rw [hs5L_eq regT (by decide), hs5L_eq regBitsB2 (by decide)]; exact hs5A.ht_lt },
       fun r hr => by
         rw [hs5L_eq r (by rcases hr with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)]
         exact hs5P r hr,
       Or.inl (by rw [hs5L_eq regDone (by decide)]; exact hs5D),
       Or.inr (by rw [hs5L_eq regGotId (by decide)]; exact h5G),
       fun h => by rw [hs5L_eq regDone (by decide), hs5D] at h; omega,
       fun _ => by rw [hs5L_eq regGotId (by decide)]; exact h5G,
       fun _ => ⟨inv0.transport (fun _ _ h => h) (hs5L_eq regId (by decide))
           (hs5L_eq regT (by decide)) (hs5L_eq regHSize (by decide))
           (hs5L_eq regBitsB2 (by decide)) (by simp [s5L]) (by simp [s5L]) (by simp [s5L]),
         fun h => by rw [hs5L_eq regDone (by decide), hs5D] at h; omega,
         fun _ => Nat.zero_le _⟩⟩
    have hLoopErr := runRandH_forUpLoop_inv O (by decide : regStageIdx ≠ regStageLim)
      genBSGSStageBody (StageOK O s₀ (Fintype.card G ≤ s₀.regs regB2))
      (fun _ => (2⁻¹ : ENNReal) ^ samples) stageLim
      (fun i st ωi _ hi hL hOKi => by
        have hstep := genBSGSStageBody_prob_step O s₀ i st ωi hOKi
        refine (MeasureTheory.measure_mono (μ := (genBSGSStageBody.runRandH O st ωi).toOuterMeasure)
          fun r hr => ?_).trans hstep
        intro ⟨h1, h2, h3⟩; apply hr
        exact ⟨h1.trans hi, h2.trans hL, by simpa [h1, hi] using h3⟩)
      stageLim 0 (zero_add stageLim) s5L ω5
      (by simp [s5L])
      (by simp [s5L]) hOK0
    rw [runRandH_forUpProg_step O (by decide : regStageIdx ≠ regStageLim)]
    simp only [hLim5, PMF.bind_bind, PMF.pure_bind]
    have hMap :
        ((RAMStmt.runRandHLoop O
          (fun st ω' =>
            (genBSGSStageBody.seq
              (.assign regStageIdx (.add (.reg regStageIdx) (.const 1)))).runRandH O st ω')
          (.lt (.reg regStageIdx) (.reg regStageLim)) stageLim s5L ω5).bind fun (s6, ω6, c6, q6) =>
            if s6.regs regDone = 1 then
              let (sp, cp) := packLFlatToLProg.execPure s6
              PMF.pure (sp.setReg regN (sp.regs regHSize), ω6,
                2 + (2 + (2 + (1 + (c5 + (3 + (1 + (RAMExpr.reg regStageLim).cost +
                  (2 + (1 + c6))) + (3 + (cp + 2))))))), O.sampleQ + (q5 + (q6 + 0)))
            else
              PMF.pure (s6, ω6,
                2 + (2 + (2 + (1 + (c5 + (3 + (1 + (RAMExpr.reg regStageLim).cost +
                  (2 + (1 + c6))) + 4))))), O.sampleQ + (q5 + (q6 + 0)))) =
        (RAMStmt.runRandHLoop O
          (fun st ω' =>
            (genBSGSStageBody.seq
              (.assign regStageIdx (.add (.reg regStageIdx) (.const 1)))).runRandH O st ω')
          (.lt (.reg regStageIdx) (.reg regStageLim)) stageLim s5L ω5).map fun (s6, ω6, c6, q6) =>
            if s6.regs regDone = 1 then
              let (sp, cp) := packLFlatToLProg.execPure s6
              (sp.setReg regN (sp.regs regHSize), ω6,
                2 + (2 + (2 + (1 + (c5 + (3 + (1 + (RAMExpr.reg regStageLim).cost +
                  (2 + (1 + c6))) + (3 + (cp + 2))))))), O.sampleQ + (q5 + (q6 + 0)))
            else
              (s6, ω6,
                2 + (2 + (2 + (1 + (c5 + (3 + (1 + (RAMExpr.reg regStageLim).cost +
                  (2 + (1 + c6))) + 4))))), O.sampleQ + (q5 + (q6 + 0))) := by
      rw [PMF.map]; congr 1; funext ⟨s6, ω6, c6, q6⟩
      dsimp only [Function.comp_apply]
      by_cases hD : s6.regs regDone = 1 <;> simp [hD]
    rw [hMap, PMF.toOuterMeasure_map_apply]
    have hSumEq : ∑ _j ∈ Finset.range stageLim, (2⁻¹ : ENNReal) ^ samples =
        (stageLim : ENNReal) / (2 : ENNReal) ^ samples := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← ENNReal.inv_pow, div_eq_mul_inv]
    rw [hSumEq] at hLoopErr
    refine (MeasureTheory.measure_mono
      (μ := (RAMStmt.runRandHLoop _ _ _ stageLim s5L ω5).toOuterMeasure) ?_).trans hLoopErr
    rintro ⟨s6, ω6, c6, q6⟩ hbad ⟨_, _, hOK6⟩
    apply hbad
    have hf := hFinalOfOK s6 ω6 hOK6
    by_cases hD : s6.regs regDone = 1 <;> simpa [hD] using hf
  · simp only [h5G, ↓reduceIte, PMF.pure_bind, hs5D, zero_ne_one, PMF.toOuterMeasure_pure_apply]
    have hnotFull : ¬ Fintype.card G ≤ s₀.regs regB2 := fun h => h5G (h5Full h)
    split_ifs with hm
    · exact absurd ⟨hs5P, Or.inl hs5D, fun h1 => by rw [hs5D] at h1; exact absurd h1 (by decide),
        fun hC _ => absurd hC hnotFull⟩ hm
    · exact zero_le

/-! ### `randomGeneratorsPS_spec` (`Lemma \ref{AlgGabelian21}`, PS-Model Part) -/

private theorem two_mul_succ_le_pow (p : ℕ) : 2 * p + 1 ≤ 2 ^ (p + 1) := by
  induction p with
  | zero => decide
  | succ p ih =>
    rw [pow_succ]
    have h1 : 2 ≤ 2 ^ (p + 1) := by
      calc 2 = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ (p + 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega

private theorem sum_phase_err_le (m : ℕ) :
    ∑ j ∈ Finset.range m,
      ((2 * (j + 1) + 1 : ENNReal) / (2 : ENNReal) ^ (2 * (j + 1) + 8)) ≤
      (1 / 12 : ENNReal) := by
  have hterm : ∀ j : ℕ,
      ((2 * (j + 1) + 1 : ENNReal) / (2 : ENNReal) ^ (2 * (j + 1) + 8)) ≤
        (1 : ENNReal) / (2 : ENNReal) ^ (j + 8) := by
    intro j
    have hle : (2 * (j + 1) + 1 : ENNReal) ≤ (2 : ENNReal) ^ (j + 2) := by
      exact_mod_cast two_mul_succ_le_pow (j + 1)
    have hsplit : (2 : ENNReal) ^ (2 * (j + 1) + 8) =
        (2 : ENNReal) ^ (j + 2) * (2 : ENNReal) ^ (j + 8) := by
      rw [← pow_add]; congr 1; omega
    have hne0 : (2 : ENNReal) ^ (j + 2) ≠ 0 := by positivity
    have htop : (2 : ENNReal) ^ (j + 2) ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    calc (2 * (j + 1) + 1 : ENNReal) / (2 : ENNReal) ^ (2 * (j + 1) + 8)
        ≤ (2 : ENNReal) ^ (j + 2) / ((2 : ENNReal) ^ (j + 2) * (2 : ENNReal) ^ (j + 8)) := by
          rw [hsplit]; gcongr
      _ = 1 / (2 : ENNReal) ^ (j + 8) := by
          rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hne0) (Or.inl htop), ← mul_assoc,
            ENNReal.mul_inv_cancel hne0 htop, one_mul, div_eq_mul_inv, one_mul]
  have hgeom : ∀ k : ℕ,
      ∑ j ∈ Finset.range k, ((1 : ENNReal) / (2 : ENNReal) ^ (j + 8)) +
        (1 : ENNReal) / (2 : ENNReal) ^ (k + 7) = (1 : ENNReal) / (2 : ENNReal) ^ 7 := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, add_assoc]
      have hhalf : (1 : ENNReal) / (2 : ENNReal) ^ (k + 8) +
          (1 : ENNReal) / (2 : ENNReal) ^ (k + 1 + 7) =
          (1 : ENNReal) / (2 : ENNReal) ^ (k + 7) := by
        have heq : k + 1 + 7 = k + 8 := by omega
        rw [heq, ← two_mul, show k + 8 = (k + 7) + 1 by omega, pow_succ',
          div_eq_mul_inv, one_mul, ENNReal.mul_inv (Or.inl (by norm_num)) (Or.inl (by norm_num)),
          ← mul_assoc, ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul,
          div_eq_mul_inv, one_mul]
      rw [hhalf, ih]
  calc ∑ j ∈ Finset.range m,
        ((2 * (j + 1) + 1 : ENNReal) / (2 : ENNReal) ^ (2 * (j + 1) + 8))
      ≤ ∑ j ∈ Finset.range m, ((1 : ENNReal) / (2 : ENNReal) ^ (j + 8)) :=
        Finset.sum_le_sum fun j _ => hterm j
    _ ≤ (1 : ENNReal) / (2 : ENNReal) ^ 7 := by
        rw [← hgeom m]; exact le_self_add
    _ ≤ 1 / 12 := by
        have h12 : (12 : ENNReal) ≤ (2 : ENNReal) ^ 7 := by norm_num
        gcongr

private theorem randomGeneratorsPSPhase_prob_spec {G : Type} [CommGroup G] [Fintype G]
    [Nonempty G] [DecidableEq G] {p : ℕ} {s₀ : RAMState} (hP : PSPhaseParams p s₀)
    (ω₀ : (psRandOracle (G := G) (· * ·)).Ω) :
    let P := randomGeneratorsPSPhase.runRandH (psRandOracle (· * ·)) s₀ ω₀
    P.toOuterMeasure
      {r | ¬ ((r.1.regs regDone = 0 ∨ r.1.regs regDone = 1) ∧
        (r.1.regs regDone = 0 → PSPhaseParams (p + 1) r.1) ∧
        (r.1.regs regDone = 1 → IsFullGenPSInv (psHandleOracle (· * ·)) r.1 r.2.1) ∧
        (Fintype.card G ≤ 4 ^ p → IsFullGenPSInv (psHandleOracle (· * ·)) r.1 r.2.1))} ≤
      ((2 * p + 1 : ENNReal) / (2 : ENNReal) ^ (2 * p + 8)) := by
  obtain ⟨hp1, hPh, hB, hBi, hB2, hBi2, hSL, hSam⟩ := hP
  have hB1 : 1 ≤ s₀.regs regPSB := by rw [hB]; exact Nat.one_le_pow p 2 (by omega)
  have hBbits : s₀.regs regPSB < 2 ^ s₀.regs regBitsB := by
    rw [hB, hBi]; exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hB2eq : s₀.regs regB2 = s₀.regs regPSB * s₀.regs regPSB := by
    rw [hB2, hB, ← mul_pow]; norm_num
  have hB2bits : s₀.regs regB2 < 2 ^ s₀.regs regBitsB2 := by
    rw [hB2, hBi2, show (4 : ℕ) ^ p = 2 ^ (2 * p) by rw [pow_mul]; norm_num]
    exact Nat.pow_lt_pow_right (by omega) (by omega)
  have hSpec := genBSGSPhaseProg_prob_spec (psRandOracle (G := G) (· * ·)) s₀ ω₀
    hB1 hBbits hB2eq hB2bits (by rw [hBi2]; omega)
  rw [hSL, hSam, hB2, hBi2] at hSpec
  have hAdv : ∀ (s1 : RAMState),
      (∀ r, phaseParamReg r → s1.regs r = s₀.regs r) →
      s1.regs regDone = 0 →
      (randomGeneratorsPSAdvance.execPure s1).1.regs regDone = 0 ∧
      PSPhaseParams (p + 1) (randomGeneratorsPSAdvance.execPure s1).1 := by
    intro s1 h1P h1D
    have h1Ph : s1.regs regPhase = p := (h1P regPhase (by tauto)).trans hPh
    have h1B : s1.regs regPSB = 2 ^ p := (h1P regPSB (by tauto)).trans hB
    have h1Bi : s1.regs regBitsB = p + 1 := (h1P regBitsB (by tauto)).trans hBi
    have h1B2 : s1.regs regB2 = 4 ^ p := (h1P regB2 (by tauto)).trans hB2
    have h1Bi2 : s1.regs regBitsB2 = 2 * p + 1 := (h1P regBitsB2 (by tauto)).trans hBi2
    have h1SL : s1.regs regStageLim = 2 * p + 1 := (h1P regStageLim (by tauto)).trans hSL
    have h1Sam : s1.regs regSamples = 2 * p + 8 := (h1P regSamples (by tauto)).trans hSam
    have hStep : (randomGeneratorsPSAdvance.execPure s1).1.regs regDone = s1.regs regDone ∧
        (randomGeneratorsPSAdvance.execPure s1).1.regs regPhase = s1.regs regPhase + 1 ∧
        (randomGeneratorsPSAdvance.execPure s1).1.regs regPSB = s1.regs regPSB * 2 ∧
        (randomGeneratorsPSAdvance.execPure s1).1.regs regBitsB = s1.regs regBitsB + 1 ∧
        (randomGeneratorsPSAdvance.execPure s1).1.regs regB2 = s1.regs regB2 * 4 ∧
        (randomGeneratorsPSAdvance.execPure s1).1.regs regBitsB2 = s1.regs regBitsB2 + 2 ∧
        (randomGeneratorsPSAdvance.execPure s1).1.regs regStageLim = s1.regs regStageLim + 2 ∧
        (randomGeneratorsPSAdvance.execPure s1).1.regs regSamples = s1.regs regSamples + 2 := by
      simp [randomGeneratorsPSAdvance_eq, ramSeq_cons_cons, ramSeq_singleton]
    exact ⟨by rw [hStep.1, h1D], ⟨by omega, by rw [hStep.2.1, h1Ph],
      by rw [hStep.2.2.1, h1B, pow_succ], by rw [hStep.2.2.2.1, h1Bi],
      by rw [hStep.2.2.2.2.1, h1B2, pow_succ], by rw [hStep.2.2.2.2.2.1, h1Bi2]; omega,
      by rw [hStep.2.2.2.2.2.2.1, h1SL]; omega, by rw [hStep.2.2.2.2.2.2.2, h1Sam]; omega⟩⟩
  have hAdvPure : randomGeneratorsPSAdvance.IsPure :=
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have hMap : randomGeneratorsPSPhase.runRandH (psRandOracle (G := G) (· * ·)) s₀ ω₀ =
      (genBSGSPhaseProg.runRandH (psRandOracle (G := G) (· * ·)) s₀ ω₀).map
        fun (s1, ω1, c1, q1) =>
          if s1.regs regDone = 0 then
            let (s2, c2) := randomGeneratorsPSAdvance.execPure s1
            (s2, ω1, c1 + (3 + c2), q1 + 0)
          else (s1, ω1, c1 + 4, q1 + 0) := by
    simp only [randomGeneratorsPSPhase_eq, ramSeq_cons_cons, ramSeq_singleton, runRandH_seq,
      runRandH_ite, runRandH_skip, RAMExpr.eval_const, RAMExpr.eval_reg, RAMExpr.eval_eq,
      RAMExpr.cost_const, RAMExpr.cost_reg, RAMExpr.cost_eq, PMF.map]
    congr 1; funext ⟨s1, ω1, c1, q1⟩
    by_cases hD : s1.regs regDone = 0
    · simp only [hD, ↓reduceIte, ne_eq, one_ne_zero, not_false_eq_true,
        RAMStmt.runRandH_of_isDetFS _ hAdvPure.isDetFS,
        RAMStmt.execDetH_pure _ hAdvPure, PMF.pure_bind]
      dsimp only [Function.comp_apply]
      rcases randomGeneratorsPSAdvance.execPure s1 with ⟨s2, c2⟩
      simp [hD]
    · simp [hD]
  dsimp only
  rw [hMap, PMF.toOuterMeasure_map_apply]
  have hNumCast : ((2 * p + 1 : ℕ) : ENNReal) = 2 * (p : ENNReal) + 1 := by push_cast; ring
  rw [hNumCast] at hSpec
  refine (MeasureTheory.measure_mono (μ := (genBSGSPhaseProg.runRandH _ s₀ ω₀).toOuterMeasure)
    fun ⟨s1, ω1, c1, q1⟩ hbad => ?_).trans hSpec
  intro ⟨h1P, h1D01, h1Full, h1Cmp⟩
  apply hbad
  dsimp only
  by_cases hD0 : s1.regs regDone = 0
  · simp only [hD0, ↓reduceIte]
    obtain ⟨hAD, hAP⟩ := hAdv s1 h1P hD0
    rcases hAdvEq : randomGeneratorsPSAdvance.execPure s1 with ⟨s2, c2⟩
    rw [hAdvEq] at hAD hAP; dsimp only at hAD hAP ⊢
    refine ⟨Or.inl hAD, fun _ => hAP, fun h => by rw [hAD] at h; omega, fun hCard => ?_⟩
    exfalso
    have hF := h1Cmp hCard le_rfl
    obtain ⟨_, _, hD1, _⟩ := hF
    rw [hD0] at hD1; exact absurd hD1 (by decide)
  · simp only [hD0, ↓reduceIte]
    have hD1 : s1.regs regDone = 1 := h1D01.resolve_left hD0
    exact ⟨Or.inr hD1, fun h => False.elim h, fun _ => h1Full hD1, fun _ => h1Full hD1⟩

private theorem randomGeneratorsPS_runLoop_prob {G : Type} [CommGroup G] [Fintype G]
    [Nonempty G] [DecidableEq G] (k p : ℕ) (s : RAMState) (c q : ℕ)
    (ω : (psRandOracle (G := G) (· * ·)).Ω)
    (hk : 1 ≤ k) (hD0 : s.regs regDone = 0) (hP : PSPhaseParams p s)
    (hCover : Fintype.card G ≤ 4 ^ (p + k - 1)) :
    (ProbOracleComp.runWith (psHandler (G := G) (· * ·))
      (randomGeneratorsPS.runLoop k s c q) ω.1).toOuterMeasure
      {x | ¬ (∃ out, x.1 = some out ∧ ∃ hnd : x.2.Nodup,
        IsFullGenPSInv (psHandleOracle (· * ·)) out.1 ⟨x.2, hnd⟩)} ≤
      ∑ j ∈ Finset.range k,
        ((2 * (p + j) + 1 : ENNReal) / (2 : ENNReal) ^ (2 * (p + j) + 8)) := by
  induction k generalizing p s c q ω with
  | zero => omega
  | succ k ih =>
    have hLoopEq : randomGeneratorsPS.runLoop (k + 1) s c q =
        (randomGeneratorsPSPhase.compilePS s >>= fun (s₁, c₁, q₁) =>
          randomGeneratorsPS.runLoop k s₁ (c + 1 + c₁) (q + q₁)) := by
      simp only [PSIterProgram.runLoop_succ, randomGeneratorsPS_doneReg, randomGeneratorsPS_phase,
        hD0, ne_eq, not_true_eq_false, ↓reduceIte]
    rw [hLoopEq, ProbOracleComp.runWith_bind,
      RAMStmt.runWith_compilePS_eq_runRandH (· * ·) randomGeneratorsPSPhase_isRandFree s ω,
      PMF.bind_map]
    have hPh := randomGeneratorsPSPhase_prob_spec (G := G) hP ω
    cases k with
    | zero =>
      have hCard : Fintype.card G ≤ 4 ^ p := by simpa using hCover
      have hsum : ∑ j ∈ Finset.range 1,
          ((2 * (p + j) + 1 : ENNReal) / (2 : ENNReal) ^ (2 * (p + j) + 8)) =
          ((2 * p + 1 : ENNReal) / (2 : ENNReal) ^ (2 * p + 8)) := by simp
      rw [hsum]
      refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le
        (randomGeneratorsPSPhase.runRandH (psRandOracle (· * ·)) s ω)
        (fun r => ProbOracleComp.runWith (psHandler (G := G) (· * ·))
          (randomGeneratorsPS.runLoop 0 r.1 (c + 1 + r.2.2.1) (q + r.2.2.2)) r.2.1.1)
        {r | IsFullGenPSInv (psHandleOracle (· * ·)) r.1 r.2.1}
        _ 0 (fun ⟨s1, ω1, c1, q1⟩ _ hFull => ?_)).trans ?_
      · dsimp only at hFull ⊢
        have h1D1 : s1.regs regDone = 1 := by obtain ⟨_, _, h, _⟩ := hFull; exact h
        have h0 : randomGeneratorsPS.runLoop 0 s1 (c + 1 + c1) (q + q1) =
            pure (some (s1, c + 1 + c1 + 1, q + q1)) := by
          simp only [PSIterProgram.runLoop_zero, randomGeneratorsPS_doneReg, h1D1, ne_eq,
            one_ne_zero, not_false_eq_true, ↓reduceIte]
        rw [h0, ProbOracleComp.runWith_pure, PMF.toOuterMeasure_pure_apply]
        have hex : ∃ out, some (s1, c + 1 + c1 + 1, q + q1) = some out ∧
            ∃ hnd : ω1.1.Nodup, IsFullGenPSInv (psHandleOracle (· * ·)) out.1 ⟨ω1.1, hnd⟩ :=
          ⟨(s1, c + 1 + c1 + 1, q + q1), rfl, ω1.2, hFull⟩
        have hnot : (some (s1, c + 1 + c1 + 1, q + q1), ω1.1) ∉
            {x : Option (RAMState × ℕ × ℕ) × List G |
              ¬ (∃ out, x.1 = some out ∧ ∃ hnd : x.2.Nodup,
                IsFullGenPSInv (psHandleOracle (· * ·)) out.1 ⟨x.2, hnd⟩)} :=
          fun h => h hex
        simp only [hnot, ↓reduceIte, le_refl]
      · rw [add_zero]
        refine (MeasureTheory.measure_mono
          (μ := (randomGeneratorsPSPhase.runRandH _ s ω).toOuterMeasure)
          fun r hr => ?_).trans hPh
        intro ⟨_, _, _, hCmp⟩
        exact hr (hCmp hCard)
    | succ k' =>
      have hsum : ∑ j ∈ Finset.range (k' + 2),
          ((2 * (p + j) + 1 : ENNReal) / (2 : ENNReal) ^ (2 * (p + j) + 8)) =
          ((2 * p + 1 : ENNReal) / (2 : ENNReal) ^ (2 * p + 8)) +
          ∑ j ∈ Finset.range (k' + 1),
            ((2 * (p + 1 + j) + 1 : ENNReal) / (2 : ENNReal) ^ (2 * (p + 1 + j) + 8)) := by
        rw [Finset.sum_range_succ', Nat.add_zero, Nat.cast_zero, add_zero, add_comm]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : (2 * ((p : ENNReal) + ((j + 1 : ℕ) : ENNReal)) + 1 : ENNReal) =
            2 * ((p : ENNReal) + 1 + (j : ENNReal)) + 1 := by push_cast; ring
        have h2 : 2 * (p + (j + 1)) + 8 = 2 * (p + 1 + j) + 8 := by omega
        rw [h1, h2]
      rw [hsum]
      refine (Cslib.Probability.PMF.toOuterMeasure_bind_failure_le
        (randomGeneratorsPSPhase.runRandH (psRandOracle (· * ·)) s ω)
        (fun r => ProbOracleComp.runWith (psHandler (G := G) (· * ·))
          (randomGeneratorsPS.runLoop (k' + 1) r.1 (c + 1 + r.2.2.1) (q + r.2.2.2)) r.2.1.1)
        {r | (r.1.regs regDone = 0 ∨ r.1.regs regDone = 1) ∧
          (r.1.regs regDone = 0 → PSPhaseParams (p + 1) r.1) ∧
          (r.1.regs regDone = 1 → IsFullGenPSInv (psHandleOracle (· * ·)) r.1 r.2.1)}
        _
        (∑ j ∈ Finset.range (k' + 1),
          ((2 * (p + 1 + j) + 1 : ENNReal) / (2 : ENNReal) ^ (2 * (p + 1 + j) + 8)))
        (fun ⟨s1, ω1, c1, q1⟩ _ ⟨h1D01, h1P, h1Full⟩ => ?_)).trans ?_
      · dsimp only at h1D01 h1P h1Full ⊢
        rcases h1D01 with h1D0 | h1D1
        · have hih := ih (p + 1) s1 (c + 1 + c1) (q + q1) ω1 (by omega) h1D0 (h1P h1D0)
            (by simpa [show p + 1 + (k' + 1) - 1 = p + (k' + 1 + 1) - 1 by omega] using hCover)
          have hsumEq : ∑ j ∈ Finset.range (k' + 1),
              ((2 * (((p + 1 : ℕ) : ENNReal) + j) + 1) / (2 : ENNReal) ^ (2 * (p + 1 + j) + 8)) =
              ∑ j ∈ Finset.range (k' + 1),
                ((2 * ((p : ENNReal) + 1 + j) + 1) / (2 : ENNReal) ^ (2 * (p + 1 + j) + 8)) :=
            Finset.sum_congr rfl fun j _ => by
              have h1 : (2 * (((p + 1 : ℕ) : ENNReal) + (j : ENNReal)) + 1 : ENNReal) =
                  2 * ((p : ENNReal) + 1 + (j : ENNReal)) + 1 := by push_cast; ring
              rw [h1]
          rw [hsumEq] at hih
          exact hih
        · have hstop : randomGeneratorsPS.runLoop (k' + 1) s1 (c + 1 + c1) (q + q1) =
              pure (some (s1, c + 1 + c1 + 1, q + q1)) := by
            simp only [PSIterProgram.runLoop_succ, randomGeneratorsPS_doneReg, h1D1, ne_eq,
              one_ne_zero, not_false_eq_true, ↓reduceIte]
          rw [hstop, ProbOracleComp.runWith_pure, PMF.toOuterMeasure_pure_apply]
          have hex : ∃ out, some (s1, c + 1 + c1 + 1, q + q1) = some out ∧
              ∃ hnd : ω1.1.Nodup, IsFullGenPSInv (psHandleOracle (· * ·)) out.1 ⟨ω1.1, hnd⟩ :=
            ⟨(s1, c + 1 + c1 + 1, q + q1), rfl, ω1.2, h1Full h1D1⟩
          have hnot : (some (s1, c + 1 + c1 + 1, q + q1), ω1.1) ∉
              {x : Option (RAMState × ℕ × ℕ) × List G |
                ¬ (∃ out, x.1 = some out ∧ ∃ hnd : x.2.Nodup,
                  IsFullGenPSInv (psHandleOracle (· * ·)) out.1 ⟨x.2, hnd⟩)} :=
            fun h => h hex
          simp only [hnot, ↓reduceIte, zero_le]
      · refine add_le_add_left ((MeasureTheory.measure_mono
          (μ := (randomGeneratorsPSPhase.runRandH _ s ω).toOuterMeasure)
          fun r hr => ?_).trans hPh) _
        intro h
        exact hr ⟨h.1, h.2.1, h.2.2.1⟩

/-- `Lemma \ref{AlgGabelian21}` (PS-model part, `main.tex:206-218`): the size-oblivious doubling
algorithm `randomGeneratorsPS` halts within `psPhaseStar |G|` phases on every finite abelian group
`G` with probability at least `11 / 12`, outputting a valid full-group monomial-group generator
basis (`IsFullGenPSInv`) in `≤ psCumQueryBound (psPhaseStar |G|) = Õ(√|G|)` queries and
`≤ psCumStepBound (psPhaseStar |G|) = Õ(√|G|)` RAM steps. -/
theorem randomGeneratorsPS_spec {G : Type} [CommGroup G] [Fintype G] [Nonempty G] [DecidableEq G] :
    let maxP := psPhaseStar (Fintype.card G)
    let P := randomGeneratorsPS.run maxP RAMState.empty
    ProbOracleComp.IsQueryBounded P (psCumQueryBound maxP) ∧
    (∀ out, some out ∈ P.support →
      out.2.1 ≤ psCumStepBound maxP ∧ out.2.2 ≤ psCumQueryBound maxP) ∧
    (11 / 12 : ENNReal) ≤
      (ProbOracleComp.runWith (psHandler (G := G) (· * ·)) P []).toOuterMeasure
        {x | ∃ out, x.1 = some out ∧ ∃ hnd : x.2.Nodup,
          IsFullGenPSInv (psHandleOracle (· * ·)) out.1 ⟨x.2, hnd⟩} := by
  dsimp only
  set maxP := psPhaseStar (Fintype.card G)
  refine ⟨randomGeneratorsPS_run_isQueryBounded maxP RAMState.empty,
    fun out hout => randomGeneratorsPS_run_support_bounds maxP RAMState.empty hout, ?_⟩
  have hInitPure : randomGeneratorsPSInit.IsPure :=
    ⟨trivial, trivial, trivial, trivial, trivial, trivial, trivial, trivial⟩
  have hRun : randomGeneratorsPS.run maxP RAMState.empty =
      randomGeneratorsPS.runLoop maxP (randomGeneratorsPSInit.execPure RAMState.empty).1
        (randomGeneratorsPSInit.execPure RAMState.empty).2 0 := by
    simp only [PSIterProgram.run_eq]
    change randomGeneratorsPSInit.compilePS RAMState.empty >>= _ = _
    rw [RAMStmt.compilePS_pure hInitPure, pure_bind]
  rw [hRun]
  have hInit : (randomGeneratorsPSInit.execPure RAMState.empty).1.regs regDone = 0 ∧
      PSPhaseParams 1 (randomGeneratorsPSInit.execPure RAMState.empty).1 := by
    refine ⟨?_, ⟨le_rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩ <;>
      simp [randomGeneratorsPSInit_eq, ramSeq_cons_cons, ramSeq_singleton]
  have hFail := randomGeneratorsPS_runLoop_prob (G := G) maxP 1
    (randomGeneratorsPSInit.execPure RAMState.empty).1
    (randomGeneratorsPSInit.execPure RAMState.empty).2 0 ⟨[], List.nodup_nil⟩
    (by have := psPhaseStar_pos (Fintype.card G); dsimp only [maxP]; omega) hInit.1 hInit.2
    (by
      rw [show 1 + maxP - 1 = maxP by
        have := psPhaseStar_pos (Fintype.card G); dsimp only [maxP]; omega]
      exact le_four_pow_psPhaseStar (Fintype.card G))
  have hFailLe : (ProbOracleComp.runWith (psHandler (G := G) (· * ·))
      (randomGeneratorsPS.runLoop maxP (randomGeneratorsPSInit.execPure RAMState.empty).1
        (randomGeneratorsPSInit.execPure RAMState.empty).2 0) []).toOuterMeasure
      {x | ∃ out, x.1 = some out ∧ ∃ hnd : x.2.Nodup,
        IsFullGenPSInv (psHandleOracle (· * ·)) out.1 ⟨x.2, hnd⟩}ᶜ ≤ (1 / 12 : ENNReal) := by
    have hsum : ∑ j ∈ Finset.range maxP,
        ((2 * (((1 : ℕ) : ENNReal) + j) + 1) / (2 : ENNReal) ^ (2 * (1 + j) + 8)) =
        ∑ j ∈ Finset.range maxP,
          ((2 * ((j : ENNReal) + 1) + 1) / (2 : ENNReal) ^ (2 * (j + 1) + 8)) :=
      Finset.sum_congr rfl fun j _ => by
        have h1 : (2 * (((1 : ℕ) : ENNReal) + (j : ENNReal)) + 1 : ENNReal) =
            2 * ((j : ENNReal) + 1) + 1 := by push_cast; ring
        have h2 : 2 * (1 + j) + 8 = 2 * (j + 1) + 8 := by omega
        rw [h1, h2]
    exact hFail.trans (hsum.trans_le (sum_phase_err_le maxP))
  have hCompl := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal
    (ProbOracleComp.runWith (psHandler (G := G) (· * ·))
      (randomGeneratorsPS.runLoop maxP (randomGeneratorsPSInit.execPure RAMState.empty).1
        (randomGeneratorsPSInit.execPure RAMState.empty).2 0) [])
    {x | ∃ out, x.1 = some out ∧ ∃ hnd : x.2.Nodup,
      IsFullGenPSInv (psHandleOracle (· * ·)) out.1 ⟨x.2, hnd⟩}
  have h11 : (11 / 12 : ENNReal) + (1 / 12 : ENNReal) = 1 := by
    rw [← ENNReal.add_div, show (11 : ENNReal) + 1 = 12 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have hneTop : (1 / 12 : ENNReal) ≠ ⊤ := by simp
  have hle : (11 / 12 : ENNReal) + (1 / 12 : ENNReal) ≤
      (ProbOracleComp.runWith (psHandler (G := G) (· * ·))
        (randomGeneratorsPS.runLoop maxP (randomGeneratorsPSInit.execPure RAMState.empty).1
          (randomGeneratorsPSInit.execPure RAMState.empty).2 0) []).toOuterMeasure
        {x | ∃ out, x.1 = some out ∧ ∃ hnd : x.2.Nodup,
          IsFullGenPSInv (psHandleOracle (· * ·)) out.1 ⟨x.2, hnd⟩} + (1 / 12 : ENNReal) :=
    calc (11 / 12 : ENNReal) + (1 / 12 : ENNReal) = 1 := h11
      _ = _ := hCompl.symm
      _ ≤ _ := add_le_add_right hFailLe _
  exact (ENNReal.add_le_add_iff_right hneTop).mp hle

/-! ### `randomGeneratorsFSProg_spec` (FS-Model Algorithm 2 Generator Discovery) -/

/-- Single-phase FS-model `Random-Generators` specification: on every abelian group operation `op`
on `Fin n` (`n ≥ 1`), `randomGeneratorsFSProg n` succeeds with probability at least `11 / 12` with
a valid full-group generator basis (`IsFullGenPSInv`) in worst-case `fsGenQueryBound n = Õ(√n)`
queries and `fsGenStepBound n = Õ(√n)` RAM steps. -/
theorem randomGeneratorsFSProg_spec {n : ℕ} [NeZero n] {op : Fin n → Fin n → Fin n}
    (inst : CommGroup (Fin n)) (hop : ∀ x y, inst.mul x y = op x y) :
    let C := (randomGeneratorsFSProg n).compileFS n RAMState.empty
    ProbOracleComp.IsQueryBounded C (fsGenQueryBound n) ∧
    (∀ res ∈ C.support, res.2.1 ≤ fsGenStepBound n ∧ res.2.2 ≤ fsGenQueryBound n) ∧
    (11 / 12 : ENNReal) ≤
      (fsEval C op).toOuterMeasure
        {res | IsFullGenPSInv (fsOnGroupRandOracle inst hop).toDetHandleOracle res.1 ()} := by
  dsimp only
  refine ⟨randomGeneratorsFSProg_isQueryBounded n RAMState.empty,
    fun res hres => ⟨(randomGeneratorsFSProg_support_bounds n RAMState.empty hres).2.2.1,
      (randomGeneratorsFSProg_support_bounds n RAMState.empty hres).2.2.2⟩, ?_⟩
  rw [RAMStmt.fsEval_compileFS_eq_runRandH op (randomGeneratorsFSProg_isRandFree n),
    ← runRandH_fsOnGroup_eq inst hop (randomGeneratorsFSProg_isRandFree n),
    PMF.toOuterMeasure_map_apply]
  have hInitPure : (randomGeneratorsFSInit n).IsPure :=
    ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩
  rcases hs1_eq : (randomGeneratorsFSInit n).execPure RAMState.empty with ⟨s1_st, s1_c⟩
  set B := Nat.sqrt n + 1
  set bitsB := Nat.log 2 B + 1
  set bits2 := 2 * bitsB
  have hInit : s1_st.regs regPSB = B ∧ s1_st.regs regBitsB = bitsB ∧
      s1_st.regs regB2 = B * B ∧ s1_st.regs regBitsB2 = bits2 ∧
      s1_st.regs regStageLim = bits2 ∧ s1_st.regs regSamples = bits2 + 8 := by
    have hst : s1_st = ((randomGeneratorsFSInit n).execPure RAMState.empty).1 := by
      rw [hs1_eq]
    rw [hst]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      simp [randomGeneratorsFSInit_eq, ramSeq_cons_cons, ramSeq_singleton, B, bitsB, bits2]
  have hRunEq : (randomGeneratorsFSProg n).runRandH
      (fsOnGroupRandOracle inst hop) RAMState.empty () =
      (genBSGSPhaseProg.runRandH (fsOnGroupRandOracle inst hop) s1_st ()).map
        fun r => (r.1, r.2.1, s1_c + r.2.2.1, 0 + r.2.2.2) := by
    simp only [randomGeneratorsFSProg_eq, ramSeq_cons_cons, ramSeq_singleton, runRandH_seq,
      RAMStmt.runRandH_of_isDetFS _ hInitPure.isDetFS, RAMStmt.execDetH_pure _ hInitPure, hs1_eq,
      PMF.pure_bind, PMF.map]
    congr 1
  rw [hRunEq, PMF.toOuterMeasure_map_apply]
  have hCard : Fintype.card (OnGroup inst) ≤ s1_st.regs regB2 := by
    rw [hInit.2.2.1, Fintype.card_congr (onGroupEquiv inst), Fintype.card_fin]
    exact le_of_lt (Nat.lt_succ_sqrt n)
  have hSpec := genBSGSPhaseProg_prob_spec (fsOnGroupRandOracle inst hop) s1_st ()
    (by rw [hInit.1]; omega)
    (by rw [hInit.1, hInit.2.1]; exact Nat.lt_pow_succ_log_self (by omega) B)
    (by rw [hInit.2.2.1, hInit.1])
    (by
      rw [hInit.2.2.1, hInit.2.2.2.1, show 2 ^ bits2 = 2 ^ bitsB * 2 ^ bitsB by
        dsimp only [bits2]; rw [two_mul, pow_add]]
      exact Nat.mul_lt_mul'' (Nat.lt_pow_succ_log_self (by omega) B)
        (Nat.lt_pow_succ_log_self (by omega) B))
    (by rw [hInit.2.2.2.1]; omega)
  rw [hInit.2.2.2.2.1, hInit.2.2.2.2.2] at hSpec
  have hErrLe : (bits2 : ENNReal) / (2 : ENNReal) ^ (bits2 + 8) ≤ (1 / 12 : ENNReal) := by
    have hpow : (bits2 : ENNReal) ≤ (2 : ENNReal) ^ bits2 := by
      exact_mod_cast le_of_lt (Nat.lt_two_pow_self (n := bits2))
    have hne0 : (2 : ENNReal) ^ bits2 ≠ 0 := by positivity
    have htop : (2 : ENNReal) ^ bits2 ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
    calc (bits2 : ENNReal) / (2 : ENNReal) ^ (bits2 + 8)
        ≤ (2 : ENNReal) ^ bits2 / ((2 : ENNReal) ^ bits2 * (2 : ENNReal) ^ 8) := by
          rw [pow_add]; gcongr
      _ = 1 / (2 : ENNReal) ^ 8 := by
          rw [div_eq_mul_inv, ENNReal.mul_inv (Or.inl hne0) (Or.inl htop), ← mul_assoc,
            ENNReal.mul_inv_cancel hne0 htop, one_mul, div_eq_mul_inv, one_mul]
      _ ≤ 1 / 12 := by
          have : (12 : ENNReal) ≤ (2 : ENNReal) ^ 8 := by norm_num
          gcongr
  let P := genBSGSPhaseProg.runRandH (fsOnGroupRandOracle inst hop) s1_st ()
  let S : Set (RAMState × Unit × ℕ × ℕ) :=
    {r | IsFullGenPSInv (fsOnGroupRandOracle inst hop).toDetHandleOracle r.1 ()}
  have hFailLe : P.toOuterMeasure Sᶜ ≤ (1 / 12 : ENNReal) := by
    refine (MeasureTheory.measure_mono (μ := P.toOuterMeasure) fun r hr => ?_).trans
      (hSpec.trans hErrLe)
    intro ⟨_, _, _, hCmp⟩
    have hF := hCmp hCard (by rw [hInit.2.2.2.1])
    exact hr (by simpa [S] using hF)
  have hCompl := Cslib.Probability.PMF.toOuterMeasure_add_compl_ennreal P S
  have h11 : (11 / 12 : ENNReal) + (1 / 12 : ENNReal) = 1 := by
    rw [← ENNReal.add_div, show (11 : ENNReal) + 1 = 12 by norm_num,
      ENNReal.div_self (by norm_num) (by norm_num)]
  have hle : (11 / 12 : ENNReal) + (1 / 12 : ENNReal) ≤ P.toOuterMeasure S + (1 / 12 : ENNReal) :=
    calc (11 / 12 : ENNReal) + (1 / 12 : ENNReal) = 1 := h11
      _ = _ := hCompl.symm
      _ ≤ _ := add_le_add_right hFailLe _
  exact (ENNReal.add_le_add_iff_right (by simp : (1 / 12 : ENNReal) ≠ ⊤)).mp hle

end Papers.arxiv_2606_23162
