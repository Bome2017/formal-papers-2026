module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rosemary U. Adejoh, Andreas Jakoby, Sneha
   Mohanty, Christian Schindelhauer, "The 2D Ray Tracing Problem using ABCD Lenses and Mirrors
   is Turing Complete", arXiv:2606.24218, https://arxiv.org/abs/2606.24218. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_24218.FlowchartSimulation
public import Papers.arxiv_2606_24218.MinskyToRTM
public import Papers.arxiv_2606_24218.RayTracing2D
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Theorems: Turing Completeness and Undecidability of 2D ABCD Ray Tracing

This module combines:
- the Minsky-machine-to-alternating-quadruple-RTM reduction (`MinskyToRTM.lean`),
- the reversible flowchart simulation of Section 5 (`FlowchartSimulation.lean`), and
- the collision-free `g = 8` optical grid embedding of Section 6.2 (`RayTracing2D.lean`),

to establish Theorem `\ref{th:main-thm_rt}` (`04-TuringCompleteSystem.tex:93-95`,
`062-LensScape.tex:80-83`) and unconditional undecidability (`¬ ComputablePred`) of both the
2-variable linear reversible flowchart halting problem and the 2D ABCD thin-lens + plane-mirror
ray tracing problem, solely under standard Lean axioms.
-/

namespace Papers.arxiv_2606_24218

public section

/-- Uniform coordinate scaling `(y, θ) ↦ (ε * y, ε * θ)` (`062-LensScape.tex:62-66`). -/
@[expose] def scalePair (ε : ℚ) (p : ℚ × ℚ) : ℚ × ℚ :=
  (ε * p.1, ε * p.2)

private lemma redOp_applyScaled_scalePair (ε : ℚ) (op : RedOp) (p : ℚ × ℚ) :
    op.applyScaled ε (scalePair ε p) = scalePair ε (op.applyScaled 1 p) := by
  cases op <;> rcases p with ⟨y, θ⟩ <;> ext <;> simp [scalePair] <;> ring

private lemma decide_lt_scalePair {ε : ℚ} (hε : 0 < ε) (p : ℚ × ℚ) :
    decide ((scalePair ε p).1 < ε) = decide (p.1 < 1) := by
  dsimp [scalePair]
  have hiff : ε * p.1 < ε ↔ p.1 < 1 := by
    constructor
    · intro h
      have h' : ε * p.1 < ε * 1 := by simpa using h
      exact lt_of_mul_lt_mul_left h' (le_of_lt hε)
    · intro h
      have h' : ε * p.1 < ε * 1 := mul_lt_mul_of_pos_left h hε
      simpa using h'
  by_cases h : p.1 < 1
  · simp [h, hiff.mpr h]
  · simp [h, mt hiff.mp h]

private lemma revFlowchart_step_scalePair {V : Type*} (F : Red2LRFC V) {ε : ℚ} (hε : 0 < ε)
    (cfg : FlowConfig F) :
    F.step (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) (cfg.1, scalePair ε cfg.2) =
      (F.step (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) cfg).map
        (fun c => (c.1, scalePair ε c.2)) := by
  rcases cfg with ⟨⟨v, inp⟩, p⟩
  cases hk : F.kind v with
  | start =>
    have hempty : Empty := cast (by rw [hk]; rfl) inp
    exact Empty.elim hempty
  | halt =>
    have h1 : (⟨v, inp⟩ : FlowInPort F.kind) = F.haltInPort := by
      have hv : v = F.halt := F.unique_halt v hk
      subst hv
      rw [RevFlowchart.haltInPort_eq]
      congr 1
      have : ∀ (k : FlowNodeKind RedOp Unit) (_ : k = .halt) (a b : k.InIdx), a = b := by
        rintro k rfl ⟨⟩ ⟨⟩; rfl
      exact this (F.kind F.halt) F.kind_halt _ _
    rw [h1, RevFlowchart.step_halt, RevFlowchart.step_halt]
    rfl
  | step op =>
    rw [RevFlowchart.step_step F _ _ v op hk inp, RevFlowchart.step_step F _ _ v op hk inp]
    simp [redOp_applyScaled_scalePair]
  | test cond =>
    rw [RevFlowchart.step_test F _ _ v cond hk inp, RevFlowchart.step_test F _ _ v cond hk inp]
    simp [decide_lt_scalePair hε]
  | assert cond =>
    have haux : ∀ (k : FlowNodeKind RedOp Unit) (h : k = .assert cond) (i : k.InIdx),
        i = cast (by rw [h]; rfl) (cast (by rw [h]; rfl) i : Bool) := by
      rintro k rfl b; rfl
    have hinp := haux (F.kind v) hk inp
    set b : Bool := cast (by rw [hk]; rfl) inp
    rw [hinp, RevFlowchart.step_assert F _ _ v cond hk b,
      RevFlowchart.step_assert F _ _ v cond hk b]
    rw [decide_lt_scalePair hε]
    by_cases hb : decide (p.1 < 1) = b <;> simp [hb]

/-- Step-by-step scaling equivariance of `Red2LRFC.evalSteps` (`062-LensScape.tex:62-67`). -/
theorem evalSteps_scalePair {V : Type*} (F : Red2LRFC V) {ε : ℚ} (hε : 0 < ε)
    (n : ℕ) (p₀ : ℚ × ℚ) :
    F.evalSteps (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) n
        (F.initConfig (scalePair ε p₀)) =
      (F.evalSteps (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) n
        (F.initConfig p₀)).map (fun c => (c.1, scalePair ε c.2)) := by
  induction n with
  | zero =>
    simp [RevFlowchart.initConfig_eq]
  | succ k ih =>
    rw [RevFlowchart.evalSteps_succ, RevFlowchart.evalSteps_succ, ih]
    cases h : F.evalSteps (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) k
        (F.initConfig p₀) with
    | none => rfl
    | some cfg =>
      simp [Option.bind_some, revFlowchart_step_scalePair F hε cfg]

/-- Every `ε`-scaled execution of `simRed2LRFC M` starting from `scalePair ε (encodeTape T₀)`
satisfies `RaySafe` (never hits a half-mirror boundary `y = ε`) and keeps both coordinates within
`(-2ε, 2ε)`. -/
theorem simRed2LRFC_raySafe_and_bounds {Q : Type*} [DecidableEq Q] (M : QuadRTM Q)
    (h_start : ∀ r ∈ M.rules, r.dst ≠ M.q0) {ε : ℚ} (hε : 0 < ε) (T₀ : Turing.Tape RTMSymbol) :
    RaySafe ε (simRed2LRFC M) (scalePair ε (encodeTape T₀)) ∧
    (∀ n cfg,
      (simRed2LRFC M).evalSteps (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) n
        ((simRed2LRFC M).initConfig (scalePair ε (encodeTape T₀))) = some cfg →
      -2 * ε < cfg.2.1 ∧ cfg.2.1 < 2 * ε ∧ -2 * ε < cfg.2.2 ∧ cfg.2.2 < 2 * ε) := by
  have hbase : ∀ n cfg,
      (simRed2LRFC M).evalSteps (RedOp.applyScaled ε) (fun _ p => decide (p.1 < ε)) n
        ((simRed2LRFC M).initConfig (scalePair ε (encodeTape T₀))) = some cfg →
      ∃ c, (simRed2LRFC M).evalSteps (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) n
        ((simRed2LRFC M).initConfig (encodeTape T₀)) = some c ∧
        cfg = (c.1, scalePair ε c.2) := by
    intro n cfg hcfg
    rw [evalSteps_scalePair (simRed2LRFC M) hε] at hcfg
    cases h : (simRed2LRFC M).evalSteps (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) n
        ((simRed2LRFC M).initConfig (encodeTape T₀)) with
    | none => simp [h] at hcfg
    | some c =>
      simp only [h, Option.map_some, Option.some.injEq] at hcfg
      exact ⟨c, rfl, hcfg.symm⟩
  constructor
  · intro n cfg hcfg
    rcases hbase n cfg hcfg with ⟨c, hc, rfl⟩
    have hb := simRed2LRFC_reachable_bounds M h_start T₀ n c hc
    have hne1 : c.2.1 ≠ 1 := by simpa using hb.2.2.2.2.1 1
    dsimp [scalePair]
    intro heq
    apply hne1
    have hmul : ε * c.2.1 = ε * 1 := by simpa using heq
    exact mul_left_cancel₀ (ne_of_gt hε) hmul
  · intro n cfg hcfg
    rcases hbase n cfg hcfg with ⟨c, hc, rfl⟩
    have hb := simRed2LRFC_reachable_bounds M h_start T₀ n c hc
    dsimp [scalePair]
    refine ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- The finite 2D ABCD thin-lens and 45-degree plane-mirror ray tracing system on a `g = 8` grid
simulating an alternating quadruple reversible Turing machine `M` at rational scale `ε > 0`
(`062-LensScape.tex:80-83`). -/
noncomputable def simRaySystem2D {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : QuadRTM Q) (ε : ℚ) : GridRaySystem2D :=
  embedRed2LRFC (simRed2LRFC M) ε

/-- Theorem 2 (`th:main-thm_rt`, `04-TuringCompleteSystem.tex:93-95`, `062-LensScape.tex:80-83`):
for every finite alternating quadruple-form reversible Turing machine `M` (with non-reentrant
initial state `q₀`) and every rational scale `ε > 0` (e.g., `ε = 1/100`), the explicit finite
2D optical system `simRaySystem2D M ε` built from unit-focal thin lenses (`T_1`) and 45-degree
plane mirrors simulates `M` faithfully:
- the ray reaches the finishing line with exiting state `ε · encodeTape T₁` if and only if
  `M` halts from `T₀` with final tape `T₁`;
- the ray reaches the finishing line if and only if `M` halts from `T₀`. -/
theorem theorem_2d_ray_tracing_simulates_rtm {Q : Type*} [Fintype Q] [DecidableEq Q]
    (M : QuadRTM Q) (h_start : ∀ r ∈ M.rules, r.dst ≠ M.q0) {ε : ℚ} (hε : 0 < ε) :
    (∀ T₀ T₁ : Turing.Tape RTMSymbol,
      (simRaySystem2D M ε).ReachesFinishWith
        (ε * (encodeTape T₀).1) (ε * (encodeTape T₀).2)
        (ε * (encodeTape T₁).1) (ε * (encodeTape T₁).2) ↔ M.HaltsWith T₀ T₁) ∧
    (∀ T₀ : Turing.Tape RTMSymbol,
      (simRaySystem2D M ε).ReachesFinish
        (ε * (encodeTape T₀).1) (ε * (encodeTape T₀).2) ↔ M.Halts T₀) := by
  constructor
  · intro T₀ T₁
    have hsafe : RaySafe ε (simRed2LRFC M) (scalePair ε (encodeTape T₀)) :=
      (simRed2LRFC_raySafe_and_bounds M h_start hε T₀).1
    dsimp [simRaySystem2D]
    have h1 := embedRed2LRFC_reachesFinishWith_iff (simRed2LRFC M) ε
      (scalePair ε (encodeTape T₀)) hsafe (scalePair ε (encodeTape T₁))
    have h2 : RevFlowchart.HaltsWith (simRed2LRFC M) (RedOp.applyScaled ε)
        (fun _ p => decide (p.1 < ε))
        (scalePair ε (encodeTape T₀)) (scalePair ε (encodeTape T₁)) ↔
        (simRed2LRFC M).HaltsWithScaled ε
          (scalePair ε (encodeTape T₀)) (scalePair ε (encodeTape T₁)) :=
      (Red2LRFC.haltsWithScaled_iff ε (simRed2LRFC M) _ _).symm
    have h3 := Red2LRFC.haltsWithScaled_mul_iff (simRed2LRFC M) hε
      (encodeTape T₀) (encodeTape T₁)
    have h4 := simRed2LRFC_haltsWith_iff M h_start T₀ T₁
    exact h1.trans (h2.trans (h3.trans h4))
  · intro T₀
    have hsafe : RaySafe ε (simRed2LRFC M) (scalePair ε (encodeTape T₀)) :=
      (simRed2LRFC_raySafe_and_bounds M h_start hε T₀).1
    dsimp [simRaySystem2D]
    have h1 := embedRed2LRFC_reachesFinish_iff (simRed2LRFC M) ε
      (scalePair ε (encodeTape T₀)) hsafe
    dsimp [scalePair] at h1
    rw [h1]
    constructor
    · rintro ⟨p₁, hp₁⟩
      rw [RevFlowchart.haltsWith_iff] at hp₁
      rcases hp₁ with ⟨n, hn⟩
      have hsc := evalSteps_scalePair (simRed2LRFC M) hε n (encodeTape T₀)
      dsimp [scalePair] at hsc
      rw [hsc] at hn
      cases h : (simRed2LRFC M).evalSteps (RedOp.applyScaled 1) (fun _ p => decide (p.1 < 1)) n
          ((simRed2LRFC M).initConfig (encodeTape T₀)) with
      | none => simp [h] at hn
      | some c =>
        simp only [h, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hn
        have hc1 : c.1 = (simRed2LRFC M).haltInPort := hn.1
        have hHalt : (simRed2LRFC M).Halts (RedOp.applyScaled 1)
            (fun _ p => decide (p.1 < 1)) (encodeTape T₀) := by
          rw [RevFlowchart.halts_iff]
          refine ⟨c.2, (RevFlowchart.haltsWith_iff ..).mpr ⟨n, ?_⟩⟩
          rw [h, ← hc1]
        exact (simRed2LRFC_halts_iff M h_start T₀).mp hHalt
    · intro hM
      rcases (QuadRTM.halts_iff M T₀).mp hM with ⟨T₁, hT₁⟩
      have hsc : (simRed2LRFC M).HaltsWithScaled ε
          (scalePair ε (encodeTape T₀)) (scalePair ε (encodeTape T₁)) :=
        (Red2LRFC.haltsWithScaled_mul_iff (simRed2LRFC M) hε _ _).mpr
          ((simRed2LRFC_haltsWith_iff M h_start T₀ T₁).mpr hT₁)
      exact ⟨scalePair ε (encodeTape T₁), (Red2LRFC.haltsWithScaled_iff ..).mp hsc⟩

/-- Classical Turing completeness of 2D ABCD ray tracing: every 2-register Minsky machine
`M : Minsky.Machine (Fin q)` starting in state `s₀` is simulated by an explicit finite 2D ABCD
thin-lens (`T_1`) and 45-degree plane-mirror optical system at any scale `ε > 0`. -/
theorem theorem_2d_ray_tracing_simulates_minsky {q : ℕ} (M : Minsky.Machine (Fin q))
    (s₀ : Fin q) {ε : ℚ} (hε : 0 < ε) :
    ∃ S : GridRaySystem2D, ∀ r₁ r₂ : ℕ,
      S.ReachesFinish
        (ε * (encodeTape (encodeMinskyRegs r₁ r₂)).1)
        (ε * (encodeTape (encodeMinskyRegs r₁ r₂)).2) ↔
        M.Halts ⟨s₀, r₁, r₂⟩ := by
  refine ⟨simRaySystem2D (simMinskyRTM M s₀) ε, fun r₁ r₂ => ?_⟩
  exact ((theorem_2d_ray_tracing_simulates_rtm (simMinskyRTM M s₀)
    (simMinskyRTM_start_no_in M s₀) hε).2 (encodeMinskyRegs r₁ r₂)).trans
    (simMinskyRTM_halts_iff M s₀ r₁ r₂)

/-- Unconditional undecidability of `Red-2-LRFC` and `2-LRFC` halting (`Theorem 1`,
`04-TuringCompleteSystem.tex:63-65`): there exists a finite `Red2LRFC` (hence `TwoLRFC`) whose
halting problem on encoded natural-number register pairs is not computable. -/
theorem theorem_2lrfc_undecidable :
    ∃ (V : Type) (_ : Fintype V) (F : Red2LRFC V),
      ¬ ComputablePred (fun p : ℕ × ℕ =>
        F.Halts (RedOp.applyScaled 1) (fun _ x => decide (x.1 < 1))
          (encodeTape (encodeMinskyRegs p.1 p.2))) ∧
      ¬ ComputablePred (fun p : ℕ × ℕ =>
        F.toTwoLRFC.Halts AffineOp2.apply LinearCond2.eval
          (encodeTape (encodeMinskyRegs p.1 p.2))) := by
  rcases exists_undecidable_quadRTM_start_no_in with ⟨Q, hFin, hDec, M, hstart, hundec⟩
  refine ⟨SimVertex Q, inferInstance, simRed2LRFC M, ?_, ?_⟩
  · intro hcomp
    apply hundec
    have heq : (fun p : ℕ × ℕ => M.Halts (encodeMinskyRegs p.1 p.2)) =
        (fun p : ℕ × ℕ => (simRed2LRFC M).Halts (RedOp.applyScaled 1)
          (fun _ x => decide (x.1 < 1)) (encodeTape (encodeMinskyRegs p.1 p.2))) := by
      funext p
      exact propext (simRed2LRFC_halts_iff M hstart (encodeMinskyRegs p.1 p.2)).symm
    rwa [heq]
  · intro hcomp
    apply hundec
    have heq : (fun p : ℕ × ℕ => M.Halts (encodeMinskyRegs p.1 p.2)) =
        (fun p : ℕ × ℕ => (simRed2LRFC M).toTwoLRFC.Halts AffineOp2.apply LinearCond2.eval
          (encodeTape (encodeMinskyRegs p.1 p.2))) := by
      funext p
      apply propext
      rw [RevFlowchart.halts_iff, ← simRed2LRFC_halts_iff M hstart (encodeMinskyRegs p.1 p.2),
        RevFlowchart.halts_iff]
      refine exists_congr fun p₁ => ?_
      have h1 : (simRed2LRFC M).toTwoLRFC.HaltsWith (encodeTape (encodeMinskyRegs p.1 p.2)) p₁ ↔
          (simRed2LRFC M).HaltsWith (encodeTape (encodeMinskyRegs p.1 p.2)) p₁ :=
        Red2LRFC.toTwoLRFC_haltsWith_iff (simRed2LRFC M) _ p₁
      rw [TwoLRFC.haltsWith_iff, Red2LRFC.haltsWith_iff, Red2LRFC.haltsWithScaled_iff] at h1
      exact h1.symm
    rwa [heq]

/-- Unconditional undecidability of the 2D ABCD ray tracing problem (`Theorem 2`,
`04-TuringCompleteSystem.tex:93-95`, `062-LensScape.tex:80-83`): for every rational scale `ε > 0`
(in particular `ε = 1/100`), there exists a finite 2D optical system `S` built solely from
unit-focal thin lenses (`T_1`) and 45-degree plane mirrors on a `g = 8` grid whose ray-tracing
finishing-line reachability problem is not computable. -/
theorem theorem_2d_ray_tracing_undecidable {ε : ℚ} (hε : 0 < ε) :
    ∃ S : GridRaySystem2D,
      ¬ ComputablePred (fun p : ℕ × ℕ =>
        S.ReachesFinish
          (ε * (encodeTape (encodeMinskyRegs p.1 p.2)).1)
          (ε * (encodeTape (encodeMinskyRegs p.1 p.2)).2)) := by
  rcases exists_undecidable_quadRTM_start_no_in with ⟨Q, hFin, hDec, M, hstart, hundec⟩
  refine ⟨simRaySystem2D M ε, ?_⟩
  intro hcomp
  apply hundec
  have heq : (fun p : ℕ × ℕ => M.Halts (encodeMinskyRegs p.1 p.2)) =
      (fun p : ℕ × ℕ => (simRaySystem2D M ε).ReachesFinish
        (ε * (encodeTape (encodeMinskyRegs p.1 p.2)).1)
        (ε * (encodeTape (encodeMinskyRegs p.1 p.2)).2)) := by
    funext p
    exact propext ((theorem_2d_ray_tracing_simulates_rtm M hstart hε).2
      (encodeMinskyRegs p.1 p.2)).symm
  rwa [heq]

/-- Unconditional non-degenerate witness for `theorem_2d_ray_tracing_simulates_rtm` at scale
`ε = 1/100` (`062-LensScape.tex:62`) on the 4-state `witnessRTM`: the ray launched at
`(1/150, 1/150)` reaches the finishing line with exiting state `(1/150, 1/240)`. -/
theorem ray_tracing_witnessRTM_reaches_finish :
    (simRaySystem2D witnessRTM (1 / 100)).ReachesFinishWith
      (1 / 150) (1 / 150) (1 / 150) (1 / 240) := by
  have hth := (theorem_2d_ray_tracing_simulates_rtm witnessRTM witnessRTM_start_no_in
    (by norm_num : (0 : ℚ) < 1 / 100)).1 default
    ((default : Turing.Tape RTMSymbol).write .one |>.move .right)
  have hhead : (default : Turing.Tape RTMSymbol).head = .blank := rfl
  have h1 : (1 / 100 : ℚ) * (encodeTape (default : Turing.Tape RTMSymbol)).1 = 1 / 150 := by
    rw [encodeTape_default]; norm_num
  have h2 : (1 / 100 : ℚ) * (encodeTape (default : Turing.Tape RTMSymbol)).2 = 1 / 150 := by
    rw [encodeTape_default]; norm_num
  have h3 : (1 / 100 : ℚ) *
      (encodeTape ((default : Turing.Tape RTMSymbol).write .one |>.move .right)).1 = 1 / 150 := by
    rw [encodeTape_move_right, encodeTape_write, encodeTape_default, hhead]
    norm_num [Turing.Tape.write]
  have h4 : (1 / 100 : ℚ) *
      (encodeTape ((default : Turing.Tape RTMSymbol).write .one |>.move .right)).2 = 1 / 240 := by
    rw [encodeTape_move_right, encodeTape_write, encodeTape_default, hhead]
    norm_num [Turing.Tape.write]
  have hres := hth.mpr witnessRTM_haltsWith
  simpa only [h1, h2, h3, h4] using hres

end

end Papers.arxiv_2606_24218
