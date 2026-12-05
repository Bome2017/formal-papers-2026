module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramses Fernandez-Valencia, "Withdrawability
   in Fiat-Shamir with aborts constructions", arXiv:2607.05831,
   https://arxiv.org/abs/2607.05831. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_05831.Defs
public import CslibFrontier.Languages.Probabilistic.Vector

import CslibFrontier.Crypto.Game.CloseTo
import CslibFrontier.Languages.Probabilistic.Oracle.InterpNorm
import CslibFrontier.Languages.Probabilistic.Oracle.Simulation
import CslibFrontier.Languages.Probabilistic.RandomOracle.Programming
import CslibFrontier.Languages.Probabilistic.Simulation.CloseTo
import CslibFrontier.Languages.Probabilistic.UntilBad.Flag
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Witness-Free Simulatability and Insider-Corruption Unforgeability (Section 3.1)

This module proves Lemma 1 (`lem:zk`) and Theorem 2 (`thm:unforge`) of Section 3.1 of
*Withdrawability in Fiat–Shamir with aborts constructions* (`arXiv:2607.05831`) under standard
Lean axioms.

## Main definitions

* `Papers.arxiv_2607_05831.orRealTranscript`,
  `Papers.arxiv_2607_05831.orRealTranscriptSwap`,
  `Papers.arxiv_2607_05831.orSimTranscript`: two-clause OR-proof transcript distributions.
* `Papers.arxiv_2607_05831.unforgeReduction`: explicit EUF-CMA reduction adversary `B` against
  the underlying signature scheme `DS` (Theorem 2, L497–503).

## Main results

* `Papers.arxiv_2607_05831.witness_free_sim_closeTo`,
  `Papers.arxiv_2607_05831.witness_free_sim_closeTo_swap`: Lemma 1 (`lem:zk`).
* `Papers.arxiv_2607_05831.closeTo_runWith_of_step`: approximate stateful simulation for
  `ProbOracleComp.runWith`.
* `Papers.arxiv_2607_05831.unforgeReduction_signQueries_le`: `unforgeReduction` makes at most
  `qC` signing queries to `DS`.
* `Papers.arxiv_2607_05831.publicCore_eufCmaIc_le`: Theorem 2 (`thm:unforge`), proving
  `Adv^{EUF-CMA-ic}_{WS}(A) ≤ Adv^{EUF-CMA}_{DS}(B) + qW * ε_zk + qW * (qHM + qW) / 2^α`.
-/

public section

namespace Papers.arxiv_2607_05831

open Cslib Cslib.Crypto Cslib.Probability Cslib.RandomOracle
open scoped NNReal ENNReal

/-! ### Lemma 1 (`lem:zk`, L464–471): Witness-free simulatability / naHVZK -/

section Lemma1

variable {M : ℕ} [NeZero M] {Chal Z Comm : Type} [Fintype Chal] [Nonempty Chal]

/-- Real OR-proof fresh-challenge transcript when party 0 (the signer `s`) executes its branch
for real and simulates party 1 (the verifier `v`): samples `(c_v, z_v, w_v) ← simV`, fresh
uniform `g ← ZMod M`, sets `c_s = ι(g - ι⁻¹(c_v))`, and draws `(z_s, w_s) ← realS c_s`
(Algorithm 9, Lemma 1 `lem:zk`). -/
noncomputable def orRealTranscript (ι : ZMod M ≃ Chal)
    (simV : PMF (Chal × Z × Comm)) (realS : Chal → PMF (Z × Comm)) :
    PMF (CoreTranscript (Chal × Chal × Z × Z) Comm (ZMod M)) :=
  simV.bind fun v =>
  (PMF.uniformOfFintype (ZMod M)).bind fun g =>
    (realS (ι (g - ι.symm v.1))).map fun s =>
      ⟨(ι (g - ι.symm v.1), v.1, s.1, v.2.1), s.2, v.2.2, g⟩

/-- Real OR-proof fresh-challenge transcript when party 1 (the verifier `v`) executes its branch
for real and simulates party 0 (the signer `s`) (Remark `rem:sym`, Theorem 3 proof). -/
noncomputable def orRealTranscriptSwap (ι : ZMod M ≃ Chal)
    (simS : PMF (Chal × Z × Comm)) (realV : Chal → PMF (Z × Comm)) :
    PMF (CoreTranscript (Chal × Chal × Z × Z) Comm (ZMod M)) :=
  simS.bind fun s =>
  (PMF.uniformOfFintype (ZMod M)).bind fun g =>
    (realV (ι (g - ι.symm s.1))).map fun v =>
      ⟨(s.1, ι (g - ι.symm s.1), s.2.1, v.1), s.2.2, v.2, g⟩

/-- Witness-free OR-proof simulator `Sim(μ, π)` (Lemma 1, `lem:zk`): independently draws
`(c_s, z_s, w_s)` from `simS` (uniform `c_s` + simulated signer branch) and `(c_v, z_v, w_v)`
from `simV`, setting `g = ι⁻¹(c_s) + ι⁻¹(c_v) mod M`. -/
noncomputable def orSimTranscript (ι : ZMod M ≃ Chal)
    (simS : Chal → PMF (Z × Comm)) (simV : PMF (Chal × Z × Comm)) :
    PMF (CoreTranscript (Chal × Chal × Z × Z) Comm (ZMod M)) :=
  simV.bind fun v =>
  (PMF.uniformOfFintype Chal).bind fun c_s =>
    (simS c_s).map fun s =>
      ⟨(c_s, v.1, s.1, v.2.1), s.2, v.2.2, ι.symm c_s + ι.symm v.1⟩

/-- **Lemma 1 (`lem:zk`, L464–471)**: if the real signer branch `(c_s, realS c_s)` is within
statistical distance `ε_zk` of the simulated branch `(c_s, simS c_s)` under a uniform challenge
`c_s ← Chal`, then the fresh-point real OR-proof transcript `orRealTranscript` is within
statistical distance `ε_zk` of the witness-free simulator `orSimTranscript`. -/
theorem witness_free_sim_closeTo (ι : ZMod M ≃ Chal)
    (simV : PMF (Chal × Z × Comm))
    (realS simS : Chal → PMF (Z × Comm)) {ε_zk : ℝ≥0∞}
    (hnaHVZK : CloseTo
      ((PMF.uniformOfFintype Chal).bind fun c_s => (realS c_s).map (c_s, ·))
      ((PMF.uniformOfFintype Chal).bind fun c_s => (simS c_s).map (c_s, ·)) ε_zk) :
    CloseTo (orRealTranscript ι simV realS) (orSimTranscript ι simS simV) ε_zk := by
  unfold orRealTranscript orSimTranscript
  refine CloseTo.bind_right simV fun v _ => ?_
  let e : ZMod M ≃ Chal := (Equiv.subRight (ι.symm v.1)).trans ι
  have hreal :
      ((PMF.uniformOfFintype (ZMod M)).bind fun g =>
        (realS (ι (g - ι.symm v.1))).map fun s =>
          (⟨(ι (g - ι.symm v.1), v.1, s.1, v.2.1), s.2, v.2.2, g⟩ :
            CoreTranscript (Chal × Chal × Z × Z) Comm (ZMod M))) =
      ((PMF.uniformOfFintype Chal).bind fun c_s => (realS c_s).map (c_s, ·)).map
        fun cs => ⟨(cs.1, v.1, cs.2.1, v.2.1), cs.2.2, v.2.2, ι.symm cs.1 + ι.symm v.1⟩ := by
    rw [PMF.map_bind]
    refine PMF.uniformOfFintype_bind_bijective e.bijective fun g => ?_
    simp only [PMF.map_comp, Function.comp_def, e, Equiv.trans_apply, Equiv.subRight_apply,
      Equiv.symm_apply_apply, sub_add_cancel]
  have hsim :
      ((PMF.uniformOfFintype Chal).bind fun c_s =>
        (simS c_s).map fun s =>
          (⟨(c_s, v.1, s.1, v.2.1), s.2, v.2.2, ι.symm c_s + ι.symm v.1⟩ :
            CoreTranscript (Chal × Chal × Z × Z) Comm (ZMod M))) =
      ((PMF.uniformOfFintype Chal).bind fun c_s => (simS c_s).map (c_s, ·)).map
        fun cs => ⟨(cs.1, v.1, cs.2.1, v.2.1), cs.2.2, v.2.2, ι.symm cs.1 + ι.symm v.1⟩ := by
    rw [PMF.map_bind]
    congr 1 with c_s
    simp [PMF.map_comp, Function.comp_def]
  rw [hreal, hsim]
  exact hnaHVZK.map _

/-- Symmetric form of Lemma 1 (`lem:zk`, Remark `rem:sym`, Theorem 3 proof): when party 1
(the verifier) executes its branch for real and simulates party 0 from `simS`, the transcript
is within `ε_zk` of the exact same witness-free simulator `orSimTranscript`. -/
theorem witness_free_sim_closeTo_swap (ι : ZMod M ≃ Chal)
    (simS realV simV : Chal → PMF (Z × Comm)) {ε_zk : ℝ≥0∞}
    (hnaHVZK : CloseTo
      ((PMF.uniformOfFintype Chal).bind fun c_v => (realV c_v).map (c_v, ·))
      ((PMF.uniformOfFintype Chal).bind fun c_v => (simV c_v).map (c_v, ·)) ε_zk) :
    CloseTo
      (orRealTranscriptSwap ι
        ((PMF.uniformOfFintype Chal).bind fun c_s => (simS c_s).map fun s => (c_s, s.1, s.2))
        realV)
      (orSimTranscript ι simS
        ((PMF.uniformOfFintype Chal).bind fun c_v => (simV c_v).map fun v => (c_v, v.1, v.2)))
      ε_zk := by
  unfold orRealTranscriptSwap orSimTranscript
  have hcomm :
      (((PMF.uniformOfFintype Chal).bind fun c_v =>
          (simV c_v).map fun v => (c_v, v.1, v.2)).bind fun v =>
        (PMF.uniformOfFintype Chal).bind fun c_s =>
          (simS c_s).map fun s =>
            (⟨(c_s, v.1, s.1, v.2.1), s.2, v.2.2, ι.symm c_s + ι.symm v.1⟩ :
              CoreTranscript (Chal × Chal × Z × Z) Comm (ZMod M))) =
      (((PMF.uniformOfFintype Chal).bind fun c_s =>
          (simS c_s).map fun s => (c_s, s.1, s.2)).bind fun s =>
        (PMF.uniformOfFintype Chal).bind fun c_v =>
          (simV c_v).map fun v =>
            ⟨(s.1, c_v, s.2.1, v.1), s.2.2, v.2, ι.symm s.1 + ι.symm c_v⟩) := by
    simp only [PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind]
    have h1 : ∀ c_v : Chal,
        ((simV c_v).bind fun v =>
          (PMF.uniformOfFintype Chal).bind fun c_s =>
            (simS c_s).bind fun s =>
              PMF.pure (⟨(c_s, c_v, s.1, v.1), s.2, v.2, ι.symm c_s + ι.symm c_v⟩ :
                CoreTranscript (Chal × Chal × Z × Z) Comm (ZMod M))) =
        ((PMF.uniformOfFintype Chal).bind fun c_s =>
          (simS c_s).bind fun s =>
            (simV c_v).bind fun v =>
              PMF.pure ⟨(c_s, c_v, s.1, v.1), s.2, v.2, ι.symm c_s + ι.symm c_v⟩) := by
      intro c_v
      rw [PMF.bind_comm]
      congr 1 with c_s
      rw [PMF.bind_comm]
    simp_rw [h1]
    rw [PMF.bind_comm]
    congr 1 with c_s
    rw [PMF.bind_comm]
  rw [hcomm]
  refine CloseTo.bind_right _ fun s _ => ?_
  let e : ZMod M ≃ Chal := (Equiv.subRight (ι.symm s.1)).trans ι
  have hreal :
      ((PMF.uniformOfFintype (ZMod M)).bind fun g =>
        (realV (ι (g - ι.symm s.1))).map fun v =>
          (⟨(s.1, ι (g - ι.symm s.1), s.2.1, v.1), s.2.2, v.2, g⟩ :
            CoreTranscript (Chal × Chal × Z × Z) Comm (ZMod M))) =
      ((PMF.uniformOfFintype Chal).bind fun c_v => (realV c_v).map (c_v, ·)).map
        fun cv => ⟨(s.1, cv.1, s.2.1, cv.2.1), s.2.2, cv.2.2, ι.symm s.1 + ι.symm cv.1⟩ := by
    rw [PMF.map_bind]
    refine PMF.uniformOfFintype_bind_bijective e.bijective fun g => ?_
    simp only [PMF.map_comp, Function.comp_def, e, Equiv.trans_apply, Equiv.subRight_apply,
      Equiv.symm_apply_apply]
    congr 1
    funext v
    congr 1
    ring
  have hsim :
      ((PMF.uniformOfFintype Chal).bind fun c_v =>
        (simV c_v).map fun v =>
          (⟨(s.1, c_v, s.2.1, v.1), s.2.2, v.2, ι.symm s.1 + ι.symm c_v⟩ :
            CoreTranscript (Chal × Chal × Z × Z) Comm (ZMod M))) =
      ((PMF.uniformOfFintype Chal).bind fun c_v => (simV c_v).map (c_v, ·)).map
        fun cv => ⟨(s.1, cv.1, s.2.1, cv.2.1), s.2.2, cv.2.2, ι.symm s.1 + ι.symm cv.1⟩ := by
    rw [PMF.map_bind]
    congr 1 with c_v
    simp [PMF.map_comp, Function.comp_def]
  rw [hreal, hsim]
  exact hnaHVZK.map _

end Lemma1

/-! ### Reusable `ProbOracleComp` `CloseTo` simulation and arithmetic helpers -/

/-- Approximate stateful oracle simulation lifted to `ProbOracleComp.runWith`:
if each external query `q` of `h₁` is within `CloseTo` distance `cost q * ε` of `h₂`, then
running any cost-bounded `ProbOracleComp` program produces joint `(result, state)` distributions
within `d * ε`. -/
theorem closeTo_runWith_of_step {Query State α : Type} {spec : Query → Type}
    (cost : Query → ℕ)
    (h₁ h₂ : (q : Query) → StateT State PMF (spec q)) (ε : ℝ≥0∞)
    (hstep : ∀ q s, CloseTo (h₁ q s) (h₂ q s) (cost q * ε))
    (prog : ProbOracleComp spec α) {d : ℕ}
    (hd : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) prog d) (s : State) :
    CloseTo (ProbOracleComp.runWith h₁ prog s) (ProbOracleComp.runWith h₂ prog s) (d * ε) := by
  have hsim := OracleComp.closeTo_run_interpret_simulation
    (Sum.elim (fun _ : ℕ => 0) cost)
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) h₁)
    (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) h₂)
    PMF.pure ε
    (fun q st => by
      cases q with
      | inl n =>
        simp only [OracleComp.sumHandler, Sum.elim_inl, Nat.cast_zero, zero_mul, PMF.pure_bind]
        have hmap : ∀ (p : PMF (Fin (n + 1) × State)),
            (p.bind fun x => (PMF.pure x.2).map (x.1, ·)) = p := by
          intro p
          simp [PMF.map, PMF.bind_pure]
        rw [hmap]
        exact CloseTo.refl _
      | inr q =>
        simp only [OracleComp.sumHandler, Sum.elim_inr, PMF.pure_bind]
        have hmap : ((h₁ q st).bind fun x => (PMF.pure x.2).map (x.1, ·)) = h₁ q st := by
          simp [PMF.map, PMF.bind_pure]
        rw [hmap]
        exact hstep q st)
    prog hd s
  have hlift : (fun n => StateT.lift (ProbComp.unifOracle n) :
        (n : ℕ) → StateT State PMF (Fin (n + 1))) =
      (fun n state => (ProbComp.unifOracle n).map (·, state)) := by
    funext n state
    rfl
  have hlhs :
      (((OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) h₁) prog).run s).bind
        fun x => (PMF.pure x.2).map (x.1, ·)) =
      ProbOracleComp.runWith h₁ prog s := by
    rw [hlift]
    have h1 : ∀ (p : PMF (α × State)),
        (p.bind fun x => (PMF.pure x.2).map (x.1, ·)) = p := by
      intro p
      simp [PMF.map, PMF.bind_pure]
    rw [h1, ← OracleComp.runWith_eq_run_interpret]
    rfl
  have hrhs :
      ((PMF.pure s).bind fun t =>
        (OracleComp.interpret
          (OracleComp.sumHandler (fun n => StateT.lift (ProbComp.unifOracle n)) h₂) prog).run t) =
      ProbOracleComp.runWith h₂ prog s := by
    rw [hlift, PMF.pure_bind, ← OracleComp.runWith_eq_run_interpret]
    rfl
  rwa [hlhs, hrhs] at hsim

/-- Triangular-to-rectangular natural inequality `a * b + a.choose 2 ≤ a * (b + a)`. -/
theorem choose_two_add_le (a b : ℕ) : a * b + a.choose 2 ≤ a * (b + a) := by
  have hch : a.choose 2 ≤ a * a := by
    rw [Nat.choose_two_right]
    exact (Nat.div_le_self _ _).trans (Nat.mul_le_mul_left a (Nat.sub_le a 1))
  calc a * b + a.choose 2 ≤ a * b + a * a := Nat.add_le_add_left hch _
    _ = a * (b + a) := by ring

/-- Converts `(n : ℝ≥0∞) * (2 ^ α)⁻¹` to real division `(n : ℝ) / 2 ^ α`. -/
theorem toReal_mul_inv_two_pow (n α : ℕ) :
    (((n : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ α)⁻¹).toReal) = (n : ℝ) / (2 : ℝ) ^ α := by
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow,
    ENNReal.toReal_ofNat, div_eq_mul_inv]

/-- Upper bound on real game success probability from `CloseTo`. -/
theorem succProb_le_of_closeTo {g₁ g₂ : Game} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h : CloseTo g₁ g₂ B) :
    (Game.succProbability g₁ : ℝ) ≤ (Game.succProbability g₂ : ℝ) + B.toReal := by
  have hadv : (Game.advantage g₁ g₂ : ℝ≥0∞) ≤ B := Game.closeTo_iff_coe_advantage_le.mp h
  have hreal : (Game.advantage g₁ g₂ : ℝ) ≤ B.toReal := by
    have h1 := ENNReal.toReal_mono hB hadv
    simpa only [ENNReal.coe_toReal] using h1
  rw [Game.coe_advantage] at hreal
  linarith [(abs_sub_le_iff.mp hreal).1]

/-- Symmetric absolute difference bound on real game success probability from `CloseTo`. -/
theorem abs_succProb_sub_le_of_closeTo {g₁ g₂ : Game} {B : ℝ≥0∞} (hB : B ≠ ⊤)
    (h : CloseTo g₁ g₂ B) :
    |(Game.succProbability g₁ : ℝ) - (Game.succProbability g₂ : ℝ)| ≤ B.toReal := by
  have hadv : (Game.advantage g₁ g₂ : ℝ≥0∞) ≤ B := Game.closeTo_iff_coe_advantage_le.mp h
  have hreal : (Game.advantage g₁ g₂ : ℝ) ≤ B.toReal := by
    have h1 := ENNReal.toReal_mono hB hadv
    simpa only [ENNReal.coe_toReal] using h1
  rwa [Game.coe_advantage] at hreal

/-- Averaging a pointwise upper bound on `Game.succProbability` across a `PMF.bind`. -/
theorem succProb_bind_le_const {ι : Type} (μ : PMF ι) (f : ι → Game) {c : ℝ}
    (hle : ∀ x ∈ μ.support, (Game.succProbability (f x) : ℝ) ≤ c) :
    (Game.succProbability (μ.bind f) : ℝ) ≤ c := by
  have hc0 : 0 ≤ c := by
    obtain ⟨x, hx⟩ := μ.support_nonempty
    exact le_trans (NNReal.coe_nonneg _) (hle x hx)
  have htsum : (μ.bind f) true ≤ ENNReal.ofReal c := by
    rw [PMF.bind_apply]
    calc ∑' x, μ x * f x true
        ≤ ∑' x, μ x * ENNReal.ofReal c := by
          refine tsum_le_tsum fun x => ?_
          by_cases hx : x ∈ μ.support
          · gcongr
            have hfx : (f x true).toReal ≤ c := by
              simpa [Game.coe_succProbability] using hle x hx
            rw [← ENNReal.ofReal_toReal (PMF.apply_ne_top _ _)]
            exact ENNReal.ofReal_le_ofReal hfx
          · rw [PMF.mem_support_iff, not_not] at hx
            simp [hx]
      _ = (∑' x, μ x) * ENNReal.ofReal c := ENNReal.tsum_mul_right
      _ = ENNReal.ofReal c := by rw [PMF.tsum_coe, one_mul]
  rw [Game.coe_succProbability]
  have hto := ENNReal.toReal_mono ENNReal.ofReal_ne_top htsum
  rwa [ENNReal.toReal_ofReal hc0] at hto

/-! ### Theorem 2 (`thm:unforge`, L473–504): Unforgeability under insider corruption -/

section Theorem2

variable {m : ℕ} {PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest : Type}

/-- Internal local state maintained by `unforgeReduction` while emulating Game `G_1`. -/
private structure ReductionState (m : ℕ) (Msg Comm PK CoreSig Digest : Type) : Type where
  cacheHM : List (CoreHashQuery Msg Comm PK × Digest)
  corrupted : List (Fin m)
  issued : List CoreSig
  confirmed : List Msg

/-- Stateful handler inside the EUF-CMA reduction `B` (Theorem 2 proof, L497). -/
private def unforgeReductionHandler
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq CoreSig]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK)
    (pk_s : FullPK SigPK EK) (s v : Fin m) :
    (q : EufCoreReq m Msg CoreSig ⊕
      (CoreHashQuery Msg Comm (FullPK SigPK EK) ⊕ QDS)) →
    StateT (ReductionState m Msg Comm (FullPK SigPK EK) CoreSig Digest)
      (ProbOracleComp (BaseEufSpec BaseMsg BaseSig QDS RDS))
      (EufIcSpec m (FullSK SigPK SigSK EK DK) Msg Comm (FullPK SigPK EK) CoreSig BaseSig
        Digest QDS RDS q)
  | .inl (.corrupt i) => fun st =>
      if i ≠ s then
        pure (some (keys i).2, { st with corrupted := i :: st.corrupted })
      else
        pure (none, st)
  | .inl (.wSign μ) => fun st =>
      if s ∉ st.corrupted then do
        let π := (pk_s, (keys v).1)
        let t ← ProbOracleComp.sample (S.sim π μ)
        let q : CoreHashQuery Msg Comm (FullPK SigPK EK) := ⟨μ, t.comm0, t.comm1, π⟩
        return (some t.sig,
          { st with cacheHM := (q, t.digest) :: st.cacheHM, issued := t.sig :: st.issued })
      else
        pure (none, st)
  | .inl (.confirm μ σ) => fun st =>
      if σ ∈ st.issued then do
        let π := (pk_s, (keys v).1)
        let σtilde ← ProbOracleComp.query (Sum.inl (S.encodeConfirmMsg μ π σ))
        return (some σtilde, { st with confirmed := μ :: st.confirmed })
      else
        pure (none, st)
  | .inr (.inl qM) => fun st =>
      match st.cacheHM.lookup qM with
      | some d => pure (d, st)
      | none => do
          let d ← ProbOracleComp.sample S.distHM
          return (d, { st with cacheHM := (qM, d) :: st.cacheHM })
  | .inr (.inr qD) => fun st => do
      let r ← ProbOracleComp.query (Sum.inr qD)
      return (r, st)

/-- Explicit EUF-CMA adversary `B` against the underlying signature scheme `DS` constructed in
the proof of Theorem 2 (`thm:unforge`, L497–503). Given `(pp, pk*)`, `B` generates
`(ek_s, dk_s) ← KGen_e`, sets `pk_s := (pk*, ek_s)`, generates all other user keys honestly
(so `B` holds `sk_v` and answers insider corruptions), emulates `G_1` using `Sim` and its own
`(O^Sign, H_DS)` oracles, and outputs `(⟨μ*, π*, σ*⟩, σ̃*)`. -/
def unforgeReduction
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq CoreSig]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (A : EufIcAdversary m PP (FullPK SigPK EK) (FullSK SigPK SigSK EK DK) Msg Comm CoreSig
      BaseSig Digest QDS RDS)
    (s v : Fin m) :
    BaseEufAdversary PP SigPK BaseMsg BaseSig QDS RDS where
  run pp pkstar := do
    let ekPair ← ProbOracleComp.sample S.encKeyGen
    let pk_s : FullPK SigPK EK := ⟨pkstar, ekPair.1⟩
    let keys ← ProbOracleComp.sample (OracleComp.pi fun _ : Fin m => S.keyGenComp pp)
    let π := (pk_s, (keys v).1)
    let handler := unforgeReductionHandler S keys pk_s s v
    let res ←
      (OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          handler)
        (A.run pp π)).run ⟨[], [], [], []⟩
    return (S.encodeConfirmMsg res.1.1 π res.1.2.1, res.1.2.2)

private theorem isCostBounded_run_interpret_stateT
    {Query Query' State α : Type} {spec : Query → Type} {spec' : Query' → Type}
    (cost : Query → ℕ) (cost' : Query' → ℕ)
    (handler : (q : Query) → StateT State (ProbOracleComp spec') (spec q))
    (hstep : ∀ q st,
      OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost') (handler q st) (cost q))
    (prog : ProbOracleComp spec α) {d : ℕ}
    (hd : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost) prog d) (st : State) :
    OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost')
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          handler)
        prog).run st) d := by
  induction hd generalizing st with
  | pure a n =>
    simp only [OracleComp.interpret_pure, StateT.run_pure]
    exact OracleComp.IsCostBounded.pure (a, st) n
  | liftBind q cont n _ ih =>
    let H := OracleComp.sumHandler
      (fun n => StateT.lift (ProbOracleComp.sample (spec := spec') (ProbComp.unifFin n))) handler
    change OracleComp.IsCostBounded _
      ((OracleComp.interpret H (OracleComp.query q >>= cont)).run st) _
    rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
    cases q with
    | inl k =>
      simp only [H, OracleComp.sumHandler, Sum.elim_inl, StateT.run_lift, bind_assoc, pure_bind]
      have h0 : OracleComp.IsCostBounded (Sum.elim (fun _ => 0) cost')
          (ProbOracleComp.sample (spec := spec') (ProbComp.unifFin k)) 0 :=
        ProbOracleComp.isCostBounded_sample cost' (ProbComp.unifFin k)
      exact (h0.bind fun a => ih a st).mono (by omega)
    | inr q =>
      simp only [H, OracleComp.sumHandler, Sum.elim_inr]
      exact ((hstep q st).bind fun x => ih x.1 x.2).mono (by omega)

/-- The EUF-CMA reduction `unforgeReduction S A s v` makes at most `qC` signing queries to
the underlying `DS` signing oracle whenever `A` makes at most `qC` confirmation queries
(Theorem 2, L499). -/
theorem unforgeReduction_signQueries_le
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [DecidableEq CoreSig]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (A : EufIcAdversary m PP (FullPK SigPK EK) (FullSK SigPK SigSK EK DK) Msg Comm CoreSig
      BaseSig Digest QDS RDS)
    (s v : Fin m) {qW qC qHM : ℕ} (hA : A.QueryBounded qW qC qHM) (pp : PP) (pkstar : SigPK) :
    OracleComp.IsCostBounded
      (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
      ((unforgeReduction S A s v).run pp pkstar) qC := by
  unfold unforgeReduction
  dsimp only
  have h1 := ProbOracleComp.isCostBounded_sample
    (spec := BaseEufSpec BaseMsg BaseSig QDS RDS) (Sum.elim (fun _ => 1) (fun _ => 0)) S.encKeyGen
  have h2 := ProbOracleComp.isCostBounded_sample
    (spec := BaseEufSpec BaseMsg BaseSig QDS RDS) (Sum.elim (fun _ => 1) (fun _ => 0))
    (OracleComp.pi fun _ : Fin m => S.keyGenComp pp)
  have hmain : ∀ (ekPair : EK × DK)
      (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK),
      OracleComp.IsCostBounded
        (Sum.elim (fun _ => 0) (Sum.elim (fun _ => 1) (fun _ => 0)))
        ((OracleComp.interpret
          (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
            (unforgeReductionHandler S keys ⟨pkstar, ekPair.1⟩ s v))
          (A.run pp (⟨pkstar, ekPair.1⟩, (keys v).1))).run ⟨[], [], [], []⟩) qC :=
    fun ekPair keys =>
    isCostBounded_run_interpret_stateT eufConfirmCost
      (Sum.elim (fun _ => 1) (fun _ => 0))
      (unforgeReductionHandler S keys ⟨pkstar, ekPair.1⟩ s v)
      (fun q st => by
        cases q with
        | inl req =>
          cases req with
          | corrupt i =>
            dsimp only [unforgeReductionHandler]
            rw [eufConfirmCost_inl]
            split_ifs <;> exact OracleComp.IsCostBounded.pure _ 0
          | wSign μ =>
            dsimp only [unforgeReductionHandler]
            rw [eufConfirmCost_inl]
            split_ifs
            · exact OracleComp.IsCostBounded.pure _ 0
            · simpa only [zero_add] using
                (ProbOracleComp.isCostBounded_sample (Sum.elim (fun _ => 1) (fun _ => 0))
                  (S.sim (⟨pkstar, ekPair.1⟩, (keys v).1) μ)).bind fun _ =>
                  OracleComp.IsCostBounded.pure _ 0
          | confirm μ σ =>
            dsimp only [unforgeReductionHandler]
            rw [eufConfirmCost_inl]
            split_ifs
            · simpa only [Sum.elim_inl, add_zero] using
                (ProbOracleComp.isCostBounded_query (Sum.elim (fun _ => 1) (fun _ => 0))
                  (Sum.inl (S.encodeConfirmMsg μ (⟨pkstar, ekPair.1⟩, (keys v).1) σ))).bind fun _ =>
                  OracleComp.IsCostBounded.pure _ 0
            · exact OracleComp.IsCostBounded.pure _ 1
        | inr q =>
          cases q with
          | inl qM =>
            dsimp only [unforgeReductionHandler]
            rw [eufConfirmCost_inr]
            cases st.cacheHM.lookup qM
            · simpa only [zero_add] using
                (ProbOracleComp.isCostBounded_sample (Sum.elim (fun _ => 1) (fun _ => 0))
                  S.distHM).bind fun _ => OracleComp.IsCostBounded.pure _ 0
            · exact OracleComp.IsCostBounded.pure _ 0
          | inr qD =>
            dsimp only [unforgeReductionHandler]
            rw [eufConfirmCost_inr]
            simpa only [Sum.elim_inr, zero_add] using
              (ProbOracleComp.isCostBounded_query (Sum.elim (fun _ => 1) (fun _ => 0))
                (Sum.inr qD)).bind fun _ => OracleComp.IsCostBounded.pure _ 0)
      (A.run pp (⟨pkstar, ekPair.1⟩, (keys v).1))
      (hA.confirmBound pp (⟨pkstar, ekPair.1⟩, (keys v).1))
      ⟨[], [], [], []⟩
  have hall := h1.bind fun ekPair =>
    h2.bind fun keys =>
      (hmain ekPair keys).bind fun res =>
        OracleComp.IsCostBounded.pure
          (S.encodeConfirmMsg res.1.1 (⟨pkstar, ekPair.1⟩, (keys v).1) res.1.2.1, res.1.2.2) 0
  simpa only [zero_add, add_zero] using hall

private noncomputable def eufStepLazy
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS] [DecidableEq CoreSig]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK) (s v : Fin m)
    (q : EufCoreReq m Msg CoreSig ⊕ (CoreHashQuery Msg Comm (FullPK SigPK EK) ⊕ QDS))
    (st : EufIcState m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS) :
    PMF (EufIcSpec m (FullSK SigPK SigSK EK DK) Msg Comm (FullPK SigPK EK) CoreSig BaseSig
      Digest QDS RDS q ×
      (EufIcState m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS × Bool)) :=
  match q with
  | .inl (.wSign μ) =>
      if s ∉ st.corrupted then
        let π := ((keys s).1, (keys v).1)
        (S.realCommit false (keys s).2 π μ).bind fun w =>
          let qM : CoreHashQuery Msg Comm (FullPK SigPK EK) := ⟨μ, w.1, w.2, π⟩
          match st.cacheHM.lookup qM with
          | none =>
              (S.realFreshGivenCommit false (keys s).2 π μ w).map fun (σ, g) =>
                (some σ,
                  ({ st with
                      cacheHM := (qM, g) :: st.cacheHM
                      issued := σ :: st.issued }, false))
          | some g₀ =>
              (S.realClash false (keys s).2 π μ w g₀).map fun σ =>
                (some σ, ({ st with issued := σ :: st.issued }, true))
      else
        PMF.pure (none, (st, false))
  | .inl (.corrupt i) =>
      (eufIcHandler S keys s v (S.wSignLazy false (keys s).2 ((keys s).1, (keys v).1))
        (.inl (.corrupt i)) st).map fun (a, st') => (a, (st', false))
  | .inl (.confirm μ σ) =>
      (eufIcHandler S keys s v (S.wSignLazy false (keys s).2 ((keys s).1, (keys v).1))
        (.inl (.confirm μ σ)) st).map fun (a, st') => (a, (st', false))
  | .inr (.inl qM) =>
      (eufIcHandler S keys s v (S.wSignLazy false (keys s).2 ((keys s).1, (keys v).1))
        (.inr (.inl qM)) st).map fun (a, st') => (a, (st', false))
  | .inr (.inr qD) =>
      (eufIcHandler S keys s v (S.wSignLazy false (keys s).2 ((keys s).1, (keys v).1))
        (.inr (.inr qD)) st).map fun (a, st') => (a, (st', false))

private noncomputable def eufStepOverwrite
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS] [DecidableEq CoreSig]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK) (s v : Fin m)
    (q : EufCoreReq m Msg CoreSig ⊕ (CoreHashQuery Msg Comm (FullPK SigPK EK) ⊕ QDS))
    (st : EufIcState m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS) :
    PMF (EufIcSpec m (FullSK SigPK SigSK EK DK) Msg Comm (FullPK SigPK EK) CoreSig BaseSig
      Digest QDS RDS q ×
      (EufIcState m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS × Bool)) :=
  match q with
  | .inl (.wSign μ) =>
      if s ∉ st.corrupted then
        let π := ((keys s).1, (keys v).1)
        (S.realCommit false (keys s).2 π μ).bind fun w =>
          let qM : CoreHashQuery Msg Comm (FullPK SigPK EK) := ⟨μ, w.1, w.2, π⟩
          (S.realFreshGivenCommit false (keys s).2 π μ w).map fun (σ, g) =>
            (some σ,
              ({ st with
                  cacheHM := (qM, g) :: st.cacheHM
                  issued := σ :: st.issued }, (st.cacheHM.lookup qM).isSome))
      else
        PMF.pure (none, (st, false))
  | .inl (.corrupt i) =>
      (eufIcHandler S keys s v (S.wSignOverwrite false (keys s).2 ((keys s).1, (keys v).1))
        (.inl (.corrupt i)) st).map fun (a, st') => (a, (st', false))
  | .inl (.confirm μ σ) =>
      (eufIcHandler S keys s v (S.wSignOverwrite false (keys s).2 ((keys s).1, (keys v).1))
        (.inl (.confirm μ σ)) st).map fun (a, st') => (a, (st', false))
  | .inr (.inl qM) =>
      (eufIcHandler S keys s v (S.wSignOverwrite false (keys s).2 ((keys s).1, (keys v).1))
        (.inr (.inl qM)) st).map fun (a, st') => (a, (st', false))
  | .inr (.inr qD) =>
      (eufIcHandler S keys s v (S.wSignOverwrite false (keys s).2 ((keys s).1, (keys v).1))
        (.inr (.inr qD)) st).map fun (a, st') => (a, (st', false))

private theorem eufStepLazy_map_fst
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS] [DecidableEq CoreSig]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK) (s v : Fin m) (q st) :
    (eufStepLazy S keys s v q st).map (Prod.map id Prod.fst) =
      eufIcHandler S keys s v (S.wSignLazy false (keys s).2 ((keys s).1, (keys v).1)) q st := by
  have hcomp : ∀ {α : Type} (p : PMF (α × EufIcState m Msg Comm (FullPK SigPK EK) CoreSig Digest
      QDS RDS)),
      (p.map fun (a, st') => (a, (st', false))).map (Prod.map id Prod.fst) = p := by
    intro α p
    rw [PMF.map_comp]
    exact PMF.map_id p
  cases q with
  | inl req =>
    cases req with
    | corrupt i => exact hcomp _
    | confirm μ σ => exact hcomp _
    | wSign μ =>
      simp only [eufStepLazy, eufIcHandler_wSign, PublicCoreScheme.wSignLazy_eq]
      split_ifs
      · simp only [PMF.map, PMF.pure_bind, Function.comp_def, Prod.map]; rfl
      · rw [PMF.map_bind, PMF.map_bind]
        congr 1 with w
        cases st.cacheHM.lookup ⟨μ, w.1, w.2, ((keys s).1, (keys v).1)⟩ <;>
          · simp only [PMF.map_comp, Function.comp_def, Prod.map]; rfl
  | inr q =>
    cases q <;> exact hcomp _

private theorem eufStepOverwrite_map_fst
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS] [DecidableEq CoreSig]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK) (s v : Fin m) (q st) :
    (eufStepOverwrite S keys s v q st).map (Prod.map id Prod.fst) =
      eufIcHandler S keys s v
        (S.wSignOverwrite false (keys s).2 ((keys s).1, (keys v).1)) q st := by
  have hcomp : ∀ {α : Type} (p : PMF (α × EufIcState m Msg Comm (FullPK SigPK EK) CoreSig Digest
      QDS RDS)),
      (p.map fun (a, st') => (a, (st', false))).map (Prod.map id Prod.fst) = p := by
    intro α p
    rw [PMF.map_comp]
    exact PMF.map_id p
  cases q with
  | inl req =>
    cases req with
    | corrupt i => exact hcomp _
    | confirm μ σ => exact hcomp _
    | wSign μ =>
      simp only [eufStepOverwrite, eufIcHandler_wSign, PublicCoreScheme.wSignOverwrite_eq,
        PublicCoreScheme.realFresh_eq_bind]
      split_ifs
      · simp only [PMF.map, PMF.pure_bind, Function.comp_def, Prod.map]; rfl
      · simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, Prod.map]; rfl
  | inr q =>
    cases q <;> exact hcomp _

private theorem eufStep_agree
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS] [DecidableEq CoreSig]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK) (s v : Fin m) (q st a st') :
    eufStepLazy S keys s v q st (a, (st', false)) =
      eufStepOverwrite S keys s v q st (a, (st', false)) := by
  cases q with
  | inl req =>
    cases req with
    | corrupt i => simp only [eufStepLazy, eufStepOverwrite, eufIcHandler_corrupt]
    | confirm μ σ => simp only [eufStepLazy, eufStepOverwrite, eufIcHandler_confirm]
    | wSign μ =>
      simp only [eufStepLazy, eufStepOverwrite]
      split_ifs
      · rfl
      · simp only [PMF.bind_apply]
        congr 1 with w
        cases hlook : st.cacheHM.lookup ⟨μ, w.1, w.2, ((keys s).1, (keys v).1)⟩ with
        | none => simp only [Option.isSome_none]
        | some g₀ =>
          simp only [Option.isSome_some]
          have h0 : ∀ {β γ : Type} (p : PMF β) (f : β → γ ×
              (EufIcState m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS × Bool)) (a₀ : γ),
              (∀ x, (f x).2.2 = true) →
              p.map f (a₀, (st', false)) = 0 := by
            intro β γ p f a₀ hf
            classical
            rw [PMF.map_apply]
            refine tsum_eq_zero_iff.mpr fun x => ?_
            have hne : (a₀, (st', false)) ≠ f x := fun h =>
              Bool.false_ne_true (hf x ▸ congrArg (fun z => z.2.2) h)
            simp [hne]
          rw [h0 (S.realClash _ _ _ _ _ _) _ a (fun _ => rfl),
            h0 (S.realFreshGivenCommit _ _ _ _ _) _ a (fun _ => rfl)]
  | inr q =>
    cases q with
    | inl qM => simp only [eufStepLazy, eufStepOverwrite, eufIcHandler_hashM]
    | inr qD => simp only [eufStepLazy, eufStepOverwrite, eufIcHandler_hashD]

private theorem closeTo_eufIc_lazy_overwrite
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    [LawfulBEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS] [DecidableEq CoreSig]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (A : EufIcAdversary m PP (FullPK SigPK EK) (FullSK SigPK SigSK EK DK) Msg Comm CoreSig
      BaseSig Digest QDS RDS)
    (pp : PP) (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK) (s v : Fin m)
    {α qW qC qHM : ℕ}
    (hminEnt : ∀ μ w, S.realCommit false (keys s).2 ((keys s).1, (keys v).1) μ w ≤
      ((2 : ℝ≥0∞) ^ α)⁻¹)
    (hA : A.QueryBounded qW qC qHM) :
    CloseTo
      (ProbOracleComp.runWith
        (eufIcHandler S keys s v (S.wSignLazy false (keys s).2 ((keys s).1, (keys v).1)))
        (A.run pp ((keys s).1, (keys v).1))
        (EufIcState.empty m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS))
      (ProbOracleComp.runWith
        (eufIcHandler S keys s v (S.wSignOverwrite false (keys s).2 ((keys s).1, (keys v).1)))
        (A.run pp ((keys s).1, (keys v).1))
        (EufIcState.empty m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS))
      ((qW * (qHM + qW) : ℕ) * ((2 : ℝ≥0∞) ^ α)⁻¹) := by
  let st₀ := EufIcState.empty m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS
  have hiub := ProbOracleComp.identicalUntilBad_withBadFlag
    (eufStepLazy S keys s v) (eufStepOverwrite S keys s v) (eufStep_agree S keys s v)
  have hl := ProbOracleComp.runWith_withBadFlag_map_fst
    (eufStepLazy S keys s v)
    (eufIcHandler S keys s v (S.wSignLazy false (keys s).2 ((keys s).1, (keys v).1)))
    (eufStepLazy_map_fst S keys s v) (A.run pp ((keys s).1, (keys v).1)) st₀ false
  have hr := ProbOracleComp.runWith_withBadFlag_map_fst
    (eufStepOverwrite S keys s v)
    (eufIcHandler S keys s v (S.wSignOverwrite false (keys s).2 ((keys s).1, (keys v).1)))
    (eufStepOverwrite_map_fst S keys s v) (A.run pp ((keys s).1, (keys v).1)) st₀ false
  rw [← hl, ← hr]
  refine ((hiub.closeTo_run (A.run pp ((keys s).1, (keys v).1)) (st₀, false)).map
    (Prod.map id Prod.fst)).mono ?_
  have hbad := ProbOracleComp.toOuterMeasure_bad_choose_two_cost_le
    (handler := OracleComp.withBadFlag (eufStepLazy S keys s v))
    (bad := OracleComp.FlagBad)
    eufWSignCost eufHMCost
    (fun st => st.1.cacheHM.length) (((2 : ℝ≥0∞) ^ α)⁻¹)
    (fun q ⟨st, b⟩ hb => by
      have hbf : b = false := Bool.eq_false_iff.mpr hb
      subst hbf
      rw [OracleComp.withBadFlag_false]
      have hflag0 : ∀ {α : Type} (p : PMF (α × EufIcState m Msg Comm (FullPK SigPK EK) CoreSig
          Digest QDS RDS)),
          (p.map fun (a, st') => (a, (st', false))).toOuterMeasure
            {x | OracleComp.FlagBad x.2} = 0 := by
        intro α p
        rw [PMF.toOuterMeasure_map_apply]
        have hempty : (fun x : α × EufIcState m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS =>
            (x.1, (x.2, false))) ⁻¹' {x | OracleComp.FlagBad x.2} = ∅ := by
          ext x; simp [OracleComp.FlagBad]
        rw [hempty]; simp
      cases q with
      | inl req =>
        cases req with
        | corrupt i =>
          simp only [eufStepLazy, eufWSignCost_inl, zero_mul, zero_add]
          rw [hflag0]; exact zero_le
        | confirm μ σ =>
          simp only [eufStepLazy, eufWSignCost_inl, zero_mul, zero_add]
          rw [hflag0]; exact zero_le
        | wSign μ =>
          simp only [eufStepLazy, eufWSignCost_inl, one_mul]
          split_ifs with hcor
          · simp [OracleComp.FlagBad]
          · let badW : Set (Comm × Comm) :=
              {w | ∃ e ∈ st.cacheHM,
                e.1 = (⟨μ, w.1, w.2, ((keys s).1, (keys v).1)⟩ :
                  CoreHashQuery Msg Comm (FullPK SigPK EK))}
            have hsub :
                ((S.realCommit false (keys s).2 ((keys s).1, (keys v).1) μ).bind fun w =>
                  let qM : CoreHashQuery Msg Comm (FullPK SigPK EK) :=
                    ⟨μ, w.1, w.2, ((keys s).1, (keys v).1)⟩
                  match st.cacheHM.lookup qM with
                  | none => (S.realFreshGivenCommit false (keys s).2 ((keys s).1, (keys v).1)
                      μ w).map fun (σ, g) =>
                      (some σ,
                        ({ st with
                            cacheHM := (qM, g) :: st.cacheHM
                            issued := σ :: st.issued }, false))
                  | some g₀ => (S.realClash false (keys s).2 ((keys s).1, (keys v).1)
                      μ w g₀).map fun σ =>
                      (some σ, ({ st with issued := σ :: st.issued }, true))).toOuterMeasure
                  {x | OracleComp.FlagBad x.2} ≤
                (S.realCommit false (keys s).2 ((keys s).1, (keys v).1) μ).toOuterMeasure badW := by
              rw [PMF.toOuterMeasure_bind_apply,
                Cslib.Probability.PMF.toOuterMeasure_eq_tsum_mul_indicator]
              refine tsum_le_tsum fun w => ?_
              by_cases hmem : w ∈ badW
              · simp only [Set.indicator_of_mem hmem, Pi.one_apply, mul_one]
                exact mul_le_of_le_one_right zero_le
                  (Cslib.Probability.PMF.toOuterMeasure_le_one _ _)
              · simp only [Set.indicator_of_notMem hmem, mul_zero]
                have hnone : st.cacheHM.lookup
                    (⟨μ, w.1, w.2, ((keys s).1, (keys v).1)⟩ :
                      CoreHashQuery Msg Comm (FullPK SigPK EK)) = none := by
                  cases hl : st.cacheHM.lookup ⟨μ, w.1, w.2, ((keys s).1, (keys v).1)⟩ with
                  | none => rfl
                  | some g₀ =>
                    exfalso
                    have hmem' : ∀ {K V : Type} [BEq K] [LawfulBEq K] (k : K) (v : V)
                        (l : List (K × V)), l.lookup k = some v → ∃ e ∈ l, e.1 = k := by
                      intro K V _ _ k v l
                      induction l with
                      | nil => intro h; simp at h
                      | cons hd tl ih =>
                        intro h
                        simp only [List.lookup] at h
                        cases hbeq : (k == hd.1)
                        · rw [hbeq] at h
                          obtain ⟨e, he, hke⟩ := ih h
                          exact ⟨e, List.mem_cons_of_mem _ he, hke⟩
                        · exact ⟨hd, List.mem_cons_self .., (eq_of_beq hbeq).symm⟩
                    exact hmem (hmem' _ g₀ st.cacheHM hl)
                rw [hnone, PMF.toOuterMeasure_map_apply]
                have hempty : (fun x : CoreSig × Digest =>
                    (some x.1,
                      ({ st with
                          cacheHM := (⟨μ, w.1, w.2, ((keys s).1, (keys v).1)⟩, x.2) :: st.cacheHM
                          issued := x.1 :: st.issued }, false))) ⁻¹'
                    {x | OracleComp.FlagBad x.2} = ∅ := by
                  ext x; simp [OracleComp.FlagBad]
                rw [hempty]; simp
            have hinj : Function.Injective (fun w : Comm × Comm =>
                (⟨μ, w.1, w.2, ((keys s).1, (keys v).1)⟩ :
                  CoreHashQuery Msg Comm (FullPK SigPK EK))) := fun w₁ w₂ h => by
              cases w₁; cases w₂; cases h; rfl
            have hbound : ∀ q,
                ((S.realCommit false (keys s).2 ((keys s).1, (keys v).1) μ).map
                  (fun w => (⟨μ, w.1, w.2, ((keys s).1, (keys v).1)⟩ :
                    CoreHashQuery Msg Comm (FullPK SigPK EK)))) q ≤ ((2 : ℝ≥0∞) ^ α)⁻¹ := by
              intro q
              exact Cslib.RandomOracle.map_comp_apply_le_of_injective (g := id) hinj
                (fun w => by rw [PMF.map_id]; exact hminEnt μ w) q
            exact hsub.trans
              (Cslib.RandomOracle.toOuterMeasure_exists_mem_fst_eq_le hbound st.cacheHM)
      | inr q =>
        cases q with
        | inl qM =>
          simp only [eufStepLazy, eufWSignCost_inr, zero_mul, zero_add]
          rw [hflag0]; exact zero_le
        | inr qD =>
          simp only [eufStepLazy, eufWSignCost_inr, zero_mul, zero_add]
          rw [hflag0]; exact zero_le)
    (fun q ⟨st, b⟩ hb x hx _ => by
      have hbf : b = false := Bool.eq_false_iff.mpr hb
      subst hbf
      rw [OracleComp.withBadFlag_false] at hx
      cases q with
      | inl req =>
        cases req with
        | corrupt i =>
          simp only [eufStepLazy, eufWSignCost_inl, eufHMCost_inl] at hx ⊢
          rw [PMF.mem_support_map_iff] at hx
          obtain ⟨⟨_, st'⟩, hmem, rfl⟩ := hx
          rw [eufIcHandler_corrupt] at hmem
          by_cases his : i = s
          · simp only [his, ne_eq, not_true_eq_false, ↓reduceIte] at hmem
            erw [PMF.support_pure, Set.mem_singleton_iff] at hmem
            cases hmem; simp
          · simp only [his, ne_eq, not_false_eq_true, ↓reduceIte] at hmem
            erw [PMF.support_pure, Set.mem_singleton_iff] at hmem
            cases hmem; simp
        | confirm μ σ =>
          simp only [eufStepLazy, eufWSignCost_inl, eufHMCost_inl] at hx ⊢
          rw [PMF.mem_support_map_iff] at hx
          obtain ⟨⟨_, st'⟩, hmem, rfl⟩ := hx
          rw [eufIcHandler_confirm] at hmem
          by_cases hmem' : σ ∈ st.issued
          · simp only [hmem', ↓reduceIte] at hmem
            erw [PMF.mem_support_map_iff] at hmem
            obtain ⟨_, _, hEq⟩ := hmem
            cases hEq; simp
          · simp only [hmem', ↓reduceIte] at hmem
            erw [PMF.support_pure, Set.mem_singleton_iff] at hmem
            cases hmem; simp
        | wSign μ =>
          simp only [eufStepLazy, eufWSignCost_inl, eufHMCost_inl, add_zero] at hx ⊢
          split_ifs at hx
          · erw [PMF.support_pure, Set.mem_singleton_iff] at hx
            cases hx; simp
          · erw [PMF.mem_support_bind_iff] at hx
            obtain ⟨w, _, hw⟩ := hx
            cases hlook : st.cacheHM.lookup ⟨μ, w.1, w.2, ((keys s).1, (keys v).1)⟩ with
            | none =>
              rw [hlook] at hw
              erw [PMF.mem_support_map_iff] at hw
              obtain ⟨_, _, hEq⟩ := hw
              cases hEq; simp
            | some g₀ =>
              rw [hlook] at hw
              erw [PMF.mem_support_map_iff] at hw
              obtain ⟨_, _, hEq⟩ := hw
              cases hEq; simp
      | inr q =>
        cases q with
        | inl qM =>
          simp only [eufStepLazy, eufIcHandler_hashM, eufWSignCost_inr, eufHMCost_inr] at hx ⊢
          erw [PMF.mem_support_map_iff] at hx
          obtain ⟨⟨_, st'⟩, hmem, hEq'⟩ := hx
          cases hEq'
          erw [PMF.mem_support_map_iff] at hmem
          obtain ⟨⟨d, c'⟩, hc', hEq⟩ := hmem
          cases hEq
          rcases (Cslib.RandomOracle.mem_support_memoize_iff _ _ _ _).mp hc' with
            ⟨_, h⟩ | ⟨_, _, h⟩ <;> (rw [h]; simp)
        | inr qD =>
          simp only [eufStepLazy, eufIcHandler_hashD, eufWSignCost_inr, eufHMCost_inr,
            add_zero] at hx ⊢
          erw [PMF.mem_support_map_iff] at hx
          obtain ⟨⟨_, st'⟩, hmem, hEq'⟩ := hx
          cases hEq'
          erw [PMF.mem_support_map_iff] at hmem
          obtain ⟨⟨r, c'⟩, _, hEq⟩ := hmem
          cases hEq
          simp)
    (hA.wSignBound pp ((keys s).1, (keys v).1))
    (hA.hmBound pp ((keys s).1, (keys v).1))
    (s := (st₀, false)) Bool.false_ne_true
  refine hbad.trans ?_
  have hst0 : st₀.cacheHM.length = 0 := rfl
  rw [hst0, mul_zero, zero_add]
  gcongr
  exact_mod_cast choose_two_add_le qW qHM

private theorem closeTo_eufIc_overwrite_sim
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS] [DecidableEq CoreSig]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (A : EufIcAdversary m PP (FullPK SigPK EK) (FullSK SigPK SigSK EK DK) Msg Comm CoreSig
      BaseSig Digest QDS RDS)
    (pp : PP) (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK) (s v : Fin m)
    {ε_zk : ℝ≥0} {qW qC qHM : ℕ}
    (hsim : ∀ μ, CloseTo (S.realFresh false (keys s).2 ((keys s).1, (keys v).1) μ)
      (S.simLaw ((keys s).1, (keys v).1) μ) ε_zk)
    (hA : A.QueryBounded qW qC qHM) :
    CloseTo
      (ProbOracleComp.runWith
        (eufIcHandler S keys s v (S.wSignOverwrite false (keys s).2 ((keys s).1, (keys v).1)))
        (A.run pp ((keys s).1, (keys v).1))
        (EufIcState.empty m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS))
      (ProbOracleComp.runWith
        (eufIcHandler S keys s v (S.wSignSimOverwrite ((keys s).1, (keys v).1)))
        (A.run pp ((keys s).1, (keys v).1))
        (EufIcState.empty m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS))
      (qW * (ε_zk : ℝ≥0∞)) := by
  refine closeTo_runWith_of_step eufWSignCost _ _ ε_zk (fun q st => ?_)
    (A.run pp ((keys s).1, (keys v).1)) (hA.wSignBound pp ((keys s).1, (keys v).1)) _
  cases q with
  | inl req =>
    cases req with
    | corrupt i =>
      simp only [eufIcHandler_corrupt, eufWSignCost_inl, Nat.cast_zero, zero_mul]
      exact CloseTo.refl _
    | confirm μ σ =>
      simp only [eufIcHandler_confirm, eufWSignCost_inl, Nat.cast_zero, zero_mul]
      exact CloseTo.refl _
    | wSign μ =>
      simp only [eufIcHandler_wSign, eufWSignCost_inl, Nat.cast_one, one_mul,
        PublicCoreScheme.wSignOverwrite_eq, PublicCoreScheme.wSignSimOverwrite_eq]
      split_ifs
      · exact (CloseTo.refl _).mono (by simp)
      · exact ((hsim μ).map _).map _
  | inr q =>
    cases q with
    | inl qM =>
      simp only [eufIcHandler_hashM, eufWSignCost_inr, Nat.cast_zero, zero_mul]
      exact CloseTo.refl _
    | inr qD =>
      simp only [eufIcHandler_hashD, eufWSignCost_inr, Nat.cast_zero, zero_mul]
      exact CloseTo.refl _

private theorem runWith_unforgeReductionHandler_eq
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS] [DecidableEq CoreSig]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (keys : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK)
    (pk_s : FullPK SigPK EK) (skstar : SigSK) (dk_s : DK) (s v : Fin m) (hsv : s ≠ v)
    {α : Type}
    (prog : ProbOracleComp
      (EufIcSpec m (FullSK SigPK SigSK EK DK) Msg Comm (FullPK SigPK EK) CoreSig BaseSig
        Digest QDS RDS) α)
    (st : ReductionState m Msg Comm (FullPK SigPK EK) CoreSig Digest)
    (cacheDS : List (QDS × RDS)) (logged : List BaseMsg)
    (hlog : ∀ msg ∈ logged, ∃ μ ∈ st.confirmed, ∃ σ,
      msg = S.encodeConfirmMsg μ (pk_s, (keys v).1) σ) :
    let keys' : Fin m → FullPK SigPK EK × FullSK SigPK SigSK EK DK :=
      Function.update keys s (pk_s, ⟨pk_s, skstar, dk_s⟩)
    (ProbOracleComp.runWith (baseEufHandler S.baseSig S.distHDS skstar)
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (unforgeReductionHandler S keys pk_s s v))
        prog).run st) (cacheDS, logged)).map
      (fun ((a, st'), (cacheDS', _)) =>
        (a, (⟨st'.cacheHM, cacheDS', st'.corrupted, st'.issued, st'.confirmed⟩ :
          EufIcState m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS))) =
    ProbOracleComp.runWith
      (eufIcHandler S keys' s v (S.wSignSimOverwrite ((keys' s).1, (keys' v).1)))
      prog ⟨st.cacheHM, cacheDS, st.corrupted, st.issued, st.confirmed⟩ ∧
    ∀ x ∈ (ProbOracleComp.runWith (baseEufHandler S.baseSig S.distHDS skstar)
      ((OracleComp.interpret
        (OracleComp.sumHandler (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
          (unforgeReductionHandler S keys pk_s s v))
        prog).run st) (cacheDS, logged)).support,
      ∀ msg ∈ x.2.2, ∃ μ ∈ x.1.2.confirmed, ∃ σ,
        msg = S.encodeConfirmMsg μ (pk_s, (keys v).1) σ := by
  intro keys'
  have hks : keys' s = (pk_s, ⟨pk_s, skstar, dk_s⟩) := Function.update_self s _ keys
  have hkv : keys' v = keys v := Function.update_of_ne hsv.symm _ keys
  induction prog using OracleComp.induction generalizing st cacheDS logged with
  | pure a =>
    refine ⟨?_, ?_⟩
    · simp [ProbOracleComp.runWith_pure]
    · intro x hx
      simp only [OracleComp.interpret_pure, StateT.run_pure, ProbOracleComp.runWith_pure,
        PMF.support_pure, Set.mem_singleton_iff] at hx
      subst hx
      exact hlog
  | query_bind q cont ih =>
    have hrun_sample : ∀ {β : Type} (p : ProbComp β)
        (k : β → ProbOracleComp (BaseEufSpec BaseMsg BaseSig QDS RDS)
          (α × ReductionState m Msg Comm (FullPK SigPK EK) CoreSig Digest))
        (c : List (QDS × RDS)) (l : List BaseMsg),
        ProbOracleComp.runWith (baseEufHandler S.baseSig S.distHDS skstar)
          (ProbOracleComp.sample p >>= k) (c, l) =
        (ProbComp.eval p).bind fun b =>
          ProbOracleComp.runWith (baseEufHandler S.baseSig S.distHDS skstar) (k b) (c, l) := by
      intro β p k c l
      rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map]
      rfl
    cases q with
    | inl n =>
      let H := OracleComp.sumHandler
        (fun n => StateT.lift (ProbOracleComp.sample (spec := BaseEufSpec BaseMsg BaseSig QDS RDS)
          (ProbComp.unifFin n)))
        (unforgeReductionHandler S keys pk_s s v)
      have hlhs :
          ProbOracleComp.runWith (baseEufHandler S.baseSig S.distHDS skstar)
            ((OracleComp.interpret H
              (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont)).run st)
            (cacheDS, logged) =
          (ProbComp.unifOracle n).bind fun a =>
            ProbOracleComp.runWith (baseEufHandler S.baseSig S.distHDS skstar)
              ((OracleComp.interpret H (cont a)).run st) (cacheDS, logged) := by
        change ProbOracleComp.runWith _
          ((OracleComp.interpret H (OracleComp.query (Sum.inl n) >>= cont)).run st) _ = _
        rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
        simp only [H, OracleComp.sumHandler, StateT.run_lift]
        have h1 := hrun_sample (ProbComp.unifFin n)
          (fun a => (OracleComp.interpret H (cont a)).run st) cacheDS logged
        simpa [ProbComp.eval_unifFin, ProbComp.unifOracle] using h1
      have hrhs :
          ProbOracleComp.runWith
            (eufIcHandler S keys' s v (S.wSignSimOverwrite ((keys' s).1, (keys' v).1)))
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inl n)) cont)
            ⟨st.cacheHM, cacheDS, st.corrupted, st.issued, st.confirmed⟩ =
          (ProbComp.unifOracle n).bind fun a =>
            ProbOracleComp.runWith
              (eufIcHandler S keys' s v (S.wSignSimOverwrite ((keys' s).1, (keys' v).1)))
              (cont a) ⟨st.cacheHM, cacheDS, st.corrupted, st.issued, st.confirmed⟩ := by
        let H' := OracleComp.sumHandler (fun n state => (ProbComp.unifOracle n).map (·, state))
          (eufIcHandler S keys' s v (S.wSignSimOverwrite ((keys' s).1, (keys' v).1)))
        change OracleComp.runWith H' (OracleComp.query (Sum.inl n) >>= cont) _ = _
        rw [OracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
          OracleComp.interpret_query, StateT.run_bind]
        simp only [H', OracleComp.sumHandler]
        change ((ProbComp.unifOracle n).map (·, _)).bind _ = _
        rw [PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun a => ?_)
        change (OracleComp.interpret H' (cont a)).run _ = _
        rw [← OracleComp.runWith_eq_run_interpret]
        rfl
      rw [hlhs, hrhs]
      refine ⟨?_, ?_⟩
      · rw [PMF.map_bind]
        exact congrArg (PMF.bind _) (funext fun a => (ih a st cacheDS logged hlog).1)
      · intro x hx
        rw [PMF.mem_support_bind_iff] at hx
        obtain ⟨a, _, ha⟩ := hx
        exact (ih a st cacheDS logged hlog).2 x ha
    | inr qext =>
      let H := OracleComp.sumHandler
        (fun n => StateT.lift (ProbOracleComp.sample (spec := BaseEufSpec BaseMsg BaseSig QDS RDS)
          (ProbComp.unifFin n)))
        (unforgeReductionHandler S keys pk_s s v)
      change (ProbOracleComp.runWith _
        ((OracleComp.interpret H (OracleComp.query (Sum.inr qext) >>= cont)).run st) _).map _ = _ ∧
        ∀ x ∈ (ProbOracleComp.runWith _
          ((OracleComp.interpret H (OracleComp.query (Sum.inr qext) >>= cont)).run st) _).support, _
      rw [OracleComp.interpret_bind, OracleComp.interpret_query, StateT.run_bind]
      simp only [H, OracleComp.sumHandler]
      dsimp only [StateT.run]
      have hrhs_step :
          ProbOracleComp.runWith
            (eufIcHandler S keys' s v (S.wSignSimOverwrite ((keys' s).1, (keys' v).1)))
            (PFunctor.FreeM.bind (OracleComp.query (Sum.inr qext)) cont)
            ⟨st.cacheHM, cacheDS, st.corrupted, st.issued, st.confirmed⟩ =
          (eufIcHandler S keys' s v (S.wSignSimOverwrite ((keys' s).1, (keys' v).1)) qext
            ⟨st.cacheHM, cacheDS, st.corrupted, st.issued, st.confirmed⟩).bind fun (a, st') =>
            ProbOracleComp.runWith
              (eufIcHandler S keys' s v (S.wSignSimOverwrite ((keys' s).1, (keys' v).1)))
              (cont a) st' := by
        let H' := OracleComp.sumHandler (fun n state => (ProbComp.unifOracle n).map (·, state))
          (eufIcHandler S keys' s v (S.wSignSimOverwrite ((keys' s).1, (keys' v).1)))
        change OracleComp.runWith H' (OracleComp.query (Sum.inr qext) >>= cont) _ = _
        rw [OracleComp.runWith_eq_run_interpret, OracleComp.interpret_bind,
          OracleComp.interpret_query, StateT.run_bind]
        simp only [H', OracleComp.sumHandler]
        refine congrArg (PMF.bind _) (funext fun ⟨a, st'⟩ => ?_)
        change (OracleComp.interpret H' (cont a)).run st' = _
        rw [← OracleComp.runWith_eq_run_interpret]
        rfl
      rw [hrhs_step]
      cases qext with
      | inl req =>
        cases req with
        | corrupt i =>
          simp only [unforgeReductionHandler, eufIcHandler_corrupt]
          by_cases his : i = s
          · simp only [his, ne_eq, not_true_eq_false, ↓reduceIte]
            rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
            erw [PMF.pure_bind]
            exact ih none st cacheDS logged hlog
          · have hki : keys' i = keys i := Function.update_of_ne his _ keys
            simp only [his, ne_eq, not_false_eq_true, ↓reduceIte, hki]
            rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
            erw [PMF.pure_bind]
            exact ih (some (keys i).2) { st with corrupted := i :: st.corrupted } cacheDS logged
              hlog
        | wSign μ =>
          simp only [unforgeReductionHandler, eufIcHandler_wSign, hks, hkv,
            PublicCoreScheme.wSignSimOverwrite_eq]
          rw [hks, hkv] at ih
          by_cases hs : s ∈ st.corrupted
          · simp only [hs, not_true_eq_false, ↓reduceIte]
            rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
            erw [PMF.pure_bind]
            exact ih none st cacheDS logged hlog
          · simp only [hs, not_false_eq_true, ↓reduceIte, bind_assoc, pure_bind]
            rw [hrun_sample]
            simp only [PublicCoreScheme.eval_sim]
            erw [PMF.bind_map, PMF.bind_map]
            simp only [Function.comp_def]
            refine ⟨?_, ?_⟩
            · rw [PMF.map_bind]
              refine congrArg (PMF.bind _) (funext fun t : CoreTranscript CoreSig Comm Digest => ?_)
              exact (ih (some t.sig)
                { st with
                  cacheHM := (⟨μ, t.comm0, t.comm1, (pk_s, (keys v).1)⟩, t.digest) :: st.cacheHM
                  issued := t.sig :: st.issued } cacheDS logged hlog).1
            · intro x hx
              rw [PMF.mem_support_bind_iff] at hx
              obtain ⟨t, _, ht⟩ := hx
              exact (ih (some t.sig)
                { st with
                  cacheHM := (⟨μ, t.comm0, t.comm1, (pk_s, (keys v).1)⟩, t.digest) :: st.cacheHM
                  issued := t.sig :: st.issued } cacheDS logged hlog).2 x ht
        | confirm μ σ =>
          simp only [unforgeReductionHandler, eufIcHandler_confirm, hks, hkv,
            PublicCoreScheme.confirmPub_eq]
          rw [hks, hkv] at ih
          by_cases hmem : σ ∈ st.issued
          · simp only [hmem, ↓reduceIte, bind_assoc, pure_bind]
            rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
            simp only [baseEufHandler_inl]
            erw [PMF.bind_map, PMF.bind_map]
            simp only [Function.comp_def]
            have hlog' : ∀ msg ∈ S.encodeConfirmMsg μ (pk_s, (keys v).1) σ :: logged,
                ∃ μ' ∈ μ :: st.confirmed, ∃ σ',
                  msg = S.encodeConfirmMsg μ' (pk_s, (keys v).1) σ' := by
              intro msg hmsg
              rcases List.mem_cons.mp hmsg with rfl | hrest
              · exact ⟨μ, List.mem_cons_self .., σ, rfl⟩
              · obtain ⟨μ', hμ', σ', rfl⟩ := hlog msg hrest
                exact ⟨μ', List.mem_cons_of_mem _ hμ', σ', rfl⟩
            refine ⟨?_, ?_⟩
            · rw [PMF.map_bind]
              refine congrArg (PMF.bind _) (funext fun p : BaseSig × List (QDS × RDS) => ?_)
              exact (ih (some p.1) { st with confirmed := μ :: st.confirmed }
                p.2 (S.encodeConfirmMsg μ (pk_s, (keys v).1) σ :: logged) hlog').1
            · intro x hx
              rw [PMF.mem_support_bind_iff] at hx
              obtain ⟨⟨σtilde, cacheDS'⟩, _, ht⟩ := hx
              exact (ih (some σtilde) { st with confirmed := μ :: st.confirmed }
                cacheDS' (S.encodeConfirmMsg μ (pk_s, (keys v).1) σ :: logged) hlog').2 x ht
          · simp only [hmem, ↓reduceIte]
            rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
            erw [PMF.pure_bind]
            exact ih none st cacheDS logged hlog
      | inr qro =>
        cases qro with
        | inl qM =>
          simp only [unforgeReductionHandler, eufIcHandler_hashM, memoize]
          cases hlook : st.cacheHM.lookup qM with
          | some d =>
            rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_pure, PMF.pure_bind]
            erw [PMF.bind_map, PMF.pure_bind]
            exact ih d st cacheDS logged hlog
          | none =>
            simp only [bind_assoc, pure_bind]
            rw [hrun_sample]
            simp only [PublicCoreScheme.eval_distHM]
            erw [PMF.bind_map, PMF.bind_bind]
            simp only [Function.comp_def]
            refine ⟨?_, ?_⟩
            · rw [PMF.map_bind]
              refine congrArg (PMF.bind _) (funext fun d => ?_)
              erw [PMF.pure_bind]
              exact (ih d { st with cacheHM := (qM, d) :: st.cacheHM } cacheDS logged hlog).1
            · intro x hx
              rw [PMF.mem_support_bind_iff] at hx
              obtain ⟨d, _, hd⟩ := hx
              exact (ih d { st with cacheHM := (qM, d) :: st.cacheHM } cacheDS logged hlog).2 x hd
        | inr qD =>
          simp only [unforgeReductionHandler, eufIcHandler_hashD, bind_assoc, pure_bind]
          rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_query]
          simp only [baseEufHandler_inr]
          erw [PMF.bind_map, PMF.bind_map]
          simp only [Function.comp_def]
          refine ⟨?_, ?_⟩
          · rw [PMF.map_bind]
            exact congrArg (PMF.bind _) (funext fun ⟨r, cacheDS'⟩ =>
              (ih r st cacheDS' logged hlog).1)
          · intro x hx
            rw [PMF.mem_support_bind_iff] at hx
            obtain ⟨⟨r, cacheDS'⟩, _, hr⟩ := hx
            exact (ih r st cacheDS' logged hlog).2 x hr

private theorem g1_le_baseEufCmaAdv
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))] [BEq QDS]
    [DecidableEq CoreSig] [DecidableEq Msg] [DecidableEq BaseMsg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (A : EufIcAdversary m PP (FullPK SigPK EK) (FullSK SigPK SigSK EK DK) Msg Comm CoreSig
      BaseSig Digest QDS RDS)
    (s v : Fin m) (hsv : s ≠ v) :
    Game.succProbability
      (eufIcGameWith S A s v fun keys μ cache =>
        S.wSignSimOverwrite ((keys s).1, (keys v).1) μ cache) ≤
    baseEufCmaAdv S.setup S.baseSig S.distHDS (unforgeReduction S A s v) := by
  rw [baseEufCmaAdv_eq, ← ENNReal.coe_le_coe, Game.coe_succProbability_ennreal,
    Game.coe_succProbability_ennreal, eufIcGameWith_eq, baseEufCmaGame_eq]
  rw [PMF.bind_apply, PMF.bind_apply]
  refine tsum_le_tsum fun pp => by
    gcongr
    have hiid_eq : PMF.iid (S.keyGen pp) m =
        (ProbComp.eval (S.baseSig.keyGen pp)).bind fun (pkstar, skstar) =>
        (ProbComp.eval S.encKeyGen).bind fun (ek_s, dk_s) =>
        (PMF.iid (S.keyGen pp) m).map fun keys =>
          Function.update keys s (⟨pkstar, ek_s⟩, ⟨⟨pkstar, ek_s⟩, skstar, dk_s⟩) := by
      conv_lhs =>
        rw [← PMF.iid_bind_update (S.keyGen pp) s, PMF.bind_comm]
        arg 1
        rw [PublicCoreScheme.keyGen_eq_bind]
      simp only [PMF.bind_bind, PMF.pure_bind, Function.comp_def, PMF.map]
    rw [hiid_eq]
    simp only [PMF.bind_bind, PMF.bind_map, Function.comp_def]
    rw [PMF.bind_apply, PMF.bind_apply]
    refine tsum_le_tsum fun ⟨pkstar, skstar⟩ => by
      gcongr
      have hpi : ProbComp.eval (OracleComp.pi fun _ : Fin m => S.keyGenComp pp) =
          PMF.iid (S.keyGen pp) m := by
        rw [ProbComp.eval_pi_eq_piFin]
        simp only [PublicCoreScheme.eval_keyGenComp, PMF.piFin_const]
      have hrun_red :
          ProbOracleComp.runWith (baseEufHandler S.baseSig S.distHDS skstar)
            ((unforgeReduction S A s v).run pp pkstar) ([], []) =
          (ProbComp.eval S.encKeyGen).bind fun (ek_s, _dk_s) =>
          (PMF.iid (S.keyGen pp) m).bind fun keys =>
          let pk_s : FullPK SigPK EK := ⟨pkstar, ek_s⟩
          let π := (pk_s, (keys v).1)
          (ProbOracleComp.runWith (baseEufHandler S.baseSig S.distHDS skstar)
            ((OracleComp.interpret
              (OracleComp.sumHandler
                (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
                (unforgeReductionHandler S keys pk_s s v))
              (A.run pp π)).run ⟨[], [], [], []⟩)
            ([], [])).map fun (((μstar, σstar, σtilde), _), (cacheDS', logged')) =>
              ((S.encodeConfirmMsg μstar π σstar, σtilde), (cacheDS', logged')) := by
        unfold unforgeReduction
        dsimp only
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun ⟨ek_s, dk_s⟩ => ?_)
        dsimp only [Function.comp_def]
        rw [ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample, hpi, PMF.bind_map]
        refine congrArg (PMF.bind _) (funext fun keys => ?_)
        dsimp only [Function.comp_def]
        rw [ProbOracleComp.runWith_bind]
        simp only [PMF.map, Function.comp_def]
        refine congrArg (PMF.bind _)
          (funext fun ⟨⟨⟨μstar, σstar, σtilde⟩, st'⟩, ⟨cacheDS', logged'⟩⟩ => ?_)
        rw [ProbOracleComp.runWith_pure]
      rw [hrun_red]
      simp only [PMF.bind_bind]
      rw [PMF.bind_apply, PMF.bind_apply]
      refine tsum_le_tsum fun ⟨ek_s, dk_s⟩ => by
        gcongr
        rw [PMF.bind_apply, PMF.bind_apply]
        refine tsum_le_tsum fun keys => by
          gcongr
          let pk_s : FullPK SigPK EK := ⟨pkstar, ek_s⟩
          let π : FullPK SigPK EK × FullPK SigPK EK := (pk_s, (keys v).1)
          let keys' := Function.update keys s (pk_s, ⟨pk_s, skstar, dk_s⟩)
          have hks' : (keys' s).1 = pk_s := by simp [keys']
          have hkv' : (keys' v).1 = (keys v).1 := by simp [keys', Function.update_of_ne hsv.symm]
          have hπ' : ((keys' s).1, (keys' v).1) = π := Prod.ext hks' hkv'
          have hsim := runWith_unforgeReductionHandler_eq S keys pk_s skstar dk_s s v hsv
            (A.run pp π) ⟨[], [], [], []⟩ [] [] (fun _ h => by simp at h)
          have hred_eq :
              (ProbOracleComp.runWith
                (eufIcHandler S keys' s v (S.wSignSimOverwrite ((keys' s).1, (keys' v).1)))
                (A.run pp ((keys' s).1, (keys' v).1))
                (EufIcState.empty m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS)) =
              (ProbOracleComp.runWith (baseEufHandler S.baseSig S.distHDS skstar)
                ((OracleComp.interpret
                  (OracleComp.sumHandler
                    (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
                    (unforgeReductionHandler S keys pk_s s v))
                  (A.run pp π)).run ⟨[], [], [], []⟩) ([], [])).map
                (fun ((a, st'), (cacheDS', _)) =>
                  (a, (⟨st'.cacheHM, cacheDS', st'.corrupted, st'.issued, st'.confirmed⟩ :
                    EufIcState m Msg Comm (FullPK SigPK EK) CoreSig Digest QDS RDS))) := by
            have hsim1 := hsim.1.symm
            rw [hπ'] at hsim1 ⊢
            exact hsim1
          rw [hred_eq, hπ', PMF.bind_map, PMF.bind_map]
          simp only [Function.comp_def]
          rw [PMF.bind_apply, PMF.bind_apply]
          refine tsum_le_tsum fun x => ?_
          by_cases hx : x ∈ (ProbOracleComp.runWith (baseEufHandler S.baseSig S.distHDS skstar)
              ((OracleComp.interpret
                (OracleComp.sumHandler
                  (fun n => StateT.lift (ProbOracleComp.sample (ProbComp.unifFin n)))
                  (unforgeReductionHandler S keys pk_s s v))
                (A.run pp π)).run ⟨[], [], [], []⟩) ([], [])).support
          · gcongr
            rcases x with ⟨⟨⟨μstar, σstar, σtilde⟩, st'⟩, ⟨cacheDS', logged'⟩⟩
            rw [eufIcFinish_eq]
            split_ifs with hcond
            · have hfresh : S.encodeConfirmMsg μstar π σstar ∉ logged' := by
                intro hmem
                obtain ⟨μ', hμ', σ', heq⟩ := hsim.2 _ hx _ hmem
                exact hcond.2 (S.encodeConfirmMsg_injective_msg heq ▸ hμ')
              dsimp only [π, pk_s] at hfresh ⊢
              simp only [hfresh, not_false_eq_true, decide_true, Bool.and_true]
              rw [PMF.bind_apply]
              have hstep : ∀ y : Bool × List (CoreHashQuery Msg Comm (FullPK SigPK EK) × Digest),
                  (((OracleComp.interpret (memoize fun _ => S.distHDS)
                    (S.baseSig.verify pkstar
                      (S.encodeConfirmMsg μstar (⟨pkstar, ek_s⟩, (keys v).1) σstar) σtilde)).run
                      cacheDS').map fun (bD, _) => y.1 && bD) true ≤
                  (((OracleComp.interpret (memoize fun _ => S.distHDS)
                    (S.baseSig.verify pkstar
                      (S.encodeConfirmMsg μstar (⟨pkstar, ek_s⟩, (keys v).1) σstar) σtilde)).run
                      cacheDS').map fun (bD, _) => bD) true := by
                intro ⟨bW, _⟩
                cases bW
                · simp [PMF.map_apply]
                · rfl
              calc ∑' y, ((OracleComp.interpret (memoize fun _ => S.distHMLaw)
                      (S.wsVerifyPub μstar (⟨pkstar, ek_s⟩, (keys v).1) σstar)).run st'.cacheHM) y *
                    (((OracleComp.interpret (memoize fun _ => S.distHDS)
                      (S.baseSig.verify pkstar
                        (S.encodeConfirmMsg μstar (⟨pkstar, ek_s⟩, (keys v).1) σstar) σtilde)).run
                        cacheDS').map fun (bD, _) => y.1 && bD) true
                  ≤ ∑' y, ((OracleComp.interpret (memoize fun _ => S.distHMLaw)
                      (S.wsVerifyPub μstar (⟨pkstar, ek_s⟩, (keys v).1) σstar)).run st'.cacheHM) y *
                    (((OracleComp.interpret (memoize fun _ => S.distHDS)
                      (S.baseSig.verify pkstar
                        (S.encodeConfirmMsg μstar (⟨pkstar, ek_s⟩, (keys v).1) σstar)
                        σtilde)).run cacheDS').map fun (bD, _) => bD) true :=
                    tsum_le_tsum fun y => by gcongr; exact hstep y
                _ = (∑' y, ((OracleComp.interpret (memoize fun _ => S.distHMLaw)
                      (S.wsVerifyPub μstar (⟨pkstar, ek_s⟩, (keys v).1) σstar)).run
                        st'.cacheHM) y) *
                    (((OracleComp.interpret (memoize fun _ => S.distHDS)
                      (S.baseSig.verify pkstar
                        (S.encodeConfirmMsg μstar (⟨pkstar, ek_s⟩, (keys v).1) σstar)
                        σtilde)).run cacheDS').map fun (bD, _) => bD) true :=
                  ENNReal.tsum_mul_right
                _ = (((OracleComp.interpret (memoize fun _ => S.distHDS)
                      (S.baseSig.verify pkstar
                        (S.encodeConfirmMsg μstar (⟨pkstar, ek_s⟩, (keys v).1) σstar)
                        σtilde)).run cacheDS').map fun (bD, _) => bD) true := by
                    rw [PMF.tsum_coe, one_mul]
            · simp
          · rw [PMF.mem_support_iff, not_not] at hx
            simp [hx]

/-- **Theorem 2 (`thm:unforge`, L473–504)**: If the underlying signature scheme `DS` is
EUF-CMA secure, then the publicly-verifiable withdrawable core of Algorithms 8–12 is
unforgeable under insider corruption in the random-oracle model:
`Adv^{EUF-CMA-ic}_{WS}(A) ≤ Adv^{EUF-CMA}_{DS}(B) + qW * ε_zk + qW * (qHM + qW) / 2^α`. -/
theorem publicCore_eufCmaIc_le
    [BEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    [LawfulBEq (CoreHashQuery Msg Comm (FullPK SigPK EK))]
    [BEq QDS] [DecidableEq CoreSig] [DecidableEq Msg] [DecidableEq BaseMsg]
    (S : PublicCoreScheme PP SigPK SigSK EK DK Msg Comm CoreSig BaseMsg BaseSig QDS RDS Digest)
    (A : EufIcAdversary m PP (FullPK SigPK EK) (FullSK SigPK SigSK EK DK) Msg Comm CoreSig
      BaseSig Digest QDS RDS)
    (s v : Fin m) (hsv : s ≠ v) {α qW qC qHM : ℕ} {ε_zk : ℝ≥0}
    (hEnt : S.HasCommitmentMinEntropy α)
    (hSim : S.HasWitnessFreeSim ε_zk)
    (hA : A.QueryBounded qW qC qHM) :
    (eufCmaIcAdv S A s v : ℝ) ≤
      (baseEufCmaAdv S.setup S.baseSig S.distHDS (unforgeReduction S A s v) : ℝ) +
      (qW : ℝ) * (ε_zk : ℝ) +
      ((qW * (qHM + qW) : ℕ) : ℝ) / (2 : ℝ) ^ α := by
  let g₀ := eufCmaIcGame S A s v
  let gHalf := eufIcGameWith S A s v fun keys μ cache =>
    S.wSignOverwrite false (keys s).2 ((keys s).1, (keys v).1) μ cache
  let g₁ := eufIcGameWith S A s v fun keys μ cache =>
    S.wSignSimOverwrite ((keys s).1, (keys v).1) μ cache
  have h0Half : CloseTo g₀ gHalf ((qW * (qHM + qW) : ℕ) * ((2 : ℝ≥0∞) ^ α)⁻¹) := by
    dsimp only [g₀, gHalf]
    rw [eufCmaIcGame_eq, eufIcGameWith_eq, eufIcGameWith_eq]
    refine CloseTo.bind_right S.setup fun pp hpp => ?_
    refine CloseTo.bind_right (PMF.iid (S.keyGen pp) m) fun keys hkeys => ?_
    have hks : keys s ∈ (S.keyGen pp).support :=
      (PMF.mem_support_iid_iff _ _).mp hkeys s
    have hkv : keys v ∈ (S.keyGen pp).support :=
      (PMF.mem_support_iid_iff _ _).mp hkeys v
    exact (closeTo_eufIc_lazy_overwrite S A pp keys s v
      (fun μ w => hEnt.bound pp hpp (keys s) hks (keys v) hkv false μ w) hA).bind_left _
  have hHalf1 : CloseTo gHalf g₁ (qW * (ε_zk : ℝ≥0∞)) := by
    dsimp only [gHalf, g₁]
    rw [eufIcGameWith_eq, eufIcGameWith_eq]
    refine CloseTo.bind_right S.setup fun pp hpp => ?_
    refine CloseTo.bind_right (PMF.iid (S.keyGen pp) m) fun keys hkeys => ?_
    have hks : keys s ∈ (S.keyGen pp).support :=
      (PMF.mem_support_iid_iff _ _).mp hkeys s
    have hkv : keys v ∈ (S.keyGen pp).support :=
      (PMF.mem_support_iid_iff _ _).mp hkeys v
    exact (closeTo_eufIc_overwrite_sim S A pp keys s v
      (fun μ => hSim.closeTo pp hpp (keys s) hks (keys v) hkv false μ) hA).bind_left _
  have h01 : CloseTo g₀ g₁ ((qW * (qHM + qW) : ℕ) * ((2 : ℝ≥0∞) ^ α)⁻¹ + qW * (ε_zk : ℝ≥0∞)) :=
    h0Half.trans hHalf1
  have hneTop1 : ((qW * (qHM + qW) : ℕ) : ℝ≥0∞) * ((2 : ℝ≥0∞) ^ α)⁻¹ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (ENNReal.inv_ne_top.mpr (pow_ne_zero α (by norm_num)))
  have hneTop2 : (qW : ℝ≥0∞) * (ε_zk : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) ENNReal.coe_ne_top
  have hstep := succProb_le_of_closeTo (ENNReal.add_ne_top.mpr ⟨hneTop1, hneTop2⟩) h01
  have hg1 : (Game.succProbability g₁ : ℝ) ≤
      (baseEufCmaAdv S.setup S.baseSig S.distHDS (unforgeReduction S A s v) : ℝ) := by
    exact_mod_cast g1_le_baseEufCmaAdv S A s v hsv
  rw [ENNReal.toReal_add hneTop1 hneTop2, toReal_mul_inv_two_pow, ENNReal.toReal_mul,
    ENNReal.toReal_natCast, ENNReal.coe_toReal] at hstep
  rw [eufCmaIcAdv_eq]
  change (Game.succProbability g₀ : ℝ) ≤ _
  linarith

end Theorem2

end Papers.arxiv_2607_05831
