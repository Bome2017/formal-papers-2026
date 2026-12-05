module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastian Schmidt, Juha Harviainen,
   Corentin Moumard, Aleksandr Politov, Francisco Sena, Alexandru I. Tomescu, "Computing
   Ultrabubbles in Linear Time by Reduction to Weak Superbubbles in the Double Covering Graph",
   arXiv:2605.13074, https://arxiv.org/abs/2605.13074. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2605_13074.LinearSuperbubbles.FeedbackArcPure
public import Papers.arxiv_2605_13074.LinearSuperbubbles.SCCExtractSteps
import CslibFrontier.Tactic.Realize
import Mathlib.Tactic.Linarith

/-!
# Engine 3b Word-RAM Steps (Passes 7–8): Topological DP Tables

Implements and certifies the two `O(n + m)` topological DP passes of Engine 3b when `M_off` is
acyclic with topological ordering `topo` (`IsTopoOrderOff M γ topo`):

7. `dpMaxI1Prog`: forward topological push computing `IsMaxI1Table M γ`.
8. `dpMaxMinJProg`: reverse topological pull computing `IsMaxJ1Table M γ` and `IsMinJTable M γ`.

## Main definitions

* `Papers.«arxiv-2605.13074».dpMaxI1Prog`, `Papers.«arxiv-2605.13074».dpMaxMinJProg`.

## Main results

* `Papers.«arxiv-2605.13074».dpMaxI1_spec`, `Papers.«arxiv-2605.13074».dpMaxMinJ_spec`.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

/-! ### Pass 7: Forward topological DP `dpMaxI1Prog` -/

/-- Single arc relaxation step propagating forward `maxI1` values in `M_off`. -/
def dpMaxI1ArcStep : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((offEdgeB, maxI1B), val), (j, jEnd)) => do
    let v ← Memory.read (offEdgeB + j)
    let mv ← Memory.read (maxI1B + v)
    if mv < val then
      Memory.write (maxI1B + v) val
      pure (j + 1, jEnd)
    else
      pure (j + 1, jEnd)

/-- Realization precondition for `dpMaxI1ArcStep`. -/
@[expose] def dpMaxI1ArcSafe (w : ℕ) (d : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) : Prop :=
  let (((offEdgeB, maxI1B), _val), (j, _jEnd)) := d
  Fits w (offEdgeB + j) ∧ Fits w (maxI1B + s.mem (offEdgeB + j)) ∧ Fits w (j + 1)

theorem dpMaxI1ArcStep_realizes :
    Realizes .exact dpMaxI1ArcStep (WordEncoding.encode (α := ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) dpMaxI1ArcSafe (fun _ _ => 0) := by
  unfold dpMaxI1ArcStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨oeB, miB⟩, val⟩, ⟨j, jEnd⟩⟩
    dsimp only [dpMaxI1ArcSafe] at h ⊢
    first | exact h.1 | exact h.2.1 | exact h.2.2)

theorem memoryCost_dpMaxI1ArcStep_le (x : ((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) (s : Memory.State) :
    1 ≤ memoryCost (dpMaxI1ArcStep x) s ∧ memoryCost (dpMaxI1ArcStep x) s ≤ 3 := by
  rcases x with ⟨⟨⟨oeB, miB⟩, val⟩, ⟨j, jEnd⟩⟩
  unfold dpMaxI1ArcStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read]
  split_ifs
  · rw [memoryCost_bind', memoryCost_write, memoryCost_pure]; omega
  · rw [memoryCost_pure]; omega

/-- Single topological-order vertex step relaxing outgoing arcs for `maxI1`. -/
def dpMaxI1RowStep : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog ℕ
  | ((((offOffB, offEdgeB), (topoB, cycIdx1B)), maxI1B), t) => do
    let u ← Memory.read (topoB + t)
    let mu ← Memory.read (maxI1B + u)
    let cu ← Memory.read (cycIdx1B + u)
    let val := if mu < cu then cu else mu
    let j0 ← Memory.read (offOffB + u)
    let j1 ← Memory.read (offOffB + u + 1)
    let _ ← boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) dpMaxI1ArcStep
      ((offEdgeB, maxI1B), val) (j1 - j0) (j0, j1)
    pure (t + 1)

/-- Realization precondition for `dpMaxI1RowStep`. -/
@[expose] def dpMaxI1RowSafe (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let ((((offOffB, offEdgeB), (topoB, cycIdx1B)), maxI1B), t) := d
  let u := s.mem (topoB + t)
  let j0 := s.mem (offOffB + u)
  let j1 := s.mem (offOffB + u + 1)
  ∃ n : ℕ, j0 ≤ j1 ∧ Fits w (topoB + t) ∧ Fits w (t + 1) ∧ Fits w (maxI1B + n) ∧
    Fits w (cycIdx1B + u) ∧ Fits w (offOffB + u + 1) ∧ Fits w (offEdgeB + j1) ∧
    u < n ∧ offEdgeB + j1 ≤ maxI1B ∧ (∀ j, j0 ≤ j → j < j1 → s.mem (offEdgeB + j) < n)

theorem dpMaxI1RowStep_realizes :
    Realizes .exact dpMaxI1RowStep (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) dpMaxI1RowSafe (fun _ _ => 0) := by
  unfold dpMaxI1RowStep
  have hpos : ∀ x s, 1 ≤ memoryCost (dpMaxI1ArcStep x) s := fun x s =>
    (memoryCost_dpMaxI1ArcStep_le x s).1
  realize [dpMaxI1ArcStep_realizes, hpos]
  all_goals (
    rcases d with ⟨⟨⟨⟨ooB, oeB⟩, ⟨tB, ciB⟩⟩, miB⟩, t⟩
    dsimp only [dpMaxI1RowSafe] at h ⊢
    obtain ⟨n, hj01, hft, ht1, hfm, hfc, hfo, hfe, hun, hd1, hedge⟩ := h
    first
    | exact hft | exact ht1 | exact hfm.of_le (by omega) | exact hfc
    | exact hfo.of_le (by omega)
    | ( intro _
        set u := s.mem (tB + t)
        set val := if s.mem (miB + u) < s.mem (ciB + u) then s.mem (ciB + u) else s.mem (miB + u)
        have hgo : ∀ (rem j : ℕ) (st : Memory.State),
            j + rem = s.mem (ooB + u + 1) →
            (∀ k, j ≤ k → k < s.mem (ooB + u + 1) → st.mem (oeB + k) < n) →
            whileSafe (fun _ (p : ℕ × ℕ) => p.1 < p.2) dpMaxI1ArcStep dpMaxI1ArcSafe w
              ((oeB, miB), val) rem (j, s.mem (ooB + u + 1)) st := by
          intro rem
          induction rem with
          | zero => intro j st hsum _; unfold whileSafe; dsimp only; omega
          | succ rem ih =>
            intro j st hsum hk_lt
            unfold whileSafe
            have hlt : j < s.mem (ooB + u + 1) := by omega
            rw [ite_eq_left hlt]
            have hv : st.mem (oeB + j) < n := hk_lt j le_rfl hlt
            refine ⟨⟨hfe.of_le (by omega), hfm.of_le (by omega), hfe.of_le (by omega)⟩, ?_⟩
            unfold dpMaxI1ArcStep
            rw [clientResult_bind_read, clientState_bind_read,
              clientResult_bind_read, clientState_bind_read]
            split_ifs
            · rw [clientResult_bind_write, clientState_bind_write,
                clientResult_pure, clientState_pure]
              exact ih (j + 1) _ (by omega) (fun k hk1 hk2 => by
                dsimp only; rw [Function.update_of_ne (by omega)]; exact hk_lt k (by omega) hk2)
            · rw [clientResult_pure, clientState_pure]
              exact ih (j + 1) st (by omega) (fun k hk1 hk2 => hk_lt k (by omega) hk2)
        exact whileSafe_mono (s₁ := dpMaxI1ArcSafe)
          (s₂ := fun w x s_1 =>
            (if s.mem (miB + u) < s.mem (ciB + u) then True else True) ∧
              dpMaxI1ArcSafe w (((oeB, miB), val), x.2.1, x.2.2) s_1)
          (fun _ _ hs => ⟨by simp, hs⟩)
          (hgo (s.mem (ooB + u + 1) - s.mem (ooB + u)) (s.mem (ooB + u)) s (by omega) hedge)))

/-- Forward topological DP pass computing the `IsMaxI1Table` array in `O(n + m)`. -/
@[expose] def dpMaxI1Prog : ((((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) → Memory.Prog ℕ
  | (env, n) => iterate dpMaxI1RowStep env n 0

theorem dpMaxI1Prog_realizes :
    Realizes .exact dpMaxI1Prog (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe dpMaxI1RowStep dpMaxI1RowSafe w d.1 d.2 0 s)
      (fun _ _ => 0) := by
  unfold dpMaxI1Prog
  realize [dpMaxI1RowStep_realizes]
  rcases d with ⟨env, n⟩
  refine iterationSafe_map (step := dpMaxI1RowStep) (safe := dpMaxI1RowSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem dpMaxI1_spec (M : MultiDigraph) (γ : SimpleArcCycle M) {topo : List (Fin M.n)}
    (ht : IsTopoOrderOff M γ topo)
    {w offOffB offEdgeB topoB cycIdx1B maxI1B : ℕ}
    (hdo : offOffB + M.n + 1 ≤ maxI1B) (hde : offEdgeB + (offPairs M γ).length ≤ maxI1B)
    (hdt : topoB + M.n ≤ maxI1B) (hdc : cycIdx1B + M.n ≤ maxI1B)
    (hfit : Fits w (maxI1B + M.n + 1))
    {s : Memory.State} (hfr : maxI1B + M.n ≤ s.frontier)
    (hcsr : CSRAt (offGraph M γ).adj offOffB offEdgeB s.mem)
    (htopo : FinAt topo topoB s.mem)
    (hci : ∀ v : Fin M.n, s.mem (cycIdx1B + v.val) = cycIdx1 γ v)
    (hmi0 : ∀ v : Fin M.n, s.mem (maxI1B + v.val) = 0) :
    let env := (((offOffB, offEdgeB), (topoB, cycIdx1B)), maxI1B)
    let prog := dpMaxI1Prog (env, M.n)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe dpMaxI1RowStep dpMaxI1RowSafe w env M.n 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 5 * M.n + 3 * M.m ∧
    t.frontier = s.frontier ∧
    IsMaxI1Table M γ (fun v => t.mem (maxI1B + v.val)) ∧
    (∀ a, a < maxI1B ∨ maxI1B + M.n ≤ a → t.mem a = s.mem a) := by
  let adjOff : Fin M.n → List (Fin M.n) := (offGraph M γ).adj
  have hm_eq : csrOffset adjOff M.n = (offPairs M γ).length :=
    csrOffset_adjFromPairs_full (offPairs M γ)
  have hm_le : (offPairs M γ).length ≤ M.m := length_offPairs_le M γ
  have hcyc_le : ∀ v : Fin M.n, cycIdx1 γ v ≤ γ.len := fun v => by
    by_cases hpos : 0 < cycIdx1 γ v
    · obtain ⟨i, _, hi⟩ := (cycIdx1_pos_iff γ v).mp hpos; have := i.isLt; omega
    · omega
  have hlen_le_n : γ.len ≤ M.n := by
    have := Fintype.card_le_of_injective γ.verts γ.verts_inj
    simpa [Fintype.card_fin] using this
  let env := (((offOffB, offEdgeB), (topoB, cycIdx1B)), maxI1B)
  have hrow : ∀ (u : Fin M.n) (val : ℕ) (st : Memory.State),
      val ≤ γ.len → st.frontier = s.frontier → CSRAt adjOff offOffB offEdgeB st.mem →
      let j0 := csrOffset adjOff u.val
      let j1 := csrOffset adjOff (u.val + 1)
      let prog := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) dpMaxI1ArcStep
        ((offEdgeB, maxI1B), val) (j1 - j0) (j0, j1)
      let tEnd := (Memory.spec 0).clientState st prog
      (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st prog) ∧
      memoryCost prog st ≤ 3 * (adjOff u).length ∧
      tEnd.frontier = s.frontier ∧
      (∀ v : Fin M.n, tEnd.mem (maxI1B + v.val) =
        if v ∈ adjOff u then max (st.mem (maxI1B + v.val)) val else st.mem (maxI1B + v.val)) ∧
      (∀ a, a < maxI1B ∨ maxI1B + M.n ≤ a → tEnd.mem a = st.mem a) := by
    intro u val st hval_le hfr_st hcsr_st
    have hoff_u := csrOffset_succ_fin' adjOff u
    have hj1_le : csrOffset adjOff (u.val + 1) ≤ (offPairs M γ).length :=
      hm_eq ▸ csrOffset_mono adjOff (Nat.succ_le_of_lt u.isLt)
    have hgo_a : ∀ (rem idx : ℕ) (t' : Memory.State),
        idx + rem = (adjOff u).length → t'.frontier = s.frontier →
        CSRAt adjOff offOffB offEdgeB t'.mem →
        (∀ v : Fin M.n, t'.mem (maxI1B + v.val) =
          if v ∈ (adjOff u).take idx then max (st.mem (maxI1B + v.val)) val
          else st.mem (maxI1B + v.val)) →
        (∀ a, a < maxI1B ∨ maxI1B + M.n ≤ a → t'.mem a = st.mem a) →
        let prog := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) dpMaxI1ArcStep
          ((offEdgeB, maxI1B), val) rem (csrOffset adjOff u.val + idx, csrOffset adjOff (u.val + 1))
        let tEnd := (Memory.spec 0).clientState t' prog
        (Memory.spec w).ValidHistory t' ((Memory.spec w).clientHistory t' prog) ∧
        memoryCost prog t' ≤ 3 * rem ∧
        tEnd.frontier = s.frontier ∧
        (∀ v : Fin M.n, tEnd.mem (maxI1B + v.val) =
          if v ∈ adjOff u then max (st.mem (maxI1B + v.val)) val else st.mem (maxI1B + v.val)) ∧
        (∀ a, a < maxI1B ∨ maxI1B + M.n ≤ a → tEnd.mem a = st.mem a) := by
      intro rem
      induction rem with
      | zero =>
        intro idx t' hsum hfr' _ hmv hout'
        have hidx : idx = (adjOff u).length := by omega
        subst hidx
        refine ⟨validHistory_pure _ _ _, by unfold boundedWhile; simp [memoryCost_pure],
          by unfold boundedWhile; rw [clientState_pure]; exact hfr',
          fun v => by
            unfold boundedWhile; rw [clientState_pure]; simpa [List.take_length] using hmv v,
          fun a ha => by unfold boundedWhile; rw [clientState_pure]; exact hout' a ha⟩
      | succ rem ih =>
        intro idx t' hsum hfr' hcsr' hmv hout'
        have hidx_lt : idx < (adjOff u).length := by omega
        have hlt_j : csrOffset adjOff u.val + idx < csrOffset adjOff (u.val + 1) := by omega
        let vF : Fin M.n := (adjOff u)[idx]'hidx_lt
        have hv_mem : t'.mem (offEdgeB + (csrOffset adjOff u.val + idx)) = vF.val := by
          have := hcsr'.2 u idx hidx_lt; simpa [vF, Nat.add_assoc] using this
        have htake_s : (adjOff u).take (idx + 1) = (adjOff u).take idx ++ [vF] :=
          List.take_succ_eq_append_getElem hidx_lt
        let envA := ((offEdgeB, maxI1B), val)
        let stA := (csrOffset adjOff u.val + idx, csrOffset adjOff (u.val + 1))
        have hbw := boundedWhile_succ_true (cond := fun _ (p : ℕ × ℕ) => p.1 < p.2)
          (body := dpMaxI1ArcStep) (g := envA) (n := rem) (a := stA) hlt_j
        have hmc1 : memoryCost (dpMaxI1ArcStep (envA, stA)) t' ≤ 3 :=
          (memoryCost_dpMaxI1ArcStep_le _ _).2
        set t1 := (Memory.spec 0).clientState t' (dpMaxI1ArcStep (envA, stA))
        have hres1 : (Memory.spec 0).clientResult t' (dpMaxI1ArcStep (envA, stA)) =
            (csrOffset adjOff u.val + (idx + 1), csrOffset adjOff (u.val + 1)) := by
          unfold dpMaxI1ArcStep
          rw [clientResult_bind_read, hv_mem, clientResult_bind_read]
          split_ifs
          · rw [clientResult_bind_write, clientResult_pure, Nat.add_assoc]
          · rw [clientResult_pure, Nat.add_assoc]
        have hvh1 : (Memory.spec w).ValidHistory t'
            ((Memory.spec w).clientHistory t' (dpMaxI1ArcStep (envA, stA))) := by
          unfold dpMaxI1ArcStep
          refine validHistory_read_bind (by omega) ?_
          rw [hv_mem]
          refine validHistory_read_bind (by have := vF.isLt; omega) ?_
          split_ifs
          · exact validHistory_write_bind (by have := vF.isLt; omega)
              (hfit.of_le (by omega)) (validHistory_pure _ _ _)
          · exact validHistory_pure _ _ _
        have ht1_fr : t1.frontier = s.frontier := by
          dsimp only [t1]; unfold dpMaxI1ArcStep
          rw [clientState_bind_read, hv_mem, clientState_bind_read]
          split_ifs
          · rw [clientState_bind_write, clientState_pure]; exact hfr'
          · rw [clientState_pure]; exact hfr'
        have ht1_mem : ∀ a, t1.mem a =
            if a = maxI1B + vF.val then max (t'.mem (maxI1B + vF.val)) val else t'.mem a := by
          intro a; dsimp only [t1]; unfold dpMaxI1ArcStep
          rw [clientState_bind_read, hv_mem, clientState_bind_read]
          by_cases hlt : t'.mem (maxI1B + vF.val) < val
          · rw [ite_eq_left hlt, clientState_bind_write, clientState_pure]
            dsimp only
            by_cases ha : a = maxI1B + vF.val
            · subst ha; rw [Function.update_self, ite_eq_left rfl]; omega
            · rw [Function.update_of_ne ha, ite_eq_right ha]
          · rw [ite_eq_right hlt, clientState_pure]
            by_cases ha : a = maxI1B + vF.val
            · subst ha; rw [ite_eq_left rfl]; omega
            · rw [ite_eq_right ha]
        have hcsr1 : CSRAt adjOff offOffB offEdgeB t1.mem :=
          csrAt_of_eqOn hcsr' (le_of_eq hm_eq)
            (fun a _ ha2 => by rw [ht1_mem, ite_eq_right (by omega)])
            (fun a _ ha2 => by rw [ht1_mem, ite_eq_right (by omega)])
        have hmv1 : ∀ v : Fin M.n, t1.mem (maxI1B + v.val) =
            if v ∈ (adjOff u).take (idx + 1) then max (st.mem (maxI1B + v.val)) val
            else st.mem (maxI1B + v.val) := by
          intro v; simp only [ht1_mem, htake_s, List.mem_append, List.mem_singleton]
          by_cases hv : v = vF
          · subst hv; rw [ite_eq_left rfl, ite_eq_left (Or.inr rfl), hmv vF]
            split_ifs <;> omega
          · have hne : maxI1B + v.val ≠ maxI1B + vF.val := fun h => hv (Fin.ext (by omega))
            rw [ite_eq_right hne, hmv v]
            by_cases hm : v ∈ (adjOff u).take idx
            · rw [ite_eq_left hm, ite_eq_left (Or.inl hm)]
            · rw [ite_eq_right hm, ite_eq_right (fun h => h.elim hm hv)]
        have hout1 : ∀ a, a < maxI1B ∨ maxI1B + M.n ≤ a → t1.mem a = st.mem a := fun a ha => by
          rw [ht1_mem, ite_eq_right (by have := vF.isLt; rcases ha with h | h <;> omega)]
          exact hout' a ha
        have hih := ih (idx + 1) t1 (by omega) ht1_fr hcsr1 hmv1 hout1
        refine ⟨by rw [hbw]; exact validHistory_bind_step hvh1 (by rw [hres1]; exact hih.1),
          by rw [hbw, memoryCost_bind', hres1]
             have hmc_ih := hih.2.1; dsimp only [t1, envA, stA] at hmc_ih hmc1 ⊢; omega,
          by rw [hbw, clientState_bind, hres1]; exact hih.2.2.1,
          by rw [hbw, clientState_bind, hres1]; exact hih.2.2.2.1,
          by rw [hbw, clientState_bind, hres1]; exact hih.2.2.2.2⟩
    have h0 := hgo_a (adjOff u).length 0 st (Nat.zero_add _) hfr_st hcsr_st
      (fun v => by simp) (fun _ _ => rfl)
    have hdiff : csrOffset adjOff (u.val + 1) - csrOffset adjOff u.val = (adjOff u).length := by
      omega
    simpa [hdiff] using h0
  have hgo : ∀ (rem step : ℕ) (st : Memory.State),
      step + rem = M.n → st.frontier = s.frontier →
      CSRAt adjOff offOffB offEdgeB st.mem → FinAt topo topoB st.mem →
      (∀ v : Fin M.n, st.mem (cycIdx1B + v.val) = cycIdx1 γ v) →
      (∀ v : Fin M.n, st.mem (maxI1B + v.val) ≤ γ.len) →
      (∀ v u : Fin M.n, u ∈ topo.take step → M.EdgeOff γ.arcSet u v →
        max (st.mem (maxI1B + u.val)) (cycIdx1 γ u) ≤ st.mem (maxI1B + v.val)) →
      (∀ v : Fin M.n, 0 < st.mem (maxI1B + v.val) →
        ∃ u ∈ topo.take step, M.EdgeOff γ.arcSet u v ∧
          st.mem (maxI1B + v.val) ≤ max (st.mem (maxI1B + u.val)) (cycIdx1 γ u)) →
      (∀ a, a < maxI1B ∨ maxI1B + M.n ≤ a → st.mem a = s.mem a) →
      let prog := iterate dpMaxI1RowStep env rem step
      let tEnd := (Memory.spec 0).clientState st prog
      iterationSafe dpMaxI1RowStep dpMaxI1RowSafe w env rem step st ∧
      (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st prog) ∧
      memoryCost prog st ≤ 5 * rem + 3 * (M.m - outDegreeSum adjOff (topo.take step)) ∧
      tEnd.frontier = s.frontier ∧
      IsMaxI1Table M γ (fun v => tEnd.mem (maxI1B + v.val)) ∧
      (∀ a, a < maxI1B ∨ maxI1B + M.n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro step st hsum hfr_st _ _ _ hle hcomp hsound hout
      have hst : step = M.n := by omega
      subst hst
      have htk : topo.take M.n = topo := List.take_of_length_le (by rw [ht.length_eq])
      have htab : IsMaxI1Table M γ (fun v => st.mem (maxI1B + v.val)) :=
        isMaxI1Table_of_recurrence ht fun v =>
          ⟨hle v, fun u huv => hcomp v u (by rw [htk]; exact ht.mem_all u) huv,
            fun hpos => let ⟨u, _, huv, hle'⟩ := hsound v hpos; ⟨u, huv, hle'⟩⟩
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure]; omega,
        by unfold iterate; rw [clientState_pure]; exact hfr_st,
        by unfold iterate; rw [clientState_pure]; exact htab,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro step st hsum hfr_st hcsr_st htopo_st hci_st hle hcomp hsound hout
      have hst_lt : step < topo.length := by rw [ht.length_eq]; omega
      let uF : Fin M.n := topo[step]'hst_lt
      have hu_mem : st.mem (topoB + step) = uF.val := htopo_st step hst_lt
      have hcu : st.mem (cycIdx1B + uF.val) = cycIdx1 γ uF := hci_st uF
      have hj0 : st.mem (offOffB + uF.val) = csrOffset adjOff uF.val :=
        hcsr_st.1 uF.val (le_of_lt uF.isLt)
      have hj1 : st.mem (offOffB + uF.val + 1) = csrOffset adjOff (uF.val + 1) := by
        have := hcsr_st.1 (uF.val + 1) (Nat.succ_le_of_lt uF.isLt)
        simpa [Nat.add_assoc] using this
      have hoff_u := csrOffset_succ_fin' adjOff uF
      have hj1_le : csrOffset adjOff (uF.val + 1) ≤ (offPairs M γ).length :=
        hm_eq ▸ csrOffset_mono adjOff (Nat.succ_le_of_lt uF.isLt)
      set val := if st.mem (maxI1B + uF.val) < cycIdx1 γ uF then cycIdx1 γ uF
        else st.mem (maxI1B + uF.val)
      have hval_eq : val = max (st.mem (maxI1B + uF.val)) (cycIdx1 γ uF) := by
        dsimp only [val]; split_ifs <;> omega
      have hval_le : val ≤ γ.len := by have := hle uF; have := hcyc_le uF; omega
      have hrs := hrow uF val st hval_le hfr_st hcsr_st
      set bw := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) dpMaxI1ArcStep
        ((offEdgeB, maxI1B), val) (csrOffset adjOff (uF.val + 1) - csrOffset adjOff uF.val)
        (csrOffset adjOff uF.val, csrOffset adjOff (uF.val + 1))
      set t1 := (Memory.spec 0).clientState st bw
      have hres1 : (Memory.spec 0).clientResult st (dpMaxI1RowStep (env, step)) = step + 1 := by
        unfold dpMaxI1RowStep
        rw [clientResult_bind_read, hu_mem, clientResult_bind_read, clientResult_bind_read, hcu,
          clientResult_bind_read, hj0, clientResult_bind_read, hj1, clientResult_bind,
          clientResult_pure]
      have hst1 : (Memory.spec 0).clientState st (dpMaxI1RowStep (env, step)) = t1 := by
        unfold dpMaxI1RowStep
        rw [clientState_bind_read, hu_mem, clientState_bind_read, clientState_bind_read, hcu,
          clientState_bind_read, hj0, clientState_bind_read, hj1, clientState_bind,
          clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory st
          ((Memory.spec w).clientHistory st (dpMaxI1RowStep (env, step))) := by
        unfold dpMaxI1RowStep
        refine validHistory_read_bind (by omega) ?_
        rw [hu_mem]
        refine validHistory_read_bind (by have := uF.isLt; omega) ?_
        refine validHistory_read_bind (by have := uF.isLt; omega) ?_
        rw [hcu]
        refine validHistory_read_bind (by have := uF.isLt; omega) ?_
        rw [hj0]
        refine validHistory_read_bind (by have := uF.isLt; omega) ?_
        rw [hj1]
        exact validHistory_bind_step hrs.1 (validHistory_pure _ _ _)
      have hmc1 : memoryCost (dpMaxI1RowStep (env, step)) st ≤ 5 + 3 * (adjOff uF).length := by
        unfold dpMaxI1RowStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_mem,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hcu,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hj0,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hj1,
          memoryCost_bind', memoryCost_pure]
        have h2 : memoryCost bw st ≤ 3 * (adjOff uF).length := hrs.2.1
        dsimp only [bw, val] at h2; omega
      have hsafe1 : dpMaxI1RowSafe w (env, step) st := by
        dsimp only [dpMaxI1RowSafe, env]; rw [hu_mem, hj0, hj1]
        refine ⟨M.n, by omega, hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by have := uF.isLt; omega),
          hfit.of_le (by have := uF.isLt; omega), hfit.of_le (by omega), uF.isLt, by omega,
          fun j hj1' hj2' => ?_⟩
        have hidx_lt : j - csrOffset adjOff uF.val < (adjOff uF).length := by omega
        have heq := hcsr_st.2 uF (j - csrOffset adjOff uF.val) hidx_lt
        have hj_eq : offEdgeB + csrOffset adjOff uF.val + (j - csrOffset adjOff uF.val) =
            offEdgeB + j := by omega
        rw [hj_eq] at heq; rw [heq]; exact ((adjOff uF)[j - csrOffset adjOff uF.val]'hidx_lt).isLt
      have hcsr1 : CSRAt adjOff offOffB offEdgeB t1.mem :=
        csrAt_of_eqOn hcsr_st (le_of_eq hm_eq)
          (fun a _ ha2 => hrs.2.2.2.2 a (Or.inl (by omega)))
          (fun a _ ha2 => hrs.2.2.2.2 a (Or.inl (by omega)))
      have htopo1 : FinAt topo topoB t1.mem := fun q hq => by
        rw [hrs.2.2.2.2 _ (Or.inl (by rw [ht.length_eq] at hq; omega))]; exact htopo_st q hq
      have hci1 : ∀ v : Fin M.n, t1.mem (cycIdx1B + v.val) = cycIdx1 γ v := fun v => by
        rw [hrs.2.2.2.2 _ (Or.inl (by have := v.isLt; omega))]; exact hci_st v
      have htake_s : topo.take (step + 1) = topo.take step ++ [uF] :=
        List.take_succ_eq_append_getElem hst_lt
      have hidx_uF : topo.idxOf uF = step := List.Nodup.idxOf_getElem ht.nodup step hst_lt
      have hpres_take : ∀ x ∈ topo.take (step + 1),
          t1.mem (maxI1B + x.val) = st.mem (maxI1B + x.val) := by
        intro x hx
        rw [hrs.2.2.2.1 x]
        have hx_not : x ∉ adjOff uF := by
          intro hmem
          have hedge : M.EdgeOff γ.arcSet uF x := (edge_offGraph_iff M γ uF x).mp hmem
          have hlt := ht.edge_lt uF x hedge
          obtain ⟨k, hk_lt, hkeq⟩ := List.mem_iff_getElem.mp hx
          rw [List.length_take] at hk_lt; rw [List.getElem_take] at hkeq
          have hidx_x : topo.idxOf x = k := by
            rw [← hkeq]; exact List.Nodup.idxOf_getElem ht.nodup k (by omega)
          omega
        rw [ite_eq_right hx_not]
      have hle1 : ∀ v : Fin M.n, t1.mem (maxI1B + v.val) ≤ γ.len := fun v => by
        rw [hrs.2.2.2.1 v]; have := hle v; split_ifs <;> omega
      have hcomp1 : ∀ v x : Fin M.n, x ∈ topo.take (step + 1) → M.EdgeOff γ.arcSet x v →
          max (t1.mem (maxI1B + x.val)) (cycIdx1 γ x) ≤ t1.mem (maxI1B + v.val) := by
        intro v x hx hxv
        rw [hpres_take x hx, hrs.2.2.2.1 v]
        rw [htake_s, List.mem_append, List.mem_singleton] at hx
        rcases hx with hx_old | rfl
        · have := hcomp v x hx_old hxv; split_ifs <;> omega
        · have hv_adj : v ∈ adjOff uF := (edge_offGraph_iff M γ uF v).mpr hxv
          rw [ite_eq_left hv_adj, hval_eq]; omega
      have hsound1 : ∀ v : Fin M.n, 0 < t1.mem (maxI1B + v.val) →
          ∃ x ∈ topo.take (step + 1), M.EdgeOff γ.arcSet x v ∧
            t1.mem (maxI1B + v.val) ≤ max (t1.mem (maxI1B + x.val)) (cycIdx1 γ x) := by
        intro v hpos
        rw [hrs.2.2.2.1 v] at hpos ⊢
        by_cases hv_adj : v ∈ adjOff uF
        · rw [ite_eq_left hv_adj] at hpos ⊢
          by_cases hgt : st.mem (maxI1B + v.val) ≤ val
          · refine ⟨uF, by rw [htake_s]; simp, (edge_offGraph_iff M γ uF v).mp hv_adj, ?_⟩
            rw [hpres_take uF (by rw [htake_s]; simp), ← hval_eq]; omega
          · obtain ⟨x, hx_old, hxv, hle_x⟩ := hsound v (by omega)
            have hx_new : x ∈ topo.take (step + 1) := by rw [htake_s]; simp [hx_old]
            refine ⟨x, hx_new, hxv, ?_⟩
            rw [hpres_take x hx_new]; omega
        · rw [ite_eq_right hv_adj] at hpos ⊢
          obtain ⟨x, hx_old, hxv, hle_x⟩ := hsound v hpos
          have hx_new : x ∈ topo.take (step + 1) := by rw [htake_s]; simp [hx_old]
          refine ⟨x, hx_new, hxv, ?_⟩
          rw [hpres_take x hx_new]; exact hle_x
      have hout1 : ∀ a, a < maxI1B ∨ maxI1B + M.n ≤ a → t1.mem a = s.mem a := fun a ha =>
        (hrs.2.2.2.2 a ha).trans (hout a ha)
      have hdeg_s : outDegreeSum adjOff (topo.take (step + 1)) =
          outDegreeSum adjOff (topo.take step) + (adjOff uF).length := by
        rw [htake_s, outDegreeSum_append]; simp [outDegreeSum]
      have hdeg_le : outDegreeSum adjOff (topo.take (step + 1)) ≤ M.m := by
        have := outDegreeSum_le_csrOffset adjOff
          (ht.nodup.sublist (List.take_sublist (step + 1) topo))
        omega
      have hih := ih (step + 1) t1 (by omega) hrs.2.2.1 hcsr1 htopo1 hci1 hle1 hcomp1 hsound1 hout1
      refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
        validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2⟩
  have hres := hgo M.n 0 s (Nat.zero_add _) rfl hcsr htopo hci (fun v => by rw [hmi0 v]; omega)
    (fun _ _ h => by simp at h) (fun v h => by rw [hmi0 v] at h; omega) (fun _ _ => rfl)
  simpa [dpMaxI1Prog, outDegreeSum] using hres

/-! ### Pass 8: Reverse topological DP `dpMaxMinJProg` -/

/-- Single arc pull step updating reverse `maxJ1` and `minJ` tables in `M_off`. -/
def dpMaxMinJArcStep :
    ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)) → Memory.Prog ((ℕ × ℕ) × (ℕ × ℕ))
  | (((offEdgeB, cycIdx1B), (maxJ1B, minJB)), ((j, jEnd), (bMax, bMin))) => do
    let v ← Memory.read (offEdgeB + j)
    let cv ← Memory.read (cycIdx1B + v)
    let mv ← Memory.read (maxJ1B + v)
    let nv ← Memory.read (minJB + v)
    let cMax := if mv < cv then cv else mv
    let bMax' := if bMax < cMax then cMax else bMax
    let cMin := if 0 < cv then (if nv < cv - 1 then nv else cv - 1) else nv
    let bMin' := if cMin < bMin then cMin else bMin
    pure ((j + 1, jEnd), (bMax', bMin'))

/-- Realization precondition for `dpMaxMinJArcStep`. -/
@[expose] def dpMaxMinJArcSafe (w : ℕ) (d : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ)))
    (s : Memory.State) : Prop :=
  let (((offEdgeB, cycIdx1B), (maxJ1B, minJB)), ((j, _jEnd), _)) := d
  let v := s.mem (offEdgeB + j)
  Fits w (offEdgeB + j) ∧ Fits w (cycIdx1B + v) ∧ Fits w (maxJ1B + v) ∧
  Fits w (minJB + v) ∧ Fits w (j + 1)

theorem dpMaxMinJArcStep_realizes :
    Realizes .exact dpMaxMinJArcStep
      (WordEncoding.encode (α := ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))))
      (WordEncoding.encode (α := (ℕ × ℕ) × (ℕ × ℕ))) dpMaxMinJArcSafe (fun _ _ => 0) := by
  unfold dpMaxMinJArcStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨oeB, ciB⟩, ⟨mjB, njB⟩⟩, ⟨⟨j, jEnd⟩, ⟨bMax, bMin⟩⟩⟩
    dsimp only [dpMaxMinJArcSafe] at *
    obtain ⟨h1, h2, h3, h4, h5⟩ := h
    first | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | omega)

theorem memoryCost_dpMaxMinJArcStep_le
    (x : ((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) (s : Memory.State) :
    1 ≤ memoryCost (dpMaxMinJArcStep x) s ∧ memoryCost (dpMaxMinJArcStep x) s ≤ 4 := by
  rcases x with ⟨⟨⟨oeB, ciB⟩, ⟨mjB, njB⟩⟩, ⟨⟨j, jEnd⟩, ⟨bMax, bMin⟩⟩⟩
  unfold dpMaxMinJArcStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, memoryCost_pure]
  omega

/-- Single reverse-topological vertex step updating `maxJ1` and `minJ` tables. -/
def dpMaxMinJRowStep : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ → Memory.Prog ℕ
  | ((((offOffB, offEdgeB), (topoB, cycIdx1B)), ((maxJ1B, minJB), (n, len))), t) => do
    let u ← Memory.read (topoB + (n - 1 - t))
    let j0 ← Memory.read (offOffB + u)
    let j1 ← Memory.read (offOffB + u + 1)
    let (_, (bMax, bMin)) ← boundedWhile (fun _ (p : (ℕ × ℕ) × (ℕ × ℕ)) => p.1.1 < p.1.2)
      dpMaxMinJArcStep ((offEdgeB, cycIdx1B), (maxJ1B, minJB)) (j1 - j0) ((j0, j1), (0, len))
    Memory.write (maxJ1B + u) bMax
    Memory.write (minJB + u) bMin
    pure (t + 1)

/-- Realization precondition for `dpMaxMinJRowStep`. -/
@[expose] def dpMaxMinJRowSafe (w : ℕ)
    (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ) (s : Memory.State) : Prop :=
  let ((((offOffB, offEdgeB), (topoB, cycIdx1B)), ((maxJ1B, minJB), (n, _len))), t) := d
  let u := s.mem (topoB + (n - 1 - t))
  let j0 := s.mem (offOffB + u)
  let j1 := s.mem (offOffB + u + 1)
  t < n ∧ j0 ≤ j1 ∧ Fits w (topoB + n) ∧ Fits w (offOffB + u + 1) ∧ Fits w (offEdgeB + j1) ∧
  Fits w (cycIdx1B + n) ∧ Fits w (maxJ1B + n) ∧ Fits w (minJB + n) ∧
  u < n ∧ (∀ j, j0 ≤ j → j < j1 → s.mem (offEdgeB + j) < n)

theorem dpMaxMinJRowStep_realizes :
    Realizes .exact dpMaxMinJRowStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ))
      (WordEncoding.encode (α := ℕ)) dpMaxMinJRowSafe (fun _ _ => 0) := by
  unfold dpMaxMinJRowStep
  have hpos : ∀ x s, 1 ≤ memoryCost (dpMaxMinJArcStep x) s := fun x s =>
    (memoryCost_dpMaxMinJArcStep_le x s).1
  realize [dpMaxMinJArcStep_realizes, hpos]
  all_goals (
    rcases d with ⟨⟨⟨⟨ooB, oeB⟩, ⟨tB, ciB⟩⟩, ⟨⟨mjB, njB⟩, ⟨n, len⟩⟩⟩, t⟩
    dsimp only [dpMaxMinJRowSafe] at h ⊢
    obtain ⟨htn, hj01, hft, hfo, hfe, hfc, hfmj, hfnj, hun, hedge⟩ := h
    first
    | exact hft.of_le (by omega) | exact hfo.of_le (by omega)
    | exact hfmj.of_le (by omega) | exact hfnj.of_le (by omega) | omega
    | ( intro _
        set u := s.mem (tB + (n - 1 - t))
        have hgo : ∀ (rem j bMax bMin : ℕ),
            s.mem (ooB + u) ≤ j → j + rem = s.mem (ooB + u + 1) →
            whileSafe (fun _ (p : (ℕ × ℕ) × (ℕ × ℕ)) => p.1.1 < p.1.2)
              dpMaxMinJArcStep dpMaxMinJArcSafe w
              ((oeB, ciB), (mjB, njB)) rem ((j, s.mem (ooB + u + 1)), (bMax, bMin)) s := by
          intro rem
          induction rem with
          | zero => intro j _ _ _ hsum; unfold whileSafe; dsimp only; omega
          | succ rem ih =>
            intro j bMax bMin hge hsum
            unfold whileSafe
            have hlt : j < s.mem (ooB + u + 1) := by omega
            rw [ite_eq_left hlt]
            have hv : s.mem (oeB + j) < n := hedge j hge hlt
            refine ⟨⟨hfe.of_le (by omega), hfc.of_le (by omega), hfmj.of_le (by omega),
              hfnj.of_le (by omega), hfe.of_le (by omega)⟩, ?_⟩
            unfold dpMaxMinJArcStep
            rw [clientResult_bind_read, clientState_bind_read,
              clientResult_bind_read, clientState_bind_read,
              clientResult_bind_read, clientState_bind_read,
              clientResult_bind_read, clientState_bind_read,
              clientResult_pure, clientState_pure]
            exact ih (j + 1) _ _ (by omega) (by omega)
        exact whileSafe_mono (s₁ := dpMaxMinJArcSafe)
          (s₂ := fun w x s => dpMaxMinJArcSafe w (((oeB, ciB), (mjB, njB)), x.2) s)
          (fun _ _ hs => hs)
          (hgo (s.mem (ooB + u + 1) - s.mem (ooB + u)) (s.mem (ooB + u)) 0 len
            le_rfl (by omega))))

/-- Reverse topological DP pass computing `IsMaxJ1Table` and `IsMinJTable`. -/
@[expose] def dpMaxMinJProg : ((((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ) → Memory.Prog ℕ
  | (env, n) => iterate dpMaxMinJRowStep env n 0

theorem dpMaxMinJProg_realizes :
    Realizes .exact dpMaxMinJProg
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ((ℕ × ℕ) × (ℕ × ℕ))) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe dpMaxMinJRowStep dpMaxMinJRowSafe w d.1 d.2 0 s)
      (fun _ _ => 0) := by
  unfold dpMaxMinJProg
  realize [dpMaxMinJRowStep_realizes]
  rcases d with ⟨env, n⟩
  refine iterationSafe_map (step := dpMaxMinJRowStep) (safe := dpMaxMinJRowSafe) ?_ ?_ _ _ _ h
  · intro _; rfl
  · intro _ _ hx; exact hx

theorem dpMaxMinJ_spec (M : MultiDigraph) (γ : SimpleArcCycle M) {topo : List (Fin M.n)}
    (ht : IsTopoOrderOff M γ topo)
    {w offOffB offEdgeB topoB cycIdx1B maxJ1B minJB : ℕ}
    (hdo : offOffB + M.n + 1 ≤ maxJ1B) (hde : offEdgeB + (offPairs M γ).length ≤ maxJ1B)
    (hdt : topoB + M.n ≤ maxJ1B) (hdc : cycIdx1B + M.n ≤ maxJ1B)
    (hdj : maxJ1B + M.n ≤ minJB)
    (hfit : Fits w (minJB + M.n + 1))
    {s : Memory.State} (hfr : minJB + M.n ≤ s.frontier)
    (hcsr : CSRAt (offGraph M γ).adj offOffB offEdgeB s.mem)
    (htopo : FinAt topo topoB s.mem)
    (hci : ∀ v : Fin M.n, s.mem (cycIdx1B + v.val) = cycIdx1 γ v) :
    let env := (((offOffB, offEdgeB), (topoB, cycIdx1B)), ((maxJ1B, minJB), (M.n, γ.len)))
    let prog := dpMaxMinJProg (env, M.n)
    let t := (Memory.spec 0).clientState s prog
    iterationSafe dpMaxMinJRowStep dpMaxMinJRowSafe w env M.n 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 5 * M.n + 4 * M.m ∧
    t.frontier = s.frontier ∧
    IsMaxJ1Table M γ (fun v => t.mem (maxJ1B + v.val)) ∧
    IsMinJTable M γ (fun v => t.mem (minJB + v.val)) ∧
    (∀ a, a < maxJ1B ∨ minJB + M.n ≤ a → t.mem a = s.mem a) := by
  let adjOff : Fin M.n → List (Fin M.n) := (offGraph M γ).adj
  have hm_eq : csrOffset adjOff M.n = (offPairs M γ).length :=
    csrOffset_adjFromPairs_full (offPairs M γ)
  have hm_le : (offPairs M γ).length ≤ M.m := length_offPairs_le M γ
  have hcyc_le : ∀ v : Fin M.n, cycIdx1 γ v ≤ γ.len := fun v => by
    by_cases hpos : 0 < cycIdx1 γ v
    · obtain ⟨i, _, hi⟩ := (cycIdx1_pos_iff γ v).mp hpos; have := i.isLt; omega
    · omega
  have hlen_le_n : γ.len ≤ M.n := by
    have := Fintype.card_le_of_injective γ.verts γ.verts_inj
    simpa [Fintype.card_fin] using this
  let env := (((offOffB, offEdgeB), (topoB, cycIdx1B)), ((maxJ1B, minJB), (M.n, γ.len)))
  have hrow : ∀ (u : Fin M.n) (st : Memory.State),
      st.frontier = s.frontier → CSRAt adjOff offOffB offEdgeB st.mem →
      (∀ v : Fin M.n, st.mem (cycIdx1B + v.val) = cycIdx1 γ v) →
      (∀ v ∈ adjOff u, st.mem (maxJ1B + v.val) ≤ γ.len ∧ st.mem (minJB + v.val) ≤ γ.len) →
      let j0 := csrOffset adjOff u.val
      let j1 := csrOffset adjOff (u.val + 1)
      let prog := boundedWhile (fun _ (p : (ℕ × ℕ) × (ℕ × ℕ)) => p.1.1 < p.1.2)
        dpMaxMinJArcStep ((offEdgeB, cycIdx1B), (maxJ1B, minJB)) (j1 - j0) ((j0, j1), (0, γ.len))
      let res := (Memory.spec 0).clientResult st prog
      (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st prog) ∧
      memoryCost prog st ≤ 4 * (adjOff u).length ∧
      (Memory.spec 0).clientState st prog = st ∧
      res.2.1 ≤ γ.len ∧ res.2.2 ≤ γ.len ∧
      (∀ v ∈ adjOff u, max (st.mem (maxJ1B + v.val)) (cycIdx1 γ v) ≤ res.2.1) ∧
      (0 < res.2.1 → ∃ v ∈ adjOff u, res.2.1 ≤ max (st.mem (maxJ1B + v.val)) (cycIdx1 γ v)) ∧
      (∀ v ∈ adjOff u, res.2.2 ≤
        if 0 < cycIdx1 γ v then min (st.mem (minJB + v.val)) (cycIdx1 γ v - 1)
        else st.mem (minJB + v.val)) ∧
      (res.2.2 < γ.len → ∃ v ∈ adjOff u,
        (if 0 < cycIdx1 γ v then min (st.mem (minJB + v.val)) (cycIdx1 γ v - 1)
         else st.mem (minJB + v.val)) ≤ res.2.2) := by
    intro u st hfr_st hcsr_st hci_st hbd
    have hoff_u := csrOffset_succ_fin' adjOff u
    have hj1_le : csrOffset adjOff (u.val + 1) ≤ (offPairs M γ).length :=
      hm_eq ▸ csrOffset_mono adjOff (Nat.succ_le_of_lt u.isLt)
    have hgo_a : ∀ (rem idx bMax bMin : ℕ),
        idx + rem = (adjOff u).length → bMax ≤ γ.len → bMin ≤ γ.len →
        (∀ v ∈ (adjOff u).take idx, max (st.mem (maxJ1B + v.val)) (cycIdx1 γ v) ≤ bMax) →
        (0 < bMax → ∃ v ∈ (adjOff u).take idx,
          bMax ≤ max (st.mem (maxJ1B + v.val)) (cycIdx1 γ v)) →
        (∀ v ∈ (adjOff u).take idx, bMin ≤
          if 0 < cycIdx1 γ v then min (st.mem (minJB + v.val)) (cycIdx1 γ v - 1)
          else st.mem (minJB + v.val)) →
        (bMin < γ.len → ∃ v ∈ (adjOff u).take idx,
          (if 0 < cycIdx1 γ v then min (st.mem (minJB + v.val)) (cycIdx1 γ v - 1)
           else st.mem (minJB + v.val)) ≤ bMin) →
        let prog := boundedWhile (fun _ (p : (ℕ × ℕ) × (ℕ × ℕ)) => p.1.1 < p.1.2)
          dpMaxMinJArcStep ((offEdgeB, cycIdx1B), (maxJ1B, minJB)) rem
          ((csrOffset adjOff u.val + idx, csrOffset adjOff (u.val + 1)), (bMax, bMin))
        let res := (Memory.spec 0).clientResult st prog
        (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st prog) ∧
        memoryCost prog st ≤ 4 * rem ∧
        (Memory.spec 0).clientState st prog = st ∧
        res.2.1 ≤ γ.len ∧ res.2.2 ≤ γ.len ∧
        (∀ v ∈ adjOff u, max (st.mem (maxJ1B + v.val)) (cycIdx1 γ v) ≤ res.2.1) ∧
        (0 < res.2.1 → ∃ v ∈ adjOff u, res.2.1 ≤ max (st.mem (maxJ1B + v.val)) (cycIdx1 γ v)) ∧
        (∀ v ∈ adjOff u, res.2.2 ≤
          if 0 < cycIdx1 γ v then min (st.mem (minJB + v.val)) (cycIdx1 γ v - 1)
          else st.mem (minJB + v.val)) ∧
        (res.2.2 < γ.len → ∃ v ∈ adjOff u,
          (if 0 < cycIdx1 γ v then min (st.mem (minJB + v.val)) (cycIdx1 γ v - 1)
           else st.mem (minJB + v.val)) ≤ res.2.2) := by
      intro rem
      induction rem with
      | zero =>
        intro idx bMax bMin hsum hbm hbn h1 h2 h3 h4
        have hidx : idx = (adjOff u).length := by omega
        subst hidx
        rw [List.take_length] at h1 h2 h3 h4
        refine ⟨validHistory_pure _ _ _, by unfold boundedWhile; simp [memoryCost_pure],
          by unfold boundedWhile; exact clientState_pure _ _,
          by unfold boundedWhile; rw [clientResult_pure]; exact hbm,
          by unfold boundedWhile; rw [clientResult_pure]; exact hbn,
          by unfold boundedWhile; rw [clientResult_pure]; exact h1,
          by unfold boundedWhile; rw [clientResult_pure]; exact h2,
          by unfold boundedWhile; rw [clientResult_pure]; exact h3,
          by unfold boundedWhile; rw [clientResult_pure]; exact h4⟩
      | succ rem ih =>
        intro idx bMax bMin hsum hbm hbn h1 h2 h3 h4
        have hidx_lt : idx < (adjOff u).length := by omega
        have hlt_j : csrOffset adjOff u.val + idx < csrOffset adjOff (u.val + 1) := by omega
        let vF : Fin M.n := (adjOff u)[idx]'hidx_lt
        have hv_mem : st.mem (offEdgeB + (csrOffset adjOff u.val + idx)) = vF.val := by
          have := hcsr_st.2 u idx hidx_lt; simpa [vF, Nat.add_assoc] using this
        have htake_s : (adjOff u).take (idx + 1) = (adjOff u).take idx ++ [vF] :=
          List.take_succ_eq_append_getElem hidx_lt
        have hv_in : vF ∈ adjOff u := List.getElem_mem hidx_lt
        let cMax := if st.mem (maxJ1B + vF.val) < cycIdx1 γ vF then cycIdx1 γ vF
          else st.mem (maxJ1B + vF.val)
        let bMax' := if bMax < cMax then cMax else bMax
        let cMin := if 0 < cycIdx1 γ vF then
          (if st.mem (minJB + vF.val) < cycIdx1 γ vF - 1 then st.mem (minJB + vF.val)
           else cycIdx1 γ vF - 1)
          else st.mem (minJB + vF.val)
        let bMin' := if cMin < bMin then cMin else bMin
        let envA := ((offEdgeB, cycIdx1B), (maxJ1B, minJB))
        let stA := ((csrOffset adjOff u.val + idx, csrOffset adjOff (u.val + 1)), (bMax, bMin))
        have hbw := boundedWhile_succ_true
          (cond := fun _ (p : (ℕ × ℕ) × (ℕ × ℕ)) => p.1.1 < p.1.2)
          (body := dpMaxMinJArcStep) (g := envA) (n := rem) (a := stA) hlt_j
        have hres1 : (Memory.spec 0).clientResult st (dpMaxMinJArcStep (envA, stA)) =
            ((csrOffset adjOff u.val + (idx + 1), csrOffset adjOff (u.val + 1)),
              (bMax', bMin')) := by
          unfold dpMaxMinJArcStep
          rw [clientResult_bind_read, hv_mem, clientResult_bind_read, hci_st vF,
            clientResult_bind_read, clientResult_bind_read, clientResult_pure, Nat.add_assoc]
        have hst1 : (Memory.spec 0).clientState st (dpMaxMinJArcStep (envA, stA)) = st := by
          unfold dpMaxMinJArcStep
          rw [clientState_bind_read, hv_mem, clientState_bind_read, hci_st vF,
            clientState_bind_read, clientState_bind_read, clientState_pure]
        have hvh1 : (Memory.spec w).ValidHistory st
            ((Memory.spec w).clientHistory st (dpMaxMinJArcStep (envA, stA))) := by
          unfold dpMaxMinJArcStep
          refine validHistory_read_bind (by omega) ?_
          rw [hv_mem]
          refine validHistory_read_bind (by have := vF.isLt; omega) ?_
          refine validHistory_read_bind (by have := vF.isLt; omega) ?_
          exact validHistory_read_bind (by have := vF.isLt; omega) (validHistory_pure _ _ _)
        have hmc1 : memoryCost (dpMaxMinJArcStep (envA, stA)) st ≤ 4 :=
          (memoryCost_dpMaxMinJArcStep_le _ _).2
        have hcMax_eq : cMax = max (st.mem (maxJ1B + vF.val)) (cycIdx1 γ vF) := by
          dsimp only [cMax]; split_ifs <;> omega
        have hcMin_eq : cMin = if 0 < cycIdx1 γ vF then
            min (st.mem (minJB + vF.val)) (cycIdx1 γ vF - 1) else st.mem (minJB + vF.val) := by
          dsimp only [cMin]; split_ifs <;> omega
        have hbm' : bMax' ≤ γ.len := by
          have := (hbd vF hv_in).1; have := hcyc_le vF
          dsimp only [bMax', cMax]; split_ifs <;> omega
        have hbn' : bMin' ≤ γ.len := by
          have := (hbd vF hv_in).2; dsimp only [bMin']; split_ifs <;> omega
        have h1' : ∀ v ∈ (adjOff u).take (idx + 1),
            max (st.mem (maxJ1B + v.val)) (cycIdx1 γ v) ≤ bMax' := by
          intro v hv; rw [htake_s, List.mem_append, List.mem_singleton] at hv
          dsimp only [bMax']
          rcases hv with hv_old | rfl
          · have := h1 v hv_old; split_ifs <;> omega
          · rw [← hcMax_eq]; split_ifs <;> omega
        have h2' : 0 < bMax' → ∃ v ∈ (adjOff u).take (idx + 1),
            bMax' ≤ max (st.mem (maxJ1B + v.val)) (cycIdx1 γ v) := by
          intro hpos; dsimp only [bMax'] at hpos ⊢
          split_ifs at hpos ⊢ with hlt
          · exact ⟨vF, by rw [htake_s]; simp, by rw [← hcMax_eq]⟩
          · obtain ⟨v, hv, hle⟩ := h2 hpos
            exact ⟨v, by rw [htake_s]; simp [hv], hle⟩
        have h3' : ∀ v ∈ (adjOff u).take (idx + 1), bMin' ≤
            if 0 < cycIdx1 γ v then min (st.mem (minJB + v.val)) (cycIdx1 γ v - 1)
            else st.mem (minJB + v.val) := by
          intro v hv; rw [htake_s, List.mem_append, List.mem_singleton] at hv
          dsimp only [bMin']
          rcases hv with hv_old | rfl
          · have h3v := h3 v hv_old
            by_cases hcv : 0 < cycIdx1 γ v
            · simp only [hcv, ↓reduceIte] at h3v ⊢; split_ifs <;> omega
            · simp only [hcv, ↓reduceIte] at h3v ⊢; split_ifs <;> omega
          · rw [← hcMin_eq]; split_ifs <;> omega
        have h4' : bMin' < γ.len → ∃ v ∈ (adjOff u).take (idx + 1),
            (if 0 < cycIdx1 γ v then min (st.mem (minJB + v.val)) (cycIdx1 γ v - 1)
             else st.mem (minJB + v.val)) ≤ bMin' := by
          intro hlt; dsimp only [bMin'] at hlt ⊢
          split_ifs at hlt ⊢ with hcmp
          · exact ⟨vF, by rw [htake_s]; simp, by rw [← hcMin_eq]⟩
          · obtain ⟨v, hv, hle⟩ := h4 hlt
            exact ⟨v, by rw [htake_s]; simp [hv], hle⟩
        have hih := ih (idx + 1) bMax' bMin' (by omega) hbm' hbn' h1' h2' h3' h4'
        refine ⟨by rw [hbw]; exact validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.1),
          by rw [hbw, memoryCost_bind', hres1, hst1]
             have hmc_ih := hih.2.1; dsimp only [envA, stA] at hmc_ih hmc1 ⊢; omega,
          by rw [hbw, clientState_bind, hres1, hst1]; exact hih.2.2.1,
          by rw [hbw, clientResult_bind, hres1, hst1]; exact hih.2.2.2.1,
          by rw [hbw, clientResult_bind, hres1, hst1]; exact hih.2.2.2.2.1,
          by rw [hbw, clientResult_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
          by rw [hbw, clientResult_bind, hres1, hst1]; exact hih.2.2.2.2.2.2.1,
          by rw [hbw, clientResult_bind, hres1, hst1]; exact hih.2.2.2.2.2.2.2.1,
          by rw [hbw, clientResult_bind, hres1, hst1]; exact hih.2.2.2.2.2.2.2.2⟩
    have h0 := hgo_a (adjOff u).length 0 0 γ.len (Nat.zero_add _) (Nat.zero_le _) le_rfl
      (fun _ h => by simp at h) (fun h => by omega) (fun _ h => by simp at h) (fun h => by omega)
    have hdiff : csrOffset adjOff (u.val + 1) - csrOffset adjOff u.val = (adjOff u).length := by
      omega
    simpa [hdiff] using h0
  have hgo : ∀ (rem step : ℕ) (st : Memory.State),
      step + rem = M.n → st.frontier = s.frontier →
      CSRAt adjOff offOffB offEdgeB st.mem → FinAt topo topoB st.mem →
      (∀ v : Fin M.n, st.mem (cycIdx1B + v.val) = cycIdx1 γ v) →
      (∀ u ∈ topo.drop (M.n - step),
        st.mem (maxJ1B + u.val) ≤ γ.len ∧ st.mem (minJB + u.val) ≤ γ.len ∧
        (∀ v, M.EdgeOff γ.arcSet u v →
          max (st.mem (maxJ1B + v.val)) (cycIdx1 γ v) ≤ st.mem (maxJ1B + u.val)) ∧
        (0 < st.mem (maxJ1B + u.val) → ∃ v, M.EdgeOff γ.arcSet u v ∧
          st.mem (maxJ1B + u.val) ≤ max (st.mem (maxJ1B + v.val)) (cycIdx1 γ v)) ∧
        (∀ v, M.EdgeOff γ.arcSet u v → st.mem (minJB + u.val) ≤
          if 0 < cycIdx1 γ v then min (st.mem (minJB + v.val)) (cycIdx1 γ v - 1)
          else st.mem (minJB + v.val)) ∧
        (st.mem (minJB + u.val) < γ.len → ∃ v, M.EdgeOff γ.arcSet u v ∧
          (if 0 < cycIdx1 γ v then min (st.mem (minJB + v.val)) (cycIdx1 γ v - 1)
           else st.mem (minJB + v.val)) ≤ st.mem (minJB + u.val))) →
      (∀ a, a < maxJ1B ∨ minJB + M.n ≤ a → st.mem a = s.mem a) →
      let prog := iterate dpMaxMinJRowStep env rem step
      let tEnd := (Memory.spec 0).clientState st prog
      iterationSafe dpMaxMinJRowStep dpMaxMinJRowSafe w env rem step st ∧
      (Memory.spec w).ValidHistory st ((Memory.spec w).clientHistory st prog) ∧
      memoryCost prog st ≤ 5 * rem + 4 * (M.m - outDegreeSum adjOff (topo.drop (M.n - step))) ∧
      tEnd.frontier = s.frontier ∧
      IsMaxJ1Table M γ (fun v => tEnd.mem (maxJ1B + v.val)) ∧
      IsMinJTable M γ (fun v => tEnd.mem (minJB + v.val)) ∧
      (∀ a, a < maxJ1B ∨ minJB + M.n ≤ a → tEnd.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro step st hsum hfr_st _ _ _ hrec hout
      have hst : step = M.n := by omega
      subst hst
      rw [Nat.sub_self, List.drop_zero] at hrec
      have hmax : IsMaxJ1Table M γ (fun v => st.mem (maxJ1B + v.val)) :=
        isMaxJ1Table_of_recurrence ht fun u =>
          let h := hrec u (ht.mem_all u); ⟨h.1, h.2.2.1, h.2.2.2.1⟩
      have hmin : IsMinJTable M γ (fun v => st.mem (minJB + v.val)) :=
        isMinJTable_of_recurrence ht fun u =>
          let h := hrec u (ht.mem_all u); ⟨h.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure]; omega,
        by unfold iterate; rw [clientState_pure]; exact hfr_st,
        by unfold iterate; rw [clientState_pure]; exact hmax,
        by unfold iterate; rw [clientState_pure]; exact hmin,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro step st hsum hfr_st hcsr_st htopo_st hci_st hrec hout
      have hidx_lt : M.n - 1 - step < topo.length := by rw [ht.length_eq]; omega
      let uF : Fin M.n := topo[M.n - 1 - step]'hidx_lt
      have hu_mem : st.mem (topoB + (M.n - 1 - step)) = uF.val := htopo_st _ hidx_lt
      have hj0 : st.mem (offOffB + uF.val) = csrOffset adjOff uF.val :=
        hcsr_st.1 uF.val (le_of_lt uF.isLt)
      have hj1 : st.mem (offOffB + uF.val + 1) = csrOffset adjOff (uF.val + 1) := by
        have := hcsr_st.1 (uF.val + 1) (Nat.succ_le_of_lt uF.isLt)
        simpa [Nat.add_assoc] using this
      have hoff_u := csrOffset_succ_fin' adjOff uF
      have hj1_le : csrOffset adjOff (uF.val + 1) ≤ (offPairs M γ).length :=
        hm_eq ▸ csrOffset_mono adjOff (Nat.succ_le_of_lt uF.isLt)
      have hidx_uF : topo.idxOf uF = M.n - 1 - step :=
        List.Nodup.idxOf_getElem ht.nodup (M.n - 1 - step) hidx_lt
      have hadj_in_drop : ∀ v ∈ adjOff uF, v ∈ topo.drop (M.n - step) := by
        intro v hv
        have hedge : M.EdgeOff γ.arcSet uF v := (edge_offGraph_iff M γ uF v).mp hv
        have hlt := ht.edge_lt uF v hedge
        have hv_lt : topo.idxOf v < topo.length := List.idxOf_lt_length_of_mem (ht.mem_all v)
        have hv_lt' : topo.idxOf v < M.n := by have := ht.length_eq; omega
        refine List.mem_iff_getElem.mpr
          ⟨topo.idxOf v - (M.n - step), by rw [List.length_drop, ht.length_eq]; omega, ?_⟩
        rw [List.getElem_drop]
        have hadd : M.n - step + (topo.idxOf v - (M.n - step)) = topo.idxOf v := by omega
        simp only [hadd]; exact List.getElem_idxOf hv_lt
      have hrs := hrow uF st hfr_st hcsr_st hci_st fun v hv =>
        let h := hrec v (hadj_in_drop v hv); ⟨h.1, h.2.1⟩
      set bw := boundedWhile (fun _ (p : (ℕ × ℕ) × (ℕ × ℕ)) => p.1.1 < p.1.2)
        dpMaxMinJArcStep ((offEdgeB, cycIdx1B), (maxJ1B, minJB))
        (csrOffset adjOff (uF.val + 1) - csrOffset adjOff uF.val)
        ((csrOffset adjOff uF.val, csrOffset adjOff (uF.val + 1)), (0, γ.len))
      set bMax := ((Memory.spec 0).clientResult st bw).2.1
      set bMin := ((Memory.spec 0).clientResult st bw).2.2
      set m1 := Function.update st.mem (maxJ1B + uF.val) bMax
      set t1 : Memory.State := ⟨Function.update m1 (minJB + uF.val) bMin, st.frontier⟩
      have hres1 : (Memory.spec 0).clientResult st (dpMaxMinJRowStep (env, step)) = step + 1 := by
        unfold dpMaxMinJRowStep
        rw [clientResult_bind_read, hu_mem, clientResult_bind_read, hj0,
          clientResult_bind_read, hj1, clientResult_bind, clientResult_bind_write,
          clientResult_bind_write, clientResult_pure]
      have hst1 : (Memory.spec 0).clientState st (dpMaxMinJRowStep (env, step)) = t1 := by
        unfold dpMaxMinJRowStep
        rw [clientState_bind_read, hu_mem, clientState_bind_read, hj0,
          clientState_bind_read, hj1, clientState_bind, hrs.2.2.1, clientState_bind_write,
          clientState_bind_write, clientState_pure]
      have hvh1 : (Memory.spec w).ValidHistory st
          ((Memory.spec w).clientHistory st (dpMaxMinJRowStep (env, step))) := by
        unfold dpMaxMinJRowStep
        have htb_lt : topoB + (M.n - 1 - step) < st.frontier := by clear hrs hrec; omega
        refine validHistory_read_bind htb_lt ?_
        rw [hu_mem]
        refine validHistory_read_bind (by have := uF.isLt; clear hrs hrec; omega) ?_
        rw [hj0]
        refine validHistory_read_bind (by have := uF.isLt; clear hrs hrec; omega) ?_
        rw [hj1]
        refine validHistory_bind_step hrs.1 ?_
        rw [hrs.2.2.1]
        have hbm_le : bMax ≤ γ.len := hrs.2.2.2.1
        have hbn_le : bMin ≤ γ.len := hrs.2.2.2.2.1
        refine validHistory_write_bind (by have := uF.isLt; clear hrs hrec; omega)
          (hfit.of_le (le_trans hbm_le (by clear hrs hrec; omega))) ?_
        exact validHistory_write_bind (by dsimp only; have := uF.isLt; clear hrs hrec; omega)
          (hfit.of_le (le_trans hbn_le (by clear hrs hrec; omega)))
          (validHistory_pure _ _ _)
      have hmc1 : memoryCost (dpMaxMinJRowStep (env, step)) st ≤ 5 + 4 * (adjOff uF).length := by
        unfold dpMaxMinJRowStep
        rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hu_mem,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hj0,
          memoryCost_bind', memoryCost_read, clientResult_read, clientState_read, hj1,
          memoryCost_bind', hrs.2.2.1,
          memoryCost_bind', memoryCost_write, clientState_write,
          memoryCost_bind', memoryCost_write, memoryCost_pure]
        have h2 : memoryCost bw st ≤ 4 * (adjOff uF).length := hrs.2.1
        dsimp only [bw] at h2; omega
      have hsafe1 : dpMaxMinJRowSafe w (env, step) st := by
        dsimp only [dpMaxMinJRowSafe, env]; rw [hu_mem, hj0, hj1]
        refine ⟨by omega, by omega, hfit.of_le (by omega),
          hfit.of_le (by have := uF.isLt; omega), hfit.of_le (by omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega), uF.isLt,
          fun j hj1' hj2' => ?_⟩
        have hidx_lt' : j - csrOffset adjOff uF.val < (adjOff uF).length := by omega
        have heq := hcsr_st.2 uF (j - csrOffset adjOff uF.val) hidx_lt'
        have hj_eq : offEdgeB + csrOffset adjOff uF.val + (j - csrOffset adjOff uF.val) =
            offEdgeB + j := by omega
        rw [hj_eq] at heq; rw [heq]; exact ((adjOff uF)[j - csrOffset adjOff uF.val]'hidx_lt').isLt
      have hcsr1 : CSRAt adjOff offOffB offEdgeB t1.mem :=
        csrAt_of_eqOn hcsr_st (le_of_eq hm_eq)
          (fun a _ ha2 => by dsimp only [t1, m1]; rw [Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)])
          (fun a _ ha2 => by dsimp only [t1, m1]; rw [Function.update_of_ne (by omega),
            Function.update_of_ne (by omega)])
      have htopo1 : FinAt topo topoB t1.mem := fun q hq => by
        dsimp only [t1, m1]
        rw [Function.update_of_ne (by rw [ht.length_eq] at hq; omega),
          Function.update_of_ne (by rw [ht.length_eq] at hq; omega)]
        exact htopo_st q hq
      have hci1 : ∀ v : Fin M.n, t1.mem (cycIdx1B + v.val) = cycIdx1 γ v := fun v => by
        dsimp only [t1, m1]
        rw [Function.update_of_ne (by have := v.isLt; omega),
          Function.update_of_ne (by have := v.isLt; omega)]
        exact hci_st v
      have hdrop_s : topo.drop (M.n - (step + 1)) = uF :: topo.drop (M.n - step) := by
        have hsub : M.n - (step + 1) = M.n - 1 - step := by rw [Nat.add_comm, Nat.sub_sub]
        have hsub2 : M.n - 1 - step + 1 = M.n - step := by clear hrs hrec; omega
        rw [hsub, List.drop_eq_getElem_cons hidx_lt, hsub2]
      have hne_drop : ∀ x ∈ topo.drop (M.n - step), x ≠ uF := by
        intro x hx heq; subst heq
        obtain ⟨k, hk_lt, hkeq⟩ := List.mem_iff_getElem.mp hx
        rw [List.length_drop] at hk_lt; rw [List.getElem_drop] at hkeq
        have hidx_x : topo.idxOf uF = M.n - step + k := by
          rw [← hkeq]; exact List.Nodup.idxOf_getElem ht.nodup _ (by clear hrs hrec; omega)
        clear hrs hrec; omega
      have hpres_ne : ∀ x : Fin M.n, x ≠ uF →
          t1.mem (maxJ1B + x.val) = st.mem (maxJ1B + x.val) ∧
          t1.mem (minJB + x.val) = st.mem (minJB + x.val) := fun x hx => by
        dsimp only [t1, m1]
        exact ⟨by rw [Function.update_of_ne (by have := x.isLt; omega),
            Function.update_of_ne (fun h => hx (Fin.ext (by omega)))],
          by rw [Function.update_of_ne (fun h => hx (Fin.ext (by omega))),
            Function.update_of_ne (by have := uF.isLt; omega)]⟩
      have hrec1 : ∀ u ∈ topo.drop (M.n - (step + 1)),
          t1.mem (maxJ1B + u.val) ≤ γ.len ∧ t1.mem (minJB + u.val) ≤ γ.len ∧
          (∀ v, M.EdgeOff γ.arcSet u v →
            max (t1.mem (maxJ1B + v.val)) (cycIdx1 γ v) ≤ t1.mem (maxJ1B + u.val)) ∧
          (0 < t1.mem (maxJ1B + u.val) → ∃ v, M.EdgeOff γ.arcSet u v ∧
            t1.mem (maxJ1B + u.val) ≤ max (t1.mem (maxJ1B + v.val)) (cycIdx1 γ v)) ∧
          (∀ v, M.EdgeOff γ.arcSet u v → t1.mem (minJB + u.val) ≤
            if 0 < cycIdx1 γ v then min (t1.mem (minJB + v.val)) (cycIdx1 γ v - 1)
            else t1.mem (minJB + v.val)) ∧
          (t1.mem (minJB + u.val) < γ.len → ∃ v, M.EdgeOff γ.arcSet u v ∧
            (if 0 < cycIdx1 γ v then min (t1.mem (minJB + v.val)) (cycIdx1 γ v - 1)
             else t1.mem (minJB + v.val)) ≤ t1.mem (minJB + u.val)) := by
        intro u hu; rw [hdrop_s, List.mem_cons] at hu
        rcases hu with rfl | hu_old
        · have hmax_u : t1.mem (maxJ1B + uF.val) = bMax := by
            dsimp only [t1, m1]
            rw [Function.update_of_ne (by have := uF.isLt; omega), Function.update_self]
          have hmin_u : t1.mem (minJB + uF.val) = bMin := by
            dsimp only [t1, m1]; rw [Function.update_self]
          rw [hmax_u, hmin_u]
          refine ⟨hrs.2.2.2.1, hrs.2.2.2.2.1, fun v huv => ?_, fun hpos => ?_,
            fun v huv => ?_, fun hlt => ?_⟩
          · have hv_adj : v ∈ adjOff uF := (edge_offGraph_iff M γ uF v).mpr huv
            rw [(hpres_ne v (hne_drop v (hadj_in_drop v hv_adj))).1]
            exact hrs.2.2.2.2.2.1 v hv_adj
          · obtain ⟨v, hv_adj, hle⟩ := hrs.2.2.2.2.2.2.1 hpos
            refine ⟨v, (edge_offGraph_iff M γ uF v).mp hv_adj, ?_⟩
            rw [(hpres_ne v (hne_drop v (hadj_in_drop v hv_adj))).1]; exact hle
          · have hv_adj : v ∈ adjOff uF := (edge_offGraph_iff M γ uF v).mpr huv
            rw [(hpres_ne v (hne_drop v (hadj_in_drop v hv_adj))).2]
            exact hrs.2.2.2.2.2.2.2.1 v hv_adj
          · obtain ⟨v, hv_adj, hle⟩ := hrs.2.2.2.2.2.2.2.2 hlt
            refine ⟨v, (edge_offGraph_iff M γ uF v).mp hv_adj, ?_⟩
            rw [(hpres_ne v (hne_drop v (hadj_in_drop v hv_adj))).2]; exact hle
        · have hne_u : u ≠ uF := hne_drop u hu_old
          have hu_pres := hpres_ne u hne_u
          have hvu_ne : ∀ v, M.EdgeOff γ.arcSet u v → v ≠ uF := fun v huv heq => by
            subst heq
            have hlt := ht.edge_lt u uF huv
            obtain ⟨k, hk_lt, hkeq⟩ := List.mem_iff_getElem.mp hu_old
            rw [List.length_drop] at hk_lt; rw [List.getElem_drop] at hkeq
            have hidx_u : topo.idxOf u = M.n - step + k := by
              rw [← hkeq]; exact List.Nodup.idxOf_getElem ht.nodup _ (by clear hrs hrec; omega)
            clear hrs hrec; omega
          have hr := hrec u hu_old
          rw [hu_pres.1, hu_pres.2]
          refine ⟨hr.1, hr.2.1,
            fun v huv => by rw [(hpres_ne v (hvu_ne v huv)).1]; exact hr.2.2.1 v huv,
            fun hpos => let ⟨v, huv, hle⟩ := hr.2.2.2.1 hpos
              ⟨v, huv, by rw [(hpres_ne v (hvu_ne v huv)).1]; exact hle⟩,
            fun v huv => by rw [(hpres_ne v (hvu_ne v huv)).2]; exact hr.2.2.2.2.1 v huv,
            fun hlt => let ⟨v, huv, hle⟩ := hr.2.2.2.2.2 hlt
              ⟨v, huv, by rw [(hpres_ne v (hvu_ne v huv)).2]; exact hle⟩⟩
      have hout1 : ∀ a, a < maxJ1B ∨ minJB + M.n ≤ a → t1.mem a = s.mem a := fun a ha => by
        dsimp only [t1, m1]
        rw [Function.update_of_ne (by have := uF.isLt; rcases ha with h | h <;> omega),
          Function.update_of_ne (by have := uF.isLt; rcases ha with h | h <;> omega)]
        exact hout a ha
      have hdeg_s : outDegreeSum adjOff (topo.drop (M.n - (step + 1))) =
          outDegreeSum adjOff (topo.drop (M.n - step)) + (adjOff uF).length := by
        rw [hdrop_s]; simp [outDegreeSum]; omega
      have hdeg_le : outDegreeSum adjOff (topo.drop (M.n - (step + 1))) ≤ M.m := by
        have := outDegreeSum_le_csrOffset adjOff
          (ht.nodup.sublist (List.drop_sublist (M.n - (step + 1)) topo)); omega
      have hih := ih (step + 1) t1 (by omega) hfr_st hcsr1 htopo1 hci1 hrec1 hout1
      refine ⟨⟨hsafe1, by rw [hres1, hst1]; exact hih.1⟩,
        validHistory_bind_step hvh1 (by rw [hres1, hst1]; exact hih.2.1),
        by unfold iterate; rw [memoryCost_bind', hres1, hst1]; have := hih.2.2.1; omega,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.1,
        by unfold iterate; rw [clientState_bind, hres1, hst1]; exact hih.2.2.2.2.2.2⟩
  have hres := hgo M.n 0 s (Nat.zero_add _) rfl hcsr htopo hci
    (fun u hu => by
      rw [Nat.sub_zero, List.drop_of_length_le (by rw [ht.length_eq])] at hu; simp at hu)
    (fun _ _ => rfl)
  simpa [dpMaxMinJProg, outDegreeSum, List.drop_of_length_le (by rw [ht.length_eq])] using hres

end Papers.arxiv_2605_13074
