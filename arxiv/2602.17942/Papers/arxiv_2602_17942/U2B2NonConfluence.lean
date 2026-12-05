module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Carmosino, Ngu Dang, Tim Jackman,
   "Convergent Gate Elimination and Constructive Circuit Lower Bounds", arXiv:2602.17942,
   https://arxiv.org/abs/2602.17942. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_17942.U2B2Rewriting
public import Papers.arxiv_2602_17942.DeMorganTRS
public import CslibFrontier.Computability.Circuit.FanIn
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.SplitIfs

/-!
# Non-Confluence of `U_2` and `B_2` Gate Elimination on Optimal Circuits

This module proves Observation `\label{obs:u2-b2-not-confluent}` (`04-U2-B2-Simp.tex:47-49`):
1. **Soundness & Termination** (`B2Step.eval_eq`, `U2Step.eval_eq`, `u2Step_terminating`,
   `b2Step_terminating`).
2. **Optimality via Essential Inputs** (`b2_size_ge_of_essential`, `u2_size_ge_of_essential` via
   `Cslib.Circuits.Circuit.essential_le_size`): both the 4-input pre-restriction circuits
   (`cdjFig2Pre`, `cdjXorPre`) and the 3-input post-restriction normal forms are size-optimal over
   `B_2` (and hence `U_2`).
3. **Necessity of Both Push Directions** (`cdjNegOfInput`, `cdjNegAtOutput`): omitting either
   push-up or push-down leaves superfluous negation gates at circuit extremes.
4. **Observation `\label{obs:u2-b2-not-confluent}`** (`u2_simplification_not_confluent` and
   `b2_simplification_not_confluent`): terminating, semantics-preserving syntactic gate-elimination
   rewriting over `U_2` and `B_2` is NOT confluent (even up to `U2DAGIso`/`B2DAGIso` or
   `U2Bisimilar`/`B2Bisimilar`), even when restricted to optimal circuits.
-/

public section

namespace Papers.arxiv_2602_17942

open Cslib Cslib.Circuits Relation

/-! ## 1. Soundness and Termination of `U2Step` and `B2Step` -/

private theorem relabelB2GateOp_eval_of_eq {n : ℕ} (C : B2DAG n)
    (g : Fin C.numGates) (opNew : B2Op)
    (hop_eq : ∀ x : BitString n,
      let prev : Fin g.val → Bool := fun j ↦
        C.gateVals x C.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt g.isLt⟩
      opNew.eval ((C.gates g).lhs.evalWith x prev) ((C.gates g).rhs.evalWith x prev) =
        (C.gates g).op.eval ((C.gates g).lhs.evalWith x prev)
          ((C.gates g).rhs.evalWith x prev)) :
    (relabelB2GateOp C g opNew).eval = C.eval := by
  let C_out := relabelB2GateOp C g opNew
  funext x
  have hgv : ∀ (m : ℕ) (hm : m < C.numGates),
      C_out.gateVals x C_out.numGates le_rfl ⟨m, hm⟩ =
        C.gateVals x C.numGates le_rfl ⟨m, hm⟩ := by
    intro m
    refine Nat.strong_induction_on m fun k ih hk ↦ ?_
    rw [B2DAG.gateVals_eq C_out x ⟨k, hk⟩, B2DAG.gateVals_eq C x ⟨k, hk⟩]
    have hprev : (fun j : Fin k ↦
        C_out.gateVals x C_out.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt hk⟩) =
        (fun j : Fin k ↦ C.gateVals x C.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt hk⟩) := by
      funext j; exact ih j.val j.isLt (Nat.lt_trans j.isLt hk)
    rw [hprev]
    by_cases hkv : k = g.val
    · subst hkv
      have hg_at : C_out.gates ⟨g.val, hk⟩ = ⟨opNew, (C.gates g).lhs, (C.gates g).rhs⟩ :=
        relabelB2GateOp_gates_self C g opNew
      rw [hg_at]; exact hop_eq x
    · have hkg : (⟨k, hk⟩ : Fin C.numGates) ≠ g := fun h ↦ hkv (congrArg Fin.val h)
      have hg_ne : C_out.gates ⟨k, hk⟩ = C.gates ⟨k, hk⟩ :=
        relabelB2GateOp_gates_ne C g opNew hkg
      rw [hg_ne]
  rw [B2DAG.eval_eq_output, B2DAG.eval_eq_output]
  change C.output.evalWith x (C_out.gateVals x C_out.numGates le_rfl) =
    C.output.evalWith x (C.gateVals x C.numGates le_rfl)
  congr 1; funext j; exact hgv j.val j.isLt

private theorem redirectConstWire_evalWith_eq {n g_val oldB newB : ℕ}
    (repl : ConstWire n g_val)
    (h_lt : ∀ j : ℕ, j < oldB → j ≠ g_val → (if j < g_val then j else j - 1) < newB)
    (h_repl : g_val ≤ newB ∨ oldB ≤ g_val)
    (x : BitString n) (valsNew : Fin newB → Bool) (valsOld : Fin oldB → Bool)
    (hother : ∀ (j : Fin oldB) (hne : j.val ≠ g_val),
      valsNew ⟨if j.val < g_val then j.val else j.val - 1, h_lt j.val j.isLt hne⟩ = valsOld j)
    (hrepl_val : ∀ (hg_lt : g_val < oldB) (hle : g_val ≤ newB),
      (repl.castLE hle).evalWith x valsNew = valsOld ⟨g_val, hg_lt⟩)
    (w : ConstWire n oldB) :
    (redirectConstWire repl h_lt h_repl w).evalWith x valsNew = w.evalWith x valsOld := by
  cases w with
  | const _ => rfl
  | input _ => rfl
  | gate j =>
    by_cases hj : j.val = g_val
    · have hle : g_val ≤ newB := by
        rcases h_repl with h1 | h2
        · exact h1
        · exfalso; have := j.isLt; omega
      rw [redirectConstWire_gate_eq repl h_lt h_repl j hj hle]
      have hg_lt : g_val < oldB := hj ▸ j.isLt
      rw [hrepl_val hg_lt hle, ConstWire.evalWith_gate]
      congr 1; exact Fin.ext hj.symm
    · rw [redirectConstWire_gate_ne repl h_lt h_repl j hj, ConstWire.evalWith_gate,
        ConstWire.evalWith_gate]
      exact hother j hj

private theorem list_sum_eq_zero_at {α : Type*} {l : List α} {f : α → ℕ}
    (hsum : (l.map f).sum = 0) {a : α} (ha : a ∈ l) : f a = 0 := by
  induction l with
  | nil => cases ha
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons] at hsum
    rcases List.mem_cons.mp ha with rfl | htl
    · omega
    · exact ih (by omega) htl

private theorem list_sum_ge_at_mem {α : Type*} {l : List α} {f : α → ℕ} {g : α}
    (hg : g ∈ l) : f g ≤ (l.map f).sum := by
  induction l with
  | nil => cases hg
  | cons hd tl ih =>
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.mp hg with rfl | htl
    · omega
    · have := ih htl; omega

private theorem list_sum_le_one_other_zero {α : Type*} {l : List α}
    (hnd : l.Nodup) {f : α → ℕ} {g x : α}
    (hg : g ∈ l) (hx : x ∈ l) (hne : x ≠ g) (hfg : 1 ≤ f g)
    (hsum : (l.map f).sum ≤ 1) : f x = 0 := by
  induction l with
  | nil => cases hg
  | cons hd tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨_, hnd_tl⟩
    simp only [List.map_cons, List.sum_cons] at hsum
    rcases List.mem_cons.mp hg with rfl | hgtl
    · rcases List.mem_cons.mp hx with rfl | hxtl
      · exact False.elim (hne rfl)
      · exact list_sum_eq_zero_at (by omega) hxtl
    · rcases List.mem_cons.mp hx with rfl | hxtl
      · have := le_trans hfg (list_sum_ge_at_mem hgtl); omega
      · exact ih hnd_tl hgtl hxtl (by omega)

private theorem castB2GateEq_eval {n a b : ℕ} (hab : a = b) (bg : B2Gate n a)
    (x : BitString n) (va : Fin a → Bool) (vb : Fin b → Bool)
    (hv : ∀ (i : ℕ) (hia : i < a) (hib : i < b), vb ⟨i, hib⟩ = va ⟨i, hia⟩) :
    (castB2GateEq hab bg).op.eval ((castB2GateEq hab bg).lhs.evalWith x vb)
      ((castB2GateEq hab bg).rhs.evalWith x vb) =
    bg.op.eval (bg.lhs.evalWith x va) (bg.rhs.evalWith x va) := by
  subst hab
  rw [castB2GateEq_rfl]
  have hveq : vb = va := funext fun j ↦ hv j.val j.isLt j.isLt
  rw [hveq]

/-- **Soundness of `B2Step`**: every syntactic `B_2` gate simplification preserves exact Boolean
semantics. -/
theorem B2Step.eval_eq {n : ℕ} {C₁ C₂ : B2DAG n} (h : B2Step C₁ C₂) :
    C₂.eval = C₁.eval := by
  cases h with
  | foldProperConstLeft g b _ hlhs =>
    refine relabelB2GateOp_eval_of_eq C₁ g _ fun x ↦ ?_
    dsimp only; rw [hlhs]
    change ((C₁.gates g).op.foldConstLeft b).eval b ((C₁.gates g).rhs.evalWith x _) =
      (C₁.gates g).op.eval b ((C₁.gates g).rhs.evalWith x _)
    generalize ((C₁.gates g).rhs.evalWith x _) = q
    rcases (C₁.gates g).op with ⟨tt, tf, ft, ff⟩; cases b <;> cases q <;> rfl
  | foldProperConstRight g b _ hrhs =>
    refine relabelB2GateOp_eval_of_eq C₁ g _ fun x ↦ ?_
    dsimp only; rw [hrhs]
    change ((C₁.gates g).op.foldConstRight b).eval ((C₁.gates g).lhs.evalWith x _) b =
      (C₁.gates g).op.eval ((C₁.gates g).lhs.evalWith x _) b
    generalize ((C₁.gates g).lhs.evalWith x _) = p
    rcases (C₁.gates g).op with ⟨tt, tf, ft, ff⟩; cases p <;> cases b <;> rfl
  | foldProperDup g _ hdup =>
    refine relabelB2GateOp_eval_of_eq C₁ g _ fun x ↦ ?_
    dsimp only; rw [hdup]
    generalize ((C₁.gates g).rhs.evalWith x _) = q
    rcases (C₁.gates g).op with ⟨tt, tf, ft, ff⟩; cases q <;> rfl
  | foldProperNegDupRight d g hdg w _ hneg hlhs hrhs =>
    refine relabelB2GateOp_eval_of_eq C₁ g _ fun x ↦ ?_
    dsimp only; rw [hlhs, hrhs]
    have hd_val := B2DAG.gateVals_eq C₁ x d
    have hneg_ev := isB2NegOf_eval hneg x (fun j : Fin d.val ↦
      C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt d.isLt⟩)
    have hd_eq : C₁.gateVals x C₁.numGates le_rfl ⟨d.val, Nat.lt_trans hdg g.isLt⟩ =
        !(w.evalWith x (fun j : Fin d.val ↦
          C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt d.isLt⟩)) := by
      have hfin : (⟨d.val, Nat.lt_trans hdg g.isLt⟩ : Fin C₁.numGates) = d := Fin.ext rfl
      rw [hfin, hd_val, hneg_ev]
    have hw_cast : (w.castLE (Nat.le_of_lt hdg)).evalWith x
        (fun j : Fin g.val ↦
          C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt g.isLt⟩) =
        w.evalWith x (fun j : Fin d.val ↦
          C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt d.isLt⟩) := by
      cases w <;> rfl
    have hr_gate : (ConstWire.gate ⟨d.val, hdg⟩ : ConstWire n g.val).evalWith x
        (fun j : Fin g.val ↦
          C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt g.isLt⟩) =
        C₁.gateVals x C₁.numGates le_rfl ⟨d.val, Nat.lt_trans hdg g.isLt⟩ := rfl
    rw [hw_cast, hr_gate, hd_eq]
    generalize (w.evalWith x _) = p
    rcases (C₁.gates g).op with ⟨tt, tf, ft, ff⟩; cases p <;> rfl
  | foldProperNegDupLeft d g hdg w _ hneg hlhs hrhs =>
    refine relabelB2GateOp_eval_of_eq C₁ g _ fun x ↦ ?_
    dsimp only; rw [hlhs, hrhs]
    have hd_val := B2DAG.gateVals_eq C₁ x d
    have hneg_ev := isB2NegOf_eval hneg x (fun j : Fin d.val ↦
      C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt d.isLt⟩)
    have hd_eq : C₁.gateVals x C₁.numGates le_rfl ⟨d.val, Nat.lt_trans hdg g.isLt⟩ =
        !(w.evalWith x (fun j : Fin d.val ↦
          C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt d.isLt⟩)) := by
      have hfin : (⟨d.val, Nat.lt_trans hdg g.isLt⟩ : Fin C₁.numGates) = d := Fin.ext rfl
      rw [hfin, hd_val, hneg_ev]
    have hw_cast : (w.castLE (Nat.le_of_lt hdg)).evalWith x
        (fun j : Fin g.val ↦
          C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt g.isLt⟩) =
        w.evalWith x (fun j : Fin d.val ↦
          C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt d.isLt⟩) := by
      cases w <;> rfl
    have hl_gate : (ConstWire.gate ⟨d.val, hdg⟩ : ConstWire n g.val).evalWith x
        (fun j : Fin g.val ↦
          C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt g.isLt⟩) =
        C₁.gateVals x C₁.numGates le_rfl ⟨d.val, Nat.lt_trans hdg g.isLt⟩ := rfl
    rw [hl_gate, hw_cast, hd_eq]
    generalize (w.evalWith x _) = q
    rcases (C₁.gates g).op with ⟨tt, tf, ft, ff⟩; cases q <;> rfl
  | elimTrivialGate g repl htriv =>
    let C_out := deleteAndRedirectB2 C₁ g repl
    change C_out.eval = C₁.eval
    funext x
    have hrepl_eq : repl.evalWith x (fun j : Fin g.val ↦
        C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt g.isLt⟩) =
        C₁.gateVals x C₁.numGates le_rfl g := by
      rw [B2DAG.gateVals_eq C₁ x g]
      exact trivialB2Repl_eval htriv x _
    have hgv : ∀ (m : ℕ) (hm : m < C_out.numGates),
        C_out.gateVals x C_out.numGates le_rfl ⟨m, hm⟩ =
          C₁.gateVals x C₁.numGates le_rfl (skipFinIdx g ⟨m, hm⟩) := by
      intro m
      refine Nat.strong_induction_on m fun k ih hk ↦ ?_
      set orig := skipFinIdx g ⟨k, hk⟩
      rw [B2DAG.gateVals_eq C_out x ⟨k, hk⟩, B2DAG.gateVals_eq C₁ x orig]
      have hgk : C_out.gates ⟨k, hk⟩ =
          ⟨(C₁.gates orig).op,
           redirectConstWire repl (skipFinIdx_shift_lt g ⟨k, hk⟩)
             (skipFinIdx_repl_bound g ⟨k, hk⟩) (C₁.gates orig).lhs,
           redirectConstWire repl (skipFinIdx_shift_lt g ⟨k, hk⟩)
             (skipFinIdx_repl_bound g ⟨k, hk⟩) (C₁.gates orig).rhs⟩ := rfl
      rw [hgk]
      have hother : ∀ (j : Fin orig.val) (hne : j.val ≠ g.val),
          C_out.gateVals x C_out.numGates le_rfl
            ⟨if j.val < g.val then j.val else j.val - 1,
             Nat.lt_trans (skipFinIdx_shift_lt g ⟨k, hk⟩ j.val j.isLt hne) hk⟩ =
            C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt orig.isLt⟩ := by
        intro j hne
        let jNew := if j.val < g.val then j.val else j.val - 1
        have hjNew_lt : jNew < k := skipFinIdx_shift_lt g ⟨k, hk⟩ j.val j.isLt hne
        rw [ih jNew hjNew_lt (Nat.lt_trans hjNew_lt hk)]
        congr 1
        exact skipFinIdx_shift_eq g ⟨j.val, Nat.lt_trans j.isLt orig.isLt⟩ hne
          (Nat.lt_trans hjNew_lt hk)
      have hrepl_at : ∀ (hg_lt : g.val < orig.val) (hle : g.val ≤ k),
          (repl.castLE hle).evalWith x (fun i : Fin k ↦
              C_out.gateVals x C_out.numGates le_rfl ⟨i.val, Nat.lt_trans i.isLt hk⟩) =
            C₁.gateVals x C₁.numGates le_rfl ⟨g.val, Nat.lt_trans hg_lt orig.isLt⟩ := by
        intro hg_lt hle
        have hfin_g : (⟨g.val, Nat.lt_trans hg_lt orig.isLt⟩ : Fin C₁.numGates) = g := Fin.ext rfl
        rw [hfin_g, ← hrepl_eq]
        cases repl with
        | const _ => rfl
        | input _ => rfl
        | gate j =>
          rw [ConstWire.castLE_gate, ConstWire.evalWith_gate, ConstWire.evalWith_gate]
          have hj_lt_k : j.val < k := Nat.lt_of_lt_of_le j.isLt hle
          rw [ih j.val hj_lt_k (Nat.lt_trans hj_lt_k hk)]
          congr 1; apply Fin.ext; rw [skipFinIdx_val]; simp only [j.isLt, ↓reduceIte]
      rw [redirectConstWire_evalWith_eq repl _ _ x _ _ hother hrepl_at,
          redirectConstWire_evalWith_eq repl _ _ x _ _ hother hrepl_at]
    have hout_c : C_out.output =
        redirectConstWire repl (out_shift_lt g) (Or.inl (by have := g.isLt; omega)) C₁.output := rfl
    rw [B2DAG.eval_eq_output, B2DAG.eval_eq_output, hout_c]
    refine redirectConstWire_evalWith_eq repl _ _ x _ _ (fun j hne ↦ ?_) (fun hg_lt hle ↦ ?_)
      C₁.output
    · have hj_out : (if j.val < g.val then j.val else j.val - 1) < C_out.numGates :=
        out_shift_lt g j.val j.isLt hne
      change C_out.gateVals x C_out.numGates le_rfl
        ⟨if j.val < g.val then j.val else j.val - 1, hj_out⟩ = _
      rw [hgv _ hj_out]
      congr 1; exact skipFinIdx_shift_eq g j hne hj_out
    · have hfin_g : (⟨g.val, hg_lt⟩ : Fin C₁.numGates) = g := Fin.ext rfl
      rw [hfin_g, ← hrepl_eq]
      cases repl with
      | const _ => rfl
      | input _ => rfl
      | gate j =>
        rw [ConstWire.castLE_gate, ConstWire.evalWith_gate, ConstWire.evalWith_gate]
        have hj_out : j.val < C_out.numGates := Nat.lt_of_lt_of_le j.isLt hle
        change C_out.gateVals x C_out.numGates le_rfl ⟨j.val, hj_out⟩ = _
        rw [hgv j.val hj_out]
        congr 1; apply Fin.ext; rw [skipFinIdx_val]; simp only [j.isLt, ↓reduceIte]
  | elimDeadGate d hdead =>
    let C_out := deleteAndRedirectB2 C₁ d (.const false)
    change C_out.eval = C₁.eval
    rw [b2Fanout_eq_add] at hdead
    have hout_zero : wireGateHits C₁.output d.val = 0 := by omega
    have hsum_zero :
        ((List.finRange C₁.numGates).map fun k ↦ b2GateHits (C₁.gates k) d.val).sum = 0 := by omega
    have hgate_zero : ∀ k : Fin C₁.numGates, b2GateHits (C₁.gates k) d.val = 0 :=
      fun k ↦ list_sum_eq_zero_at hsum_zero (List.mem_finRange k)
    funext x
    have hgv : ∀ (m : ℕ) (hm : m < C_out.numGates),
        C_out.gateVals x C_out.numGates le_rfl ⟨m, hm⟩ =
          C₁.gateVals x C₁.numGates le_rfl (skipFinIdx d ⟨m, hm⟩) := by
      intro m
      refine Nat.strong_induction_on m fun k ih hk ↦ ?_
      let orig := skipFinIdx d ⟨k, hk⟩
      rw [B2DAG.gateVals_eq C_out x ⟨k, hk⟩, B2DAG.gateVals_eq C₁ x orig]
      have hgk : C_out.gates ⟨k, hk⟩ =
          ⟨(C₁.gates orig).op,
           redirectConstWire (.const false) (skipFinIdx_shift_lt d ⟨k, hk⟩)
             (skipFinIdx_repl_bound d ⟨k, hk⟩) (C₁.gates orig).lhs,
           redirectConstWire (.const false) (skipFinIdx_shift_lt d ⟨k, hk⟩)
             (skipFinIdx_repl_bound d ⟨k, hk⟩) (C₁.gates orig).rhs⟩ := rfl
      rw [hgk]
      have hz := hgate_zero orig
      rw [b2GateHits_eq_add] at hz
      have hlz : wireGateHits (C₁.gates orig).lhs d.val = 0 := by omega
      have hrz : wireGateHits (C₁.gates orig).rhs d.val = 0 := by omega
      have hw_dead : ∀ (w : ConstWire n orig.val), wireGateHits w d.val = 0 →
          (redirectConstWire (.const false) (skipFinIdx_shift_lt d ⟨k, hk⟩)
            (skipFinIdx_repl_bound d ⟨k, hk⟩) w).evalWith x (fun j : Fin k ↦
              C_out.gateVals x C_out.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt hk⟩) =
          w.evalWith x (fun j : Fin orig.val ↦
            C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt orig.isLt⟩) := by
        intro w hwz
        cases w with
        | const _ => rfl
        | input _ => rfl
        | gate j =>
          have hjne := wireGateHits_eq_zero_ne hwz
          rw [redirectConstWire_gate_ne _ _ _ j hjne, ConstWire.evalWith_gate,
            ConstWire.evalWith_gate]
          let jNew := if j.val < d.val then j.val else j.val - 1
          have hjNew_lt : jNew < k := skipFinIdx_shift_lt d ⟨k, hk⟩ j.val j.isLt hjne
          rw [ih jNew hjNew_lt (Nat.lt_trans hjNew_lt hk)]
          congr 1
          exact skipFinIdx_shift_eq d ⟨j.val, Nat.lt_trans j.isLt orig.isLt⟩ hjne
            (Nat.lt_trans hjNew_lt hk)
      rw [hw_dead _ hlz, hw_dead _ hrz]
    have hout_c : C_out.output =
        redirectConstWire (.const false) (out_shift_lt d) (Or.inl (by have := d.isLt; omega))
          C₁.output := rfl
    rw [B2DAG.eval_eq_output, B2DAG.eval_eq_output, hout_c]
    cases hout : C₁.output with
    | const _ => rfl
    | input _ => rfl
    | gate j =>
      rw [hout] at hout_zero
      have hjne := wireGateHits_eq_zero_ne hout_zero
      rw [redirectConstWire_gate_ne _ _ _ j hjne]
      have hj_out : (if j.val < d.val then j.val else j.val - 1) < C_out.numGates :=
        out_shift_lt d j.val j.isLt hjne
      change C_out.gateVals x C_out.numGates le_rfl
        ⟨if j.val < d.val then j.val else j.val - 1, hj_out⟩ =
        C₁.gateVals x C₁.numGates le_rfl j
      rw [hgv _ hj_out]
      congr 1; exact skipFinIdx_shift_eq d j hjne hj_out
  | pushNegConsumer g u hneg hcan =>
    let C_out := pushNegConsumersB2 C₁ g u
    change C_out.eval = C₁.eval
    rcases canPushNegConsumersB2_elim hcan with ⟨hout_ok, hall_ok⟩
    funext x
    have hg_neg : C₁.gateVals x C₁.numGates le_rfl g =
        !(u.evalWith x (fun j : Fin g.val ↦
          C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt g.isLt⟩)) := by
      rw [B2DAG.gateVals_eq C₁ x g]; exact isB2NegOf_eval hneg x _
    have hgv : ∀ (m : ℕ) (hm : m < C_out.numGates),
        C_out.gateVals x C_out.numGates le_rfl ⟨m, hm⟩ =
          C₁.gateVals x C₁.numGates le_rfl (skipFinIdx g ⟨m, hm⟩) := by
      intro m
      refine Nat.strong_induction_on m fun k ih hk ↦ ?_
      set orig := skipFinIdx g ⟨k, hk⟩
      rw [B2DAG.gateVals_eq C_out x ⟨k, hk⟩, B2DAG.gateVals_eq C₁ x orig]
      have hgk : C_out.gates ⟨k, hk⟩ =
          ⟨if g.val < orig.val then
              (absorbB2NegForGate g.val (C₁.gates orig)).getD (C₁.gates orig).op
           else (C₁.gates orig).op,
           redirectConstWire u (skipFinIdx_shift_lt g ⟨k, hk⟩)
             (skipFinIdx_repl_bound g ⟨k, hk⟩) (C₁.gates orig).lhs,
           redirectConstWire u (skipFinIdx_shift_lt g ⟨k, hk⟩)
             (skipFinIdx_repl_bound g ⟨k, hk⟩) (C₁.gates orig).rhs⟩ := rfl
      rw [hgk]
      have hw_val : ∀ (w : ConstWire n orig.val),
          (redirectConstWire u (skipFinIdx_shift_lt g ⟨k, hk⟩)
            (skipFinIdx_repl_bound g ⟨k, hk⟩) w).evalWith x (fun j : Fin k ↦
              C_out.gateVals x C_out.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt hk⟩) =
          if w.readsGate g.val then
            !(w.evalWith x (fun j : Fin orig.val ↦
              C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt orig.isLt⟩))
          else
            w.evalWith x (fun j : Fin orig.val ↦
              C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt orig.isLt⟩) := by
        intro w
        cases w with
        | const _ => rfl
        | input _ => rfl
        | gate j =>
          by_cases hj : j.val = g.val
          · have hle : g.val ≤ k := by
              rcases skipFinIdx_repl_bound g ⟨k, hk⟩ with h1 | h2
              · exact h1
              · exfalso; have := j.isLt; omega
            rw [redirectConstWire_gate_eq u _ _ j hj hle, ConstWire.readsGate_gate]
            simp only [hj, decide_true, ↓reduceIte]
            have hfin_g : (⟨j.val, Nat.lt_trans j.isLt orig.isLt⟩ : Fin C₁.numGates) = g :=
              Fin.ext hj
            rw [ConstWire.evalWith_gate, hfin_g, hg_neg, Bool.not_not]
            cases u with
            | const _ => rfl
            | input _ => rfl
            | gate i =>
              rw [ConstWire.castLE_gate, ConstWire.evalWith_gate, ConstWire.evalWith_gate]
              have hi_lt : i.val < k := Nat.lt_of_lt_of_le i.isLt hle
              rw [ih i.val hi_lt (Nat.lt_trans hi_lt hk)]
              congr 1; apply Fin.ext; rw [skipFinIdx_val]; simp only [i.isLt, ↓reduceIte]
          · rw [redirectConstWire_gate_ne u _ _ j hj, ConstWire.readsGate_gate]
            simp only [hj, decide_false, Bool.false_eq_true, ↓reduceIte, ConstWire.evalWith_gate]
            let jNew := if j.val < g.val then j.val else j.val - 1
            have hjNew_lt : jNew < k := skipFinIdx_shift_lt g ⟨k, hk⟩ j.val j.isLt hj
            rw [ih jNew hjNew_lt (Nat.lt_trans hjNew_lt hk)]
            congr 1
            exact skipFinIdx_shift_eq g ⟨j.val, Nat.lt_trans j.isLt orig.isLt⟩ hj
              (Nat.lt_trans hjNew_lt hk)
      rw [hw_val (C₁.gates orig).lhs, hw_val (C₁.gates orig).rhs]
      by_cases hgo : g.val < orig.val
      · simp only [hgo, ↓reduceIte]
        rcases Option.isSome_iff_exists.mp (hall_ok orig hgo) with ⟨opNew, hopNew⟩
        rw [hopNew]; dsimp only [Option.getD]
        exact absorbB2NegForGate_eval hopNew _ _
      · simp only [hgo, ↓reduceIte]
        have hle : orig.val ≤ g.val := by omega
        rw [(C₁.gates orig).lhs.readsGate_eq_false_of_le hle,
          (C₁.gates orig).rhs.readsGate_eq_false_of_le hle]; rfl
    have hout_c : C_out.output =
        redirectConstWire u (out_shift_lt g) (Or.inl (by have := g.isLt; omega)) C₁.output := rfl
    rw [B2DAG.eval_eq_output, B2DAG.eval_eq_output, hout_c]
    cases hout : C₁.output with
    | const _ => rfl
    | input _ => rfl
    | gate j =>
      rw [hout, ConstWire.readsGate_gate] at hout_ok
      have hjne : j.val ≠ g.val := of_decide_eq_false hout_ok
      rw [redirectConstWire_gate_ne u _ _ j hjne]
      have hj_out : (if j.val < g.val then j.val else j.val - 1) < C_out.numGates :=
        out_shift_lt g j.val j.isLt hjne
      change C_out.gateVals x C_out.numGates le_rfl
        ⟨if j.val < g.val then j.val else j.val - 1, hj_out⟩ =
        C₁.gateVals x C₁.numGates le_rfl j
      rw [hgv _ hj_out]
      congr 1; exact skipFinIdx_shift_eq g j hjne hj_out
  | pushNegProducer d g hdg _ hfanout hneg =>
    let C_out := pushNegProducerB2 C₁ d g hdg
    change C_out.eval = C₁.eval
    have hg_hits_ge : 1 ≤ b2GateHits (C₁.gates g) d.val := isB2NegOf_hits_ge_one hneg
    have hg_sum_ge :
        1 ≤ ((List.finRange C₁.numGates).map fun k ↦ b2GateHits (C₁.gates k) d.val).sum :=
      le_trans hg_hits_ge
        (list_sum_ge_at_mem (f := fun k ↦ b2GateHits (C₁.gates k) d.val) (List.mem_finRange g))
    rw [b2Fanout_eq_add] at hfanout
    have hout_zero : wireGateHits C₁.output d.val = 0 := by omega
    have hsum_le :
        ((List.finRange C₁.numGates).map fun k ↦ b2GateHits (C₁.gates k) d.val).sum ≤ 1 := by omega
    have hother_zero : ∀ k : Fin C₁.numGates, k ≠ g → b2GateHits (C₁.gates k) d.val = 0 :=
      fun k hne ↦ list_sum_le_one_other_zero (List.nodup_finRange _)
        (List.mem_finRange g) (List.mem_finRange k) hne hg_hits_ge hsum_le
    funext x
    have hg_val_eq :
        C₁.gateVals x C₁.numGates le_rfl g = !(C₁.gateVals x C₁.numGates le_rfl d) := by
      rw [B2DAG.gateVals_eq C₁ x g, isB2NegOf_eval hneg x _]; rfl
    have hgv : ∀ (m : ℕ) (hm : m < C_out.numGates),
        C_out.gateVals x C_out.numGates le_rfl ⟨m, hm⟩ =
          if skipFinIdx g ⟨m, hm⟩ = d then !(C₁.gateVals x C₁.numGates le_rfl d)
          else C₁.gateVals x C₁.numGates le_rfl (skipFinIdx g ⟨m, hm⟩) := by
      intro m
      refine Nat.strong_induction_on m fun k ih hk ↦ ?_
      set orig := skipFinIdx g ⟨k, hk⟩
      have horig_ne_g : orig ≠ g := skipFinIdx_ne g ⟨k, hk⟩
      rw [B2DAG.gateVals_eq C_out x ⟨k, hk⟩]
      by_cases hod : orig = d
      · simp only [hod, ↓reduceIte]
        rw [B2DAG.gateVals_eq C₁ x d]
        have hrel_orig := relabelB2GateOp_gates_eq C₁ d (C₁.gates d).op.negate hod
        have hgk_d : C_out.gates ⟨k, hk⟩ =
            ⟨((relabelB2GateOp C₁ d (C₁.gates d).op.negate).gates orig).op,
             redirectConstWire (.gate ⟨d.val, hdg⟩) (skipFinIdx_shift_lt g ⟨k, hk⟩)
               (skipFinIdx_repl_bound g ⟨k, hk⟩)
               ((relabelB2GateOp C₁ d (C₁.gates d).op.negate).gates orig).lhs,
             redirectConstWire (.gate ⟨d.val, hdg⟩) (skipFinIdx_shift_lt g ⟨k, hk⟩)
               (skipFinIdx_repl_bound g ⟨k, hk⟩)
               ((relabelB2GateOp C₁ d (C₁.gates d).op.negate).gates orig).rhs⟩ := rfl
        rw [hgk_d]
        have hw_before : ∀ (w : ConstWire n orig.val),
            (redirectConstWire (.gate ⟨d.val, hdg⟩) (skipFinIdx_shift_lt g ⟨k, hk⟩)
              (skipFinIdx_repl_bound g ⟨k, hk⟩) w).evalWith x (fun j : Fin k ↦
                C_out.gateVals x C_out.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt hk⟩) =
            w.evalWith x (fun j : Fin orig.val ↦
              C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt orig.isLt⟩) := by
          intro w
          cases w with
          | const _ => rfl
          | input _ => rfl
          | gate j =>
            have horig_val : orig.val = d.val := congrArg Fin.val hod
            have hjd : j.val < d.val := by have := j.isLt; omega
            have hjg : j.val < g.val := Nat.lt_trans hjd hdg
            have hjne_g : j.val ≠ g.val := by omega
            rw [redirectConstWire_gate_ne _ _ _ j hjne_g, ConstWire.evalWith_gate,
              ConstWire.evalWith_gate]
            let jNew := if j.val < g.val then j.val else j.val - 1
            have hj_lt_k : jNew < k := skipFinIdx_shift_lt g ⟨k, hk⟩ j.val j.isLt hjne_g
            rw [ih jNew hj_lt_k (Nat.lt_trans hj_lt_k hk)]
            have hsk_eq : skipFinIdx g ⟨jNew, Nat.lt_trans hj_lt_k hk⟩ =
                ⟨j.val, Nat.lt_trans j.isLt orig.isLt⟩ :=
              skipFinIdx_shift_eq g ⟨j.val, Nat.lt_trans j.isLt orig.isLt⟩ hjne_g
                (Nat.lt_trans hj_lt_k hk)
            have hsk_j : skipFinIdx g ⟨jNew, Nat.lt_trans hj_lt_k hk⟩ ≠ d := by
              rw [hsk_eq]; intro h_eq; have := congrArg Fin.val h_eq; dsimp only at this; omega
            simp only [hsk_j, ↓reduceIte]
            rw [hsk_eq]
        rw [hw_before, hw_before, hrel_orig]
        rw [castB2GateEq_eval (congrArg Fin.val hod).symm _ x
          (fun j : Fin d.val ↦
            C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt d.isLt⟩)
          _ (fun _ _ _ ↦ rfl)]
        exact B2Op.eval_negate _ _ _
      · simp only [hod, ↓reduceIte]
        rw [B2DAG.gateVals_eq C₁ x orig]
        have hgk_o : C_out.gates ⟨k, hk⟩ =
            ⟨(C₁.gates orig).op,
             redirectConstWire (.gate ⟨d.val, hdg⟩) (skipFinIdx_shift_lt g ⟨k, hk⟩)
               (skipFinIdx_repl_bound g ⟨k, hk⟩) (C₁.gates orig).lhs,
             redirectConstWire (.gate ⟨d.val, hdg⟩) (skipFinIdx_shift_lt g ⟨k, hk⟩)
               (skipFinIdx_repl_bound g ⟨k, hk⟩) (C₁.gates orig).rhs⟩ := by
          have hrel_o := relabelB2GateOp_gates_ne C₁ d (C₁.gates d).op.negate hod
          change (⟨((relabelB2GateOp C₁ d (C₁.gates d).op.negate).gates orig).op,
            redirectConstWire (.gate ⟨d.val, hdg⟩) (skipFinIdx_shift_lt g ⟨k, hk⟩)
              (skipFinIdx_repl_bound g ⟨k, hk⟩)
              ((relabelB2GateOp C₁ d (C₁.gates d).op.negate).gates orig).lhs,
            redirectConstWire (.gate ⟨d.val, hdg⟩) (skipFinIdx_shift_lt g ⟨k, hk⟩)
              (skipFinIdx_repl_bound g ⟨k, hk⟩)
              ((relabelB2GateOp C₁ d (C₁.gates d).op.negate).gates orig).rhs⟩ : B2Gate n k) = _
          rw [hrel_o]
        rw [hgk_o]
        have hz := hother_zero orig horig_ne_g
        rw [b2GateHits_eq_add] at hz
        have hlz : wireGateHits (C₁.gates orig).lhs d.val = 0 := by omega
        have hrz : wireGateHits (C₁.gates orig).rhs d.val = 0 := by omega
        have hw_other : ∀ (w : ConstWire n orig.val), wireGateHits w d.val = 0 →
            (redirectConstWire (.gate ⟨d.val, hdg⟩) (skipFinIdx_shift_lt g ⟨k, hk⟩)
              (skipFinIdx_repl_bound g ⟨k, hk⟩) w).evalWith x (fun j : Fin k ↦
                C_out.gateVals x C_out.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt hk⟩) =
            w.evalWith x (fun j : Fin orig.val ↦
              C₁.gateVals x C₁.numGates le_rfl ⟨j.val, Nat.lt_trans j.isLt orig.isLt⟩) := by
          intro w hwz
          cases w with
          | const _ => rfl
          | input _ => rfl
          | gate j =>
            have hjne_d := wireGateHits_eq_zero_ne hwz
            by_cases hjg : j.val = g.val
            · have hle : g.val ≤ k := by
                rcases skipFinIdx_repl_bound g ⟨k, hk⟩ with h1 | h2
                · exact h1
                · exfalso; have := j.isLt; omega
              rw [redirectConstWire_gate_eq _ _ _ j hjg hle, ConstWire.castLE_gate,
                ConstWire.evalWith_gate, ConstWire.evalWith_gate]
              have hd_lt_k : d.val < k := Nat.lt_of_lt_of_le hdg hle
              rw [ih d.val hd_lt_k (Nat.lt_trans hd_lt_k hk)]
              have hsk_d : skipFinIdx g ⟨d.val, Nat.lt_trans hd_lt_k hk⟩ = d := by
                apply Fin.ext; rw [skipFinIdx_val]; simp only [hdg, ↓reduceIte]
              simp only [hsk_d, ↓reduceIte]
              rw [← hg_val_eq]; congr 1; exact Fin.ext hjg.symm
            · rw [redirectConstWire_gate_ne _ _ _ j hjg, ConstWire.evalWith_gate,
                ConstWire.evalWith_gate]
              let jNew := if j.val < g.val then j.val else j.val - 1
              have hjNew_lt : jNew < k := skipFinIdx_shift_lt g ⟨k, hk⟩ j.val j.isLt hjg
              rw [ih jNew hjNew_lt (Nat.lt_trans hjNew_lt hk)]
              have hsk_eq : skipFinIdx g ⟨jNew, Nat.lt_trans hjNew_lt hk⟩ =
                  ⟨j.val, Nat.lt_trans j.isLt orig.isLt⟩ :=
                skipFinIdx_shift_eq g ⟨j.val, Nat.lt_trans j.isLt orig.isLt⟩ hjg
                  (Nat.lt_trans hjNew_lt hk)
              have hsk_ne_d : skipFinIdx g ⟨jNew, Nat.lt_trans hjNew_lt hk⟩ ≠ d := by
                rw [hsk_eq]; intro heq; exact hjne_d (congrArg Fin.val heq)
              simp only [hsk_ne_d, ↓reduceIte]
              rw [hsk_eq]
        rw [hw_other _ hlz, hw_other _ hrz]
    have hout_c : C_out.output =
        redirectConstWire (.gate ⟨d.val, hdg⟩) (out_shift_lt g)
          (Or.inl (by have := g.isLt; omega)) C₁.output := rfl
    rw [B2DAG.eval_eq_output, B2DAG.eval_eq_output, hout_c]
    cases hout : C₁.output with
    | const _ => rfl
    | input _ => rfl
    | gate j =>
      rw [hout] at hout_zero
      have hjne_d := wireGateHits_eq_zero_ne hout_zero
      by_cases hjg : j.val = g.val
      · have hle_out : g.val ≤ C₁.numGates - 1 := by have := g.isLt; omega
        rw [redirectConstWire_gate_eq _ _ _ j hjg hle_out, ConstWire.castLE_gate]
        have hd_lt : d.val < C_out.numGates := by
          change d.val < C₁.numGates - 1; have := g.isLt; omega
        change C_out.gateVals x C_out.numGates le_rfl ⟨d.val, hd_lt⟩ =
          C₁.gateVals x C₁.numGates le_rfl j
        rw [hgv d.val hd_lt]
        have hsk_d : skipFinIdx g ⟨d.val, hd_lt⟩ = d := by
          apply Fin.ext; rw [skipFinIdx_val]; simp only [hdg, ↓reduceIte]
        simp only [hsk_d, ↓reduceIte]
        rw [← hg_val_eq]; congr 1; exact Fin.ext hjg.symm
      · rw [redirectConstWire_gate_ne _ _ _ j hjg]
        have hj_shift : (if j.val < g.val then j.val else j.val - 1) < C_out.numGates :=
          out_shift_lt g j.val j.isLt hjg
        change C_out.gateVals x C_out.numGates le_rfl
          ⟨if j.val < g.val then j.val else j.val - 1, hj_shift⟩ =
          C₁.gateVals x C₁.numGates le_rfl j
        rw [hgv _ hj_shift]
        have hsk_eq : skipFinIdx g
            ⟨if j.val < g.val then j.val else j.val - 1, hj_shift⟩ = j :=
          skipFinIdx_shift_eq g j hjg hj_shift
        have hsk_ne_d : skipFinIdx g
            ⟨if j.val < g.val then j.val else j.val - 1, hj_shift⟩ ≠ d := by
          rw [hsk_eq]; intro heq; exact hjne_d (congrArg Fin.val heq)
        simp only [hsk_ne_d, ↓reduceIte]
        rw [hsk_eq]

/-- **Soundness of `U2Step`**: every syntactic `U_2` gate simplification preserves exact Boolean
semantics. -/
theorem U2Step.eval_eq {n : ℕ} {C₁ C₂ : U2DAG n} (h : U2Step C₁ C₂) :
    C₂.eval = C₁.eval := by
  rw [← C₂.eval_toB2DAG, ← C₁.eval_toB2DAG]
  exact h.toB2Step.eval_eq

/-- Strictly decreasing termination measure for `U2Step`. -/
def u2Measure {n : ℕ} (C : U2DAG n) : ℕ :=
  C.numGates * (C.numGates + 2) + C.properCount

/-- Strictly decreasing termination measure for `B2Step`. -/
def b2Measure {n : ℕ} (C : B2DAG n) : ℕ :=
  C.numGates * (C.numGates + 2) + C.properCount

private theorem sq_step_measure_lt {m c₁ c₂ : ℕ} (hc₂ : c₂ ≤ m) :
    m * (m + 2) + c₂ < (m + 1) * (m + 1 + 2) + c₁ := by
  have hmul : (m + 1) * (m + 3) = m * (m + 2) + 2 * m + 3 := by
    calc (m + 1) * (m + 3) = m * (m + 3) + 1 * (m + 3) := Nat.add_mul m 1 (m + 3)
      _ = m * (m + 2 + 1) + (m + 3) := by simp
      _ = m * (m + 2) + m + (m + 3) := by rw [Nat.mul_add, Nat.mul_one]
      _ = m * (m + 2) + 2 * m + 3 := by omega
  rw [show m + 1 + 2 = m + 3 by omega, hmul]; omega

private theorem sq_measure_lt_of_sub_one {N c₂ c₁ : ℕ} (hN : 0 < N) (hc₂ : c₂ ≤ N - 1) :
    (N - 1) * (N - 1 + 2) + c₂ < N * (N + 2) + c₁ := by
  have h := sq_step_measure_lt (m := N - 1) (c₁ := c₁) hc₂
  rw [show N - 1 + 1 = N by omega] at h
  exact h

private theorem filter_drop_at_one {α : Type*} (l : List α) (pNew pOld : α → Bool) (g : α)
    (hnd : l.Nodup) (hl : g ∈ l)
    (hat : pNew g = false ∧ pOld g = true)
    (hother : ∀ x : α, x ≠ g → pNew x = pOld x) :
    (l.filter pNew).length < (l.filter pOld).length := by
  induction l with
  | nil => cases hl
  | cons a tl ih =>
    rcases List.nodup_cons.mp hnd with ⟨ha_not_tl, hnd_tl⟩
    by_cases hag : a = g
    · subst hag
      have htl_eq : tl.filter pNew = tl.filter pOld :=
        List.filter_congr fun x hx ↦ hother x (fun h ↦ ha_not_tl (h ▸ hx))
      simp [hat.1, hat.2, htl_eq]
    · have hmem_tl : g ∈ tl := (List.mem_cons.mp hl).resolve_left (Ne.symm hag)
      have iht := ih hnd_tl hmem_tl
      simp only [List.filter_cons, hother a hag]
      cases pOld a <;> simp <;> omega

private theorem relabelB2_properCount_lt {n : ℕ} (C : B2DAG n) (g : Fin C.numGates)
    (opNew : B2Op) (hprop : (C.gates g).op.isProper = true) (himp : opNew.isProper = false) :
    (relabelB2GateOp C g opNew).properCount < C.properCount := by
  refine filter_drop_at_one (List.finRange C.numGates)
    (fun idx ↦ ((relabelB2GateOp C g opNew).gates idx).op.isProper)
    (fun idx ↦ (C.gates idx).op.isProper)
    g (List.nodup_finRange _) (List.mem_finRange g)
    ⟨by rw [relabelB2GateOp_gates_self]; exact himp, hprop⟩
    (fun idx hne ↦ by rw [relabelB2GateOp_gates_ne C g opNew hne])

/-- Every `B2Step` strictly decreases `b2Measure`. -/
theorem b2Step_measure_lt {n : ℕ} {C₁ C₂ : B2DAG n} (h : B2Step C₁ C₂) :
    b2Measure C₂ < b2Measure C₁ := by
  cases h with
  | foldProperConstLeft g b hprop _ =>
    unfold b2Measure
    have hlt := relabelB2_properCount_lt C₁ g _ hprop
      (B2Op.foldConstLeft_isProper (C₁.gates g).op b)
    have hnum : (relabelB2GateOp C₁ g ((C₁.gates g).op.foldConstLeft b)).numGates =
        C₁.numGates := rfl
    rw [hnum]; omega
  | foldProperConstRight g b hprop _ =>
    unfold b2Measure
    have hlt := relabelB2_properCount_lt C₁ g _ hprop
      (B2Op.foldConstRight_isProper (C₁.gates g).op b)
    have hnum : (relabelB2GateOp C₁ g ((C₁.gates g).op.foldConstRight b)).numGates =
        C₁.numGates := rfl
    rw [hnum]; omega
  | foldProperDup g hprop _ =>
    unfold b2Measure
    have hlt := relabelB2_properCount_lt C₁ g _ hprop
      (B2Op.foldDup_isProper (C₁.gates g).op)
    have hnum : (relabelB2GateOp C₁ g (C₁.gates g).op.foldDup).numGates = C₁.numGates := rfl
    rw [hnum]; omega
  | foldProperNegDupRight _ g _ _ hprop _ _ _ =>
    unfold b2Measure
    have hlt := relabelB2_properCount_lt C₁ g _ hprop
      (B2Op.foldNegDupRight_isProper (C₁.gates g).op)
    have hnum : (relabelB2GateOp C₁ g (C₁.gates g).op.foldNegDupRight).numGates =
        C₁.numGates := rfl
    rw [hnum]; omega
  | foldProperNegDupLeft _ g _ _ hprop _ _ _ =>
    unfold b2Measure
    have hlt := relabelB2_properCount_lt C₁ g _ hprop
      (B2Op.foldNegDupLeft_isProper (C₁.gates g).op)
    have hnum : (relabelB2GateOp C₁ g (C₁.gates g).op.foldNegDupLeft).numGates =
        C₁.numGates := rfl
    rw [hnum]; omega
  | elimTrivialGate g repl _ =>
    exact sq_measure_lt_of_sub_one (Nat.zero_lt_of_lt g.isLt)
      (deleteAndRedirectB2 C₁ g repl).properCount_le
  | elimDeadGate d _ =>
    exact sq_measure_lt_of_sub_one (Nat.zero_lt_of_lt d.isLt)
      (deleteAndRedirectB2 C₁ d (.const false)).properCount_le
  | pushNegConsumer g u _ _ =>
    exact sq_measure_lt_of_sub_one (Nat.zero_lt_of_lt g.isLt)
      (pushNegConsumersB2 C₁ g u).properCount_le
  | pushNegProducer d g hdg _ _ _ =>
    exact sq_measure_lt_of_sub_one (Nat.zero_lt_of_lt g.isLt)
      (pushNegProducerB2 C₁ d g hdg).properCount_le

/-- Every `U2Step` strictly decreases `u2Measure`. -/
theorem u2Step_measure_lt {n : ℕ} {C₁ C₂ : U2DAG n} (h : U2Step C₁ C₂) :
    u2Measure C₂ < u2Measure C₁ := by
  have hmeas_eq : ∀ C : U2DAG n, b2Measure C.toB2DAG = u2Measure C := fun C ↦ by
    unfold b2Measure u2Measure
    change C.numGates * (C.numGates + 2) + C.toB2DAG.properCount = _
    rw [C.properCount_toB2DAG]
  rw [← hmeas_eq C₂, ← hmeas_eq C₁]
  exact b2Step_measure_lt h.toB2Step

/-- `U2Step` is strongly normalizing (`Relation.Terminating`). -/
theorem u2Step_terminating (n : ℕ) : Terminating (@U2Step n) :=
  terminating_of_nat_measure u2Measure fun _ _ h ↦ u2Step_measure_lt h

/-- `B2Step` is strongly normalizing (`Relation.Terminating`). -/
theorem b2Step_terminating (n : ℕ) : Terminating (@B2Step n) :=
  terminating_of_nat_measure b2Measure fun _ _ h ↦ b2Step_measure_lt h

/-! ## 2. Essential-Input Optimality Bound Over `B_2` and `U_2` -/

/-- Any single-output `B_2` circuit computing `f : BitString n → Bool` with `k` essential inputs
has size at least `k - 1` (immediate from `Cslib.Circuits.Circuit.essential_le_size`). -/
theorem b2_size_ge_of_essential {n : ℕ} (c : Circuit b2Signature n 1)
    {f : BitString n → Bool} {S : Finset (Fin n)}
    (hf : ∀ x, c.eval b2Interpretation x 0 = f x)
    (hess : ∀ i ∈ S, EssentialAt f i) :
    S.card ≤ c.size + 1 := by
  have hcomp : c.Computes b2Interpretation (fun x _ ↦ f x) := by
    intro x; funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hf x
  have hess' : ∀ i ∈ S, EssentialAt (fun x (_ : Fin 1) ↦ f x) i := by
    intro i hi
    rcases hess i hi with ⟨x, y, hxy, hne⟩
    exact ⟨x, y, hxy, fun h ↦ hne (congrFun h 0)⟩
  have hfan : c.FanInAtMost 2 := Circuit.fanInAtMost_of_arity_le (fun _ ↦ le_rfl) c
  have hle := Circuit.essential_le_size c hcomp hess' hfan
  omega

/-- Any single-output `U_2` circuit computing `f : BitString n → Bool` with `k` essential inputs
has size at least `k - 1`. -/
theorem u2_size_ge_of_essential {n : ℕ} (c : Circuit u2Signature n 1)
    {f : BitString n → Bool} {S : Finset (Fin n)}
    (hf : ∀ x, c.eval u2Interpretation x 0 = f x)
    (hess : ∀ i ∈ S, EssentialAt f i) :
    S.card ≤ c.size + 1 := by
  have hcomp : c.Computes u2Interpretation (fun x _ ↦ f x) := by
    intro x; funext j; have hj : j = 0 := Subsingleton.elim j 0; subst hj; exact hf x
  have hess' : ∀ i ∈ S, EssentialAt (fun x (_ : Fin 1) ↦ f x) i := by
    intro i hi
    rcases hess i hi with ⟨x, y, hxy, hne⟩
    exact ⟨x, y, hxy, fun h ↦ hne (congrFun h 0)⟩
  have hfan : c.FanInAtMost 2 := Circuit.fanInAtMost_of_arity_le (fun _ ↦ le_rfl) c
  have hle := Circuit.essential_le_size c hcomp hess' hfan
  omega

/-! ## 3. Figures 2–3 Circuits, Restriction, Optimality, and Push-Direction Necessity -/

/-- Substitute input `x_p ← b` into a wire, shifting coordinates `> p` down by `1`. -/
@[expose] def restrictConstWire {m bnd : ℕ} (p : Fin (m + 1)) (b : Bool) :
    ConstWire (m + 1) bnd → ConstWire m bnd
  | .const c => .const c
  | .input i =>
    if h : i = p then .const b
    else .input ⟨if i.val < p.val then i.val else i.val - 1, by
      have := i.isLt; have := p.isLt; have : i.val ≠ p.val := fun hv ↦ h (Fin.ext hv)
      split_ifs <;> omega⟩
  | .gate j => .gate j

/-- Restrict input `x_p ← b` in a `U2DAG (m + 1)`, yielding a `U2DAG m`. -/
@[expose] def restrictU2DAG {m : ℕ} (C : U2DAG (m + 1)) (p : Fin (m + 1)) (b : Bool) :
    U2DAG m where
  numGates := C.numGates
  gates := fun g ↦
    ⟨(C.gates g).op, restrictConstWire p b (C.gates g).lhs,
      restrictConstWire p b (C.gates g).rhs⟩
  output := restrictConstWire p b C.output

/-- Restrict input `x_p ← b` in a `B2DAG (m + 1)`, yielding a `B2DAG m`. -/
@[expose] def restrictB2DAG {m : ℕ} (C : B2DAG (m + 1)) (p : Fin (m + 1)) (b : Bool) :
    B2DAG m where
  numGates := C.numGates
  gates := fun g ↦
    ⟨(C.gates g).op, restrictConstWire p b (C.gates g).lhs,
      restrictConstWire p b (C.gates g).rhs⟩
  output := restrictConstWire p b C.output

/-- Pre-restriction 4-input optimal 3-gate `U_2` circuit `((x₀ *₈ x₁) *₈ x₃) *₁₀ x₂`
(constant-free; restricting `x₃ ← true` yields Figure 2's starting circuit `cdjFig2Start`). -/
@[expose] def cdjFig2Pre : U2DAG 4 where
  numGates := 3
  gates := fun g ↦
    if _h0 : g.val = 0 then ⟨.op8_notAnd, .input 0, .input 1⟩
    else if _h1 : g.val = 1 then ⟨.op8_notAnd, .gate ⟨0, by omega⟩, .input 3⟩
    else ⟨.op10_andNot, .gate ⟨1, by omega⟩, .input 2⟩
  output := .gate ⟨2, by decide⟩

/-- Exact 3-gate `U_2` circuit of Figure 2 (`04-U2-B2-Simp.tex`), obtained by restricting
`x₃ ← true` in the optimal circuit `cdjFig2Pre`:
- Gate 0: `x₀ *₈ x₁`,
- Gate 1: `(gate 0) *₈ true`,
- Gate 2: `(gate 1) *₁₀ x₂`. -/
@[expose] def cdjFig2Start : U2DAG 3 where
  numGates := 3
  gates := fun g ↦
    if _h0 : g.val = 0 then ⟨.op8_notAnd, .input 0, .input 1⟩
    else if _h1 : g.val = 1 then ⟨.op8_notAnd, .gate ⟨0, by omega⟩, .const true⟩
    else ⟨.op10_andNot, .gate ⟨1, by omega⟩, .input 2⟩
  output := .gate ⟨2, by decide⟩

/-- Restricting `x₃ ← true` in `cdjFig2Pre` yields `cdjFig2Start` identically. -/
theorem restrictU2DAG_cdjFig2Pre :
    restrictU2DAG cdjFig2Pre ⟨3, by decide⟩ true = cdjFig2Start := by
  refine u2DAG_ext_eq (fun g ↦ ?_) rfl
  rcases g with ⟨v, hv⟩
  have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by change v < 3 at hv; omega
  rcases hv3 with rfl | rfl | rfl <;> rfl

/-- Intermediate circuit of Figure 2(a) after folding `(gate 0) *₈ true → *₄(gate 0, true)`. -/
@[expose] def cdjFig2Mid : U2DAG 3 :=
  relabelU2GateOp cdjFig2Start ⟨1, by decide⟩ (U2Op.op8_notAnd.foldConstRight true)

/-- Figure 2(b) ("pushing up to consumer": `*₁₀ → *₁₄`, gates `(*₈, *₁₄)`). -/
@[expose] def cdjFig2Consumer : U2DAG 3 where
  numGates := 2
  gates := fun g ↦
    if _h0 : g.val = 0 then ⟨.op8_notAnd, .input 0, .input 1⟩
    else ⟨.op14_nor, .gate ⟨0, by omega⟩, .input 2⟩
  output := .gate ⟨1, by decide⟩

/-- Figure 2(c) ("pushing down to producer": `*₈ → *₇`, gates `(*₇, *₁₀)`). -/
@[expose] def cdjFig2Producer : U2DAG 3 where
  numGates := 2
  gates := fun g ↦
    if _h0 : g.val = 0 then ⟨.op7_orNot, .input 0, .input 1⟩
    else ⟨.op10_andNot, .gate ⟨0, by omega⟩, .input 2⟩
  output := .gate ⟨1, by decide⟩

/-- Pre-restriction 4-input optimal 3-gate `B_2` circuit `((x₀ *₈ x₁) *₈ x₃) ⊕ x₂`
(constant-free; restricting `x₃ ← true` yields `cdjXorStart`). -/
@[expose] def cdjXorPre : B2DAG 4 where
  numGates := 3
  gates := fun g ↦
    if _h0 : g.val = 0 then ⟨U2Op.op8_notAnd.toB2Op, .input 0, .input 1⟩
    else if _h1 : g.val = 1 then ⟨U2Op.op8_notAnd.toB2Op, .gate ⟨0, by omega⟩, .input 3⟩
    else ⟨B2Op.xorOp, .gate ⟨1, by omega⟩, .input 2⟩
  output := .gate ⟨2, by decide⟩

/-- Live-`XOR` 3-gate `B_2` circuit `((x₀ *₈ x₁) *₈ true) ⊕ x₂`: pushing the intermediate `*₄`
negation up flips `⊕ → ⊙` (`cdjXorConsumer`), while pushing down flips `*₈ → *₇`
(`cdjXorProducer`). -/
@[expose] def cdjXorStart : B2DAG 3 where
  numGates := 3
  gates := fun g ↦
    if _h0 : g.val = 0 then ⟨U2Op.op8_notAnd.toB2Op, .input 0, .input 1⟩
    else if _h1 : g.val = 1 then ⟨U2Op.op8_notAnd.toB2Op, .gate ⟨0, by omega⟩, .const true⟩
    else ⟨B2Op.xorOp, .gate ⟨1, by omega⟩, .input 2⟩
  output := .gate ⟨2, by decide⟩

/-- Restricting `x₃ ← true` in `cdjXorPre` yields `cdjXorStart` identically. -/
theorem restrictB2DAG_cdjXorPre :
    restrictB2DAG cdjXorPre ⟨3, by decide⟩ true = cdjXorStart := by
  refine b2DAG_ext_eq (fun g ↦ ?_) rfl
  rcases g with ⟨v, hv⟩
  have hv3 : v = 0 ∨ v = 1 ∨ v = 2 := by change v < 3 at hv; omega
  rcases hv3 with rfl | rfl | rfl <;> rfl

/-- `B_2` normal form obtained from `cdjXorStart` by pushing negation up (`⊕ → ⊙`). -/
@[expose] def cdjXorConsumer : B2DAG 3 where
  numGates := 2
  gates := fun g ↦
    if _h0 : g.val = 0 then ⟨U2Op.op8_notAnd.toB2Op, .input 0, .input 1⟩
    else ⟨B2Op.xnorOp, .gate ⟨0, by omega⟩, .input 2⟩
  output := .gate ⟨1, by decide⟩

/-- `B_2` normal form obtained from `cdjXorStart` by pushing negation down (`*₈ → *₇`). -/
@[expose] def cdjXorProducer : B2DAG 3 where
  numGates := 2
  gates := fun g ↦
    if _h0 : g.val = 0 then ⟨U2Op.op7_orNot.toB2Op, .input 0, .input 1⟩
    else ⟨B2Op.xorOp, .gate ⟨0, by omega⟩, .input 2⟩
  output := .gate ⟨1, by decide⟩

/-- Closed-form evaluation of `cdjFig2Pre`. -/
theorem cdjFig2Pre_eval (x : BitString 4) :
    cdjFig2Pre.eval x = ((!(!x 0 && x 1) && x 3) && !(x 2)) := by
  change cdjFig2Pre.gateVals x cdjFig2Pre.numGates le_rfl ⟨2, by decide⟩ = _
  rw [U2DAG.gateVals_eq cdjFig2Pre x ⟨2, by decide⟩]
  change (cdjFig2Pre.gateVals x cdjFig2Pre.numGates le_rfl ⟨1, by decide⟩ && !x 2) = _
  rw [U2DAG.gateVals_eq cdjFig2Pre x ⟨1, by decide⟩]
  change ((!cdjFig2Pre.gateVals x cdjFig2Pre.numGates le_rfl ⟨0, by decide⟩ && x 3) && !x 2) = _
  rw [U2DAG.gateVals_eq cdjFig2Pre x ⟨0, by decide⟩]; rfl

/-- Closed-form evaluation of `cdjFig2Consumer`. -/
theorem cdjFig2Consumer_eval (x : BitString 3) :
    cdjFig2Consumer.eval x = (!(!x 0 && x 1) && !(x 2)) := by
  change cdjFig2Consumer.gateVals x cdjFig2Consumer.numGates le_rfl ⟨1, by decide⟩ = _
  rw [U2DAG.gateVals_eq cdjFig2Consumer x ⟨1, by decide⟩]
  change (!cdjFig2Consumer.gateVals x cdjFig2Consumer.numGates le_rfl ⟨0, by decide⟩ && !x 2) = _
  rw [U2DAG.gateVals_eq cdjFig2Consumer x ⟨0, by decide⟩]; rfl

/-- Closed-form evaluation of `cdjXorPre`. -/
theorem cdjXorPre_eval (x : BitString 4) :
    cdjXorPre.eval x = xor (!(!x 0 && x 1) && x 3) (x 2) := by
  change cdjXorPre.gateVals x cdjXorPre.numGates le_rfl ⟨2, by decide⟩ = _
  rw [B2DAG.gateVals_eq cdjXorPre x ⟨2, by decide⟩]
  change B2Op.xorOp.eval
    (cdjXorPre.gateVals x cdjXorPre.numGates le_rfl ⟨1, by decide⟩) (x 2) = _
  rw [B2DAG.gateVals_eq cdjXorPre x ⟨1, by decide⟩]
  change B2Op.xorOp.eval (U2Op.op8_notAnd.toB2Op.eval
    (cdjXorPre.gateVals x cdjXorPre.numGates le_rfl ⟨0, by decide⟩) (x 3)) (x 2) = _
  rw [B2DAG.gateVals_eq cdjXorPre x ⟨0, by decide⟩]
  change B2Op.xorOp.eval (U2Op.op8_notAnd.toB2Op.eval
    (U2Op.op8_notAnd.toB2Op.eval (x 0) (x 1)) (x 3)) (x 2) = _
  rw [B2Op.eval_xorOp, U2Op.eval_toB2Op, U2Op.eval_toB2Op]; rfl

/-- Closed-form evaluation of `cdjXorConsumer`. -/
theorem cdjXorConsumer_eval (x : BitString 3) :
    cdjXorConsumer.eval x = !(xor (!x 0 && x 1) (x 2)) := by
  change cdjXorConsumer.gateVals x cdjXorConsumer.numGates le_rfl ⟨1, by decide⟩ = _
  rw [B2DAG.gateVals_eq cdjXorConsumer x ⟨1, by decide⟩]
  change B2Op.xnorOp.eval
    (cdjXorConsumer.gateVals x cdjXorConsumer.numGates le_rfl ⟨0, by decide⟩) (x 2) = _
  rw [B2DAG.gateVals_eq cdjXorConsumer x ⟨0, by decide⟩]
  change B2Op.xnorOp.eval (U2Op.op8_notAnd.toB2Op.eval (x 0) (x 1)) (x 2) = _
  rw [B2Op.eval_xnorOp, U2Op.eval_toB2Op]; rfl

/-- **Optimality of `cdjFig2Pre`** (`3` gates, optimal over both `B_2` and `U_2`): every `B_2`
circuit computing `cdjFig2Pre.eval` has size at least `3 = cdjFig2Pre.numGates`. -/
theorem cdjFig2Pre_optimal (c : Circuit b2Signature 4 1)
    (hc : ∀ x, c.eval b2Interpretation x 0 = cdjFig2Pre.eval x) :
    cdjFig2Pre.numGates ≤ c.size := by
  have hess : ∀ i ∈ (Finset.univ : Finset (Fin 4)), EssentialAt cdjFig2Pre.eval i := by
    intro i _
    fin_cases i
    · refine ⟨![false, true, false, true], ![true, true, false, true],
        fun k hk ↦ by fin_cases k <;> simp_all, ?_⟩
      simp [cdjFig2Pre_eval]
    · refine ⟨![false, false, false, true], ![false, true, false, true],
        fun k hk ↦ by fin_cases k <;> simp_all, ?_⟩
      simp [cdjFig2Pre_eval]
    · refine ⟨![true, false, false, true], ![true, false, true, true],
        fun k hk ↦ by fin_cases k <;> simp_all, ?_⟩
      simp [cdjFig2Pre_eval]
    · refine ⟨![true, false, false, false], ![true, false, false, true],
        fun k hk ↦ by fin_cases k <;> simp_all, ?_⟩
      simp [cdjFig2Pre_eval]
  have hle := b2_size_ge_of_essential c hc hess
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  change 3 ≤ c.size; omega

/-- **Optimality of Figure 2 normal forms** (`2` gates, optimal over `B_2` and `U_2`). -/
theorem cdjFig2_normalForms_optimal (c : Circuit b2Signature 3 1)
    (hc : ∀ x, c.eval b2Interpretation x 0 = cdjFig2Consumer.eval x) :
    cdjFig2Consumer.numGates ≤ c.size := by
  have hess : ∀ i ∈ (Finset.univ : Finset (Fin 3)), EssentialAt cdjFig2Consumer.eval i := by
    intro i _
    fin_cases i
    · refine ⟨![false, true, false], ![true, true, false],
        fun k hk ↦ by fin_cases k <;> simp_all, ?_⟩
      simp [cdjFig2Consumer_eval]
    · refine ⟨![false, false, false], ![false, true, false],
        fun k hk ↦ by fin_cases k <;> simp_all, ?_⟩
      simp [cdjFig2Consumer_eval]
    · refine ⟨![true, false, false], ![true, false, true],
        fun k hk ↦ by fin_cases k <;> simp_all, ?_⟩
      simp [cdjFig2Consumer_eval]
  have hle := b2_size_ge_of_essential c hc hess
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  change 2 ≤ c.size; omega

/-- **Optimality of `cdjXorPre`** (`3` gates, optimal over `B_2`). -/
theorem cdjXorPre_optimal (c : Circuit b2Signature 4 1)
    (hc : ∀ x, c.eval b2Interpretation x 0 = cdjXorPre.eval x) :
    cdjXorPre.numGates ≤ c.size := by
  have hess : ∀ i ∈ (Finset.univ : Finset (Fin 4)), EssentialAt cdjXorPre.eval i := by
    intro i _
    fin_cases i
    · refine ⟨![false, true, false, true], ![true, true, false, true],
        fun k hk ↦ by fin_cases k <;> simp_all, ?_⟩
      simp [cdjXorPre_eval]
    · refine ⟨![false, false, false, true], ![false, true, false, true],
        fun k hk ↦ by fin_cases k <;> simp_all, ?_⟩
      simp [cdjXorPre_eval]
    · refine ⟨![false, false, false, false], ![false, false, true, false],
        fun k hk ↦ by fin_cases k <;> simp_all, ?_⟩
      simp [cdjXorPre_eval]
    · refine ⟨![true, false, false, false], ![true, false, false, true],
        fun k hk ↦ by fin_cases k <;> simp_all, ?_⟩
      simp [cdjXorPre_eval]
  have hle := b2_size_ge_of_essential c hc hess
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  change 3 ≤ c.size; omega

/-- **Optimality of `cdjXorConsumer` and `cdjXorProducer`** (`2` gates, optimal over `B_2`). -/
theorem cdjXor_normalForms_optimal (c : Circuit b2Signature 3 1)
    (hc : ∀ x, c.eval b2Interpretation x 0 = cdjXorConsumer.eval x) :
    cdjXorConsumer.numGates ≤ c.size := by
  have hess : ∀ i ∈ (Finset.univ : Finset (Fin 3)), EssentialAt cdjXorConsumer.eval i := by
    intro i _
    fin_cases i
    · refine ⟨![false, true, false], ![true, true, false],
        fun k hk ↦ by fin_cases k <;> simp_all, ?_⟩
      simp [cdjXorConsumer_eval]
    · refine ⟨![false, false, false], ![false, true, false],
        fun k hk ↦ by fin_cases k <;> simp_all, ?_⟩
      simp [cdjXorConsumer_eval]
    · refine ⟨![false, false, false], ![false, false, true],
        fun k hk ↦ by fin_cases k <;> simp_all, ?_⟩
      simp [cdjXorConsumer_eval]
  have hle := b2_size_ge_of_essential c hc hess
  simp only [Finset.card_univ, Fintype.card_fin] at hle
  change 2 ≤ c.size; omega

/-- Input-extreme witness (`04-U2-B2-Simp.tex:43`): `*₁₁(*₄(x₀, true), x₁)`. Gate `0` is a
superfluous negation whose input is primary wire `x₀`, so pushing down is impossible and
pushing up (`pushNegConsumer`) is required. -/
@[expose] def cdjNegOfInput : U2DAG 2 where
  numGates := 2
  gates := fun g ↦
    if _h0 : g.val = 0 then ⟨.op4_notFst, .input 0, .const true⟩
    else ⟨.op11_and, .gate ⟨0, by omega⟩, .input 1⟩
  output := .gate ⟨1, by decide⟩

/-- Output-extreme witness (`04-U2-B2-Simp.tex:43`): `*₄(x₀ *₈ x₁, true)`. Gate `1` is the circuit
output, so pushing up is impossible and pushing down (`pushNegProducer`) is required. -/
@[expose] def cdjNegAtOutput : U2DAG 2 where
  numGates := 2
  gates := fun g ↦
    if _h0 : g.val = 0 then ⟨.op8_notAnd, .input 0, .input 1⟩
    else ⟨.op4_notFst, .gate ⟨0, by omega⟩, .const true⟩
  output := .gate ⟨1, by decide⟩

/-- Necessity of both push directions (`04-U2-B2-Simp.tex:43`): `cdjNegOfInput` can push up but
has no producer gate below gate `0`, whereas `cdjNegAtOutput` can push down but cannot push up
past the output wire. -/
theorem u2_both_push_directions_necessary :
    (∃ C', U2Step cdjNegOfInput C' ∧ C'.numGates = 1) ∧
    (∀ d : Fin cdjNegOfInput.numGates, ¬ (d.val < 0)) ∧
    (∃ C', U2Step cdjNegAtOutput C' ∧ C'.numGates = 1) ∧
    canPushNegConsumersU2 cdjNegAtOutput ⟨1, by decide⟩ = false := by
  refine ⟨⟨pushNegConsumersU2 cdjNegOfInput ⟨0, by decide⟩ (.input 0),
      U2Step.pushNegConsumer ⟨0, by decide⟩ (.input 0)
        (isU2NegOf_of_op4_notFst _ _) (by decide), rfl⟩,
    fun _ h ↦ Nat.not_lt_zero _ h,
    ⟨pushNegProducerU2 cdjNegAtOutput ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide),
      U2Step.pushNegProducer ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
        (by decide) (by decide) (isU2NegOf_of_op4_notFst _ _), rfl⟩,
    by decide⟩

/-! ## 4. Observation `\label{obs:u2-b2-not-confluent}` (`U_2` and `B_2` Non-Confluence) -/

private theorem b2DAG_normal_of_clean_two (C : B2DAG 3) (hlen : C.numGates = 2)
    (hp0 : (C.gates ⟨0, by omega⟩).op.isProper = true)
    (hp1 : (C.gates ⟨1, by omega⟩).op.isProper = true)
    (hlc0 : (C.gates ⟨0, by omega⟩).lhs.isConst = false)
    (hrc0 : (C.gates ⟨0, by omega⟩).rhs.isConst = false)
    (hlc1 : (C.gates ⟨1, by omega⟩).lhs.isConst = false)
    (hrc1 : (C.gates ⟨1, by omega⟩).rhs.isConst = false)
    (hdup0 : (C.gates ⟨0, by omega⟩).lhs ≠ (C.gates ⟨0, by omega⟩).rhs)
    (hdup1 : (C.gates ⟨1, by omega⟩).lhs ≠ (C.gates ⟨1, by omega⟩).rhs)
    (hfan0 : b2Fanout C ⟨0, by omega⟩ = 1)
    (hfan1 : b2Fanout C ⟨1, by omega⟩ = 1) :
    Normal (@B2Step 3) C := by
  have hg_prop : ∀ g : Fin C.numGates, (C.gates g).op.isProper = true := by
    rintro ⟨v, hv⟩
    have hv2 : v = 0 ∨ v = 1 := by omega
    rcases hv2 with rfl | rfl
    · exact hp0
    · exact hp1
  have hg_not_neg : ∀ (g : Fin C.numGates) (w : ConstWire 3 g.val),
      isB2NegOf (C.gates g) w = false :=
    fun g w ↦ isB2NegOf_eq_false_of_isProper (hg_prop g) w
  rintro ⟨C_next, hst⟩
  cases hst with
  | foldProperConstLeft g _ _ hlhs =>
    rcases g with ⟨v, hv⟩
    have hv2 : v = 0 ∨ v = 1 := by omega
    rcases hv2 with rfl | rfl
    · rw [hlhs] at hlc0; cases hlc0
    · rw [hlhs] at hlc1; cases hlc1
  | foldProperConstRight g _ _ hrhs =>
    rcases g with ⟨v, hv⟩
    have hv2 : v = 0 ∨ v = 1 := by omega
    rcases hv2 with rfl | rfl
    · rw [hrhs] at hrc0; cases hrc0
    · rw [hrhs] at hrc1; cases hrc1
  | foldProperDup g _ hdup =>
    rcases g with ⟨v, hv⟩
    have hv2 : v = 0 ∨ v = 1 := by omega
    rcases hv2 with rfl | rfl
    · exact hdup0 hdup
    · exact hdup1 hdup
  | foldProperNegDupRight d _ _ w _ hneg _ _ =>
    rw [hg_not_neg d w] at hneg; cases hneg
  | foldProperNegDupLeft d _ _ w _ hneg _ _ =>
    rw [hg_not_neg d w] at hneg; cases hneg
  | elimTrivialGate g _ htriv =>
    rw [trivialB2Repl_eq_none_of_isProper (hg_prop g)] at htriv; cases htriv
  | elimDeadGate d hdead =>
    rcases d with ⟨v, hv⟩
    have hv2 : v = 0 ∨ v = 1 := by omega
    rcases hv2 with rfl | rfl
    · rw [hfan0] at hdead; cases hdead
    · rw [hfan1] at hdead; cases hdead
  | pushNegConsumer g u hneg _ =>
    rw [hg_not_neg g u] at hneg; cases hneg
  | pushNegProducer _ g hdg _ _ hneg =>
    rw [hg_not_neg g (.gate ⟨_, hdg⟩)] at hneg; cases hneg

private theorem normal_eq_of_reflTransGen {α : Type*} {r : α → α → Prop} {a b : α}
    (hn : Normal r a) (h : ReflTransGen r a b) : a = b := by
  induction h with
  | refl => rfl
  | @tail c d _ hcd ih =>
    subst ih
    exact False.elim (hn ⟨d, hcd⟩)

/-- **Observation `\label{obs:u2-b2-not-confluent}` (`U_2`, `04-U2-B2-Simp.tex:47-49`)**:
syntactic `U_2` gate-elimination rewriting is terminating and semantics-preserving, yet **not
confluent** — even when starting from the restriction of the optimal 3-gate circuit `cdjFig2Pre`
and reaching two optimal 2-gate normal forms `cdjFig2Consumer` and `cdjFig2Producer` that are
neither isomorphic (`U2DAGIso`) nor bisimilar (`U2Bisimilar`). -/
theorem u2_simplification_not_confluent :
    Terminating (@U2Step 3) ∧
    ReflTransGen (@U2Step 3) cdjFig2Start cdjFig2Consumer ∧
    ReflTransGen (@U2Step 3) cdjFig2Start cdjFig2Producer ∧
    Normal (@U2Step 3) cdjFig2Consumer ∧
    Normal (@U2Step 3) cdjFig2Producer ∧
    ¬ U2DAGIso cdjFig2Consumer cdjFig2Producer ∧
    ¬ U2Bisimilar cdjFig2Consumer cdjFig2Producer ∧
    ¬ Confluent (@U2Step 3) := by
  have hs0 : U2Step cdjFig2Start cdjFig2Mid :=
    U2Step.foldProperConstRight ⟨1, by decide⟩ true rfl rfl
  have hs_cons_raw : U2Step cdjFig2Mid
      (pushNegConsumersU2 cdjFig2Mid ⟨1, by decide⟩ (.gate ⟨0, by decide⟩)) :=
    U2Step.pushNegConsumer ⟨1, by decide⟩ (.gate ⟨0, by decide⟩)
      (isU2NegOf_of_op4_notFst _ _) (by decide)
  have heq_cons : pushNegConsumersU2 cdjFig2Mid ⟨1, by decide⟩ (.gate ⟨0, by decide⟩) =
      cdjFig2Consumer := by
    apply u2DAG_ext_eq
    · rintro ⟨v, hv⟩
      have hv2 : v = 0 ∨ v = 1 := by change v < 2 at hv; omega
      rcases hv2 with rfl | rfl <;> rfl
    · rfl
  have hs_cons : U2Step cdjFig2Mid cdjFig2Consumer := heq_cons ▸ hs_cons_raw
  have hs_prod_raw : U2Step cdjFig2Mid
      (pushNegProducerU2 cdjFig2Mid ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) :=
    U2Step.pushNegProducer ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      (by decide) (by decide) (isU2NegOf_of_op4_notFst _ _)
  have heq_prod : pushNegProducerU2 cdjFig2Mid ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) =
      cdjFig2Producer := by
    apply u2DAG_ext_eq
    · rintro ⟨v, hv⟩
      have hv2 : v = 0 ∨ v = 1 := by change v < 2 at hv; omega
      rcases hv2 with rfl | rfl <;> rfl
    · rfl
  have hs_prod : U2Step cdjFig2Mid cdjFig2Producer := heq_prod ▸ hs_prod_raw
  have hst_cons : ReflTransGen (@U2Step 3) cdjFig2Start cdjFig2Consumer :=
    ReflTransGen.tail (ReflTransGen.single hs0) hs_cons
  have hst_prod : ReflTransGen (@U2Step 3) cdjFig2Start cdjFig2Producer :=
    ReflTransGen.tail (ReflTransGen.single hs0) hs_prod
  have hnf_b2_cons : Normal (@B2Step 3) cdjFig2Consumer.toB2DAG :=
    b2DAG_normal_of_clean_two cdjFig2Consumer.toB2DAG rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro h; injection h with h; exact Nat.zero_ne_one (congrArg Fin.val h))
      (by intro h; cases h) (by decide) (by decide)
  have hnf_b2_prod : Normal (@B2Step 3) cdjFig2Producer.toB2DAG :=
    b2DAG_normal_of_clean_two cdjFig2Producer.toB2DAG rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro h; injection h with h; exact Nat.zero_ne_one (congrArg Fin.val h))
      (by intro h; cases h) (by decide) (by decide)
  have hnf_cons : Normal (@U2Step 3) cdjFig2Consumer :=
    fun ⟨D, h⟩ ↦ hnf_b2_cons ⟨D.toB2DAG, h.toB2Step⟩
  have hnf_prod : Normal (@U2Step 3) cdjFig2Producer :=
    fun ⟨D, h⟩ ↦ hnf_b2_prod ⟨D.toB2DAG, h.toB2Step⟩
  have hno_iso : ¬ U2DAGIso cdjFig2Consumer cdjFig2Producer := by
    rw [u2DAGIso_iff]
    rintro ⟨e, hgates, _⟩
    have h0 := (hgates ⟨0, by decide⟩).1
    have hd : (cdjFig2Consumer.gates ⟨0, by decide⟩).op = .op8_notAnd := rfl
    rw [hd] at h0
    rcases he : e ⟨0, by decide⟩ with ⟨v, hv⟩
    have hv2 : v = 0 ∨ v = 1 := by change v < 2 at hv; omega
    rcases hv2 with rfl | rfl <;> (rw [he] at h0; cases h0)
  have hno_bisim : ¬ U2Bisimilar cdjFig2Consumer cdjFig2Producer := by
    rw [u2Bisimilar_iff, u2Unroll_gate cdjFig2Consumer ⟨1, by decide⟩ rfl,
      u2Unroll_gate cdjFig2Producer ⟨1, by decide⟩ rfl,
      u2UnrollAt_lt cdjFig2Consumer (by decide), u2UnrollAt_lt cdjFig2Producer (by decide)]
    intro hb
    injection hb with hop_eq
    cases hop_eq
  have hnot_conf : ¬ Confluent (@U2Step 3) := by
    intro hconf
    rcases hconf hst_cons hst_prod with ⟨z, hz1, hz2⟩
    have heq : cdjFig2Consumer = cdjFig2Producer :=
      (normal_eq_of_reflTransGen hnf_cons hz1).trans
        (normal_eq_of_reflTransGen hnf_prod hz2).symm
    let firstOp (C : U2DAG 3) : Option U2Op :=
      if h : 0 < C.numGates then some (C.gates ⟨0, h⟩).op else none
    have h1 : firstOp cdjFig2Consumer = firstOp cdjFig2Producer := congrArg firstOp heq
    cases h1
  exact ⟨u2Step_terminating 3, hst_cons, hst_prod, hnf_cons, hnf_prod,
    hno_iso, hno_bisim, hnot_conf⟩

/-- Concrete `XOR` self-cancellation circuit `x₀ ⊕ x₀` (`1` gate) reducing in 2 `B2Step`s to
`.const false`. -/
@[expose] def xorSelfCancelDAG : B2DAG 1 where
  numGates := 1
  gates := fun _ ↦ ⟨B2Op.xorOp, .input 0, .input 0⟩
  output := .gate ⟨0, by decide⟩

/-- Zero-gate constant-`false` `B2DAG 1`. -/
@[expose] def xorZeroNormalDAG : B2DAG 1 where
  numGates := 0
  gates := fun g ↦ g.elim0
  output := .const false

/-- Witness that `B2Step` actively simplifies `x₀ ⊕ x₀ →² 0` via `foldProperDup` and
`elimTrivialGate`. -/
theorem b2_xor_self_cancel_to_zero :
    RelatesInSteps (@B2Step 1) xorSelfCancelDAG xorZeroNormalDAG 2 ∧
    Normal (@B2Step 1) xorZeroNormalDAG ∧
    xorZeroNormalDAG.eval = xorSelfCancelDAG.eval := by
  let mid := relabelB2GateOp xorSelfCancelDAG ⟨0, by decide⟩ B2Op.xorOp.foldDup
  have hs1 : B2Step xorSelfCancelDAG mid :=
    B2Step.foldProperDup ⟨0, by decide⟩ (by decide) rfl
  have hs2_raw : B2Step mid (deleteAndRedirectB2 mid ⟨0, by decide⟩ (.const false)) :=
    B2Step.elimTrivialGate ⟨0, by decide⟩ (.const false) (by
      have hg : mid.gates ⟨0, by decide⟩ = ⟨U2Op.op2_false.toB2Op, .input 0, .input 0⟩ :=
        relabelB2GateOp_gates_self xorSelfCancelDAG ⟨0, by decide⟩ B2Op.xorOp.foldDup
      rw [hg]
      exact trivialB2Repl_of_false _ _)
  have heq : deleteAndRedirectB2 mid ⟨0, by decide⟩ (.const false) = xorZeroNormalDAG := by
    apply b2DAG_ext_eq
    · exact fun k ↦ k.elim0
    · rfl
  have hs2 : B2Step mid xorZeroNormalDAG := heq ▸ hs2_raw
  refine ⟨RelatesInSteps.tail _ _ _ _ (RelatesInSteps.tail _ _ _ _ (RelatesInSteps.refl _) hs1) hs2,
    fun ⟨D, hst⟩ ↦ ?_, hs2.eval_eq.trans hs1.eval_eq⟩
  cases hst with
  | foldProperConstLeft g => exact g.elim0
  | foldProperConstRight g => exact g.elim0
  | foldProperDup g => exact g.elim0
  | foldProperNegDupRight d => exact d.elim0
  | foldProperNegDupLeft d => exact d.elim0
  | elimTrivialGate g => exact g.elim0
  | elimDeadGate d => exact d.elim0
  | pushNegConsumer g => exact g.elim0
  | pushNegProducer d => exact d.elim0

/-- **Observation `\label{obs:u2-b2-not-confluent}` (`B_2`, `04-U2-B2-Simp.tex:47-49`)**:
genuine 16-operator `B_2` (`U_2 ∪ {⊕, ⊙}`) gate-elimination rewriting is terminating and
semantics-preserving, yet **not confluent** — witnessed both by the embedded Figure 2 `U_2` pair
and by the optimal live-`XOR`/`XNOR` pair `(cdjXorConsumer, cdjXorProducer)` reachable from
`cdjXorStart`, which are `B2Step`-normal, non-isomorphic (`¬B2DAGIso`), and non-bisimilar
(`¬B2Bisimilar`). -/
theorem b2_simplification_not_confluent :
    Terminating (@B2Step 3) ∧
    ¬ Confluent (@B2Step 3) ∧
    ReflTransGen (@B2Step 3) cdjFig2Start.toB2DAG cdjFig2Consumer.toB2DAG ∧
    ReflTransGen (@B2Step 3) cdjFig2Start.toB2DAG cdjFig2Producer.toB2DAG ∧
    Normal (@B2Step 3) cdjFig2Consumer.toB2DAG ∧
    Normal (@B2Step 3) cdjFig2Producer.toB2DAG ∧
    ¬ B2DAGIso cdjFig2Consumer.toB2DAG cdjFig2Producer.toB2DAG ∧
    ReflTransGen (@B2Step 3) cdjXorStart cdjXorConsumer ∧
    ReflTransGen (@B2Step 3) cdjXorStart cdjXorProducer ∧
    Normal (@B2Step 3) cdjXorConsumer ∧
    Normal (@B2Step 3) cdjXorProducer ∧
    ¬ B2DAGIso cdjXorConsumer cdjXorProducer ∧
    ¬ B2Bisimilar cdjXorConsumer cdjXorProducer := by
  rcases u2_simplification_not_confluent with ⟨_, hst_u2_c, hst_u2_p, _, _, _, _, _⟩
  have hstar_to_b2 : ∀ {A B : U2DAG 3},
      ReflTransGen (@U2Step 3) A B → ReflTransGen (@B2Step 3) A.toB2DAG B.toB2DAG := by
    intro A B hst
    induction hst with
    | refl => exact .refl
    | tail _ hab ih => exact .tail ih hab.toB2Step
  have hnf_fig_c : Normal (@B2Step 3) cdjFig2Consumer.toB2DAG :=
    b2DAG_normal_of_clean_two cdjFig2Consumer.toB2DAG rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro h; injection h with h; exact Nat.zero_ne_one (congrArg Fin.val h))
      (by intro h; cases h) (by decide) (by decide)
  have hnf_fig_p : Normal (@B2Step 3) cdjFig2Producer.toB2DAG :=
    b2DAG_normal_of_clean_two cdjFig2Producer.toB2DAG rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by intro h; injection h with h; exact Nat.zero_ne_one (congrArg Fin.val h))
      (by intro h; cases h) (by decide) (by decide)
  have hno_iso_fig : ¬ B2DAGIso cdjFig2Consumer.toB2DAG cdjFig2Producer.toB2DAG := by
    rw [b2DAGIso_iff]
    rintro ⟨e, hgates, _⟩
    have h0 := (hgates ⟨0, by decide⟩).1
    have hd : (cdjFig2Consumer.toB2DAG.gates ⟨0, by decide⟩).op = U2Op.op8_notAnd.toB2Op := rfl
    rw [hd] at h0
    rcases he : e ⟨0, by decide⟩ with ⟨v, hv⟩
    have hv2 : v = 0 ∨ v = 1 := by change v < 2 at hv; omega
    rcases hv2 with rfl | rfl <;> (rw [he] at h0; cases h0)
  let xorMid := relabelB2GateOp cdjXorStart ⟨1, by decide⟩
    (U2Op.op8_notAnd.toB2Op.foldConstRight true)
  have hxor0 : B2Step cdjXorStart xorMid :=
    B2Step.foldProperConstRight ⟨1, by decide⟩ true rfl rfl
  have hxor_neg : isB2NegOf (xorMid.gates ⟨1, by decide⟩) (.gate ⟨0, by decide⟩) = true := by
    have hg : xorMid.gates ⟨1, by decide⟩ =
        ⟨U2Op.op4_notFst.toB2Op, .gate ⟨0, by decide⟩, .const true⟩ :=
      relabelB2GateOp_gates_self cdjXorStart ⟨1, by decide⟩
        (U2Op.op8_notAnd.toB2Op.foldConstRight true)
    rw [hg]
    exact isB2NegOf_of_notFst _ _
  have hxor_c_raw : B2Step xorMid
      (pushNegConsumersB2 xorMid ⟨1, by decide⟩ (.gate ⟨0, by decide⟩)) :=
    B2Step.pushNegConsumer ⟨1, by decide⟩ (.gate ⟨0, by decide⟩) hxor_neg (by decide)
  have heq_xor_c : pushNegConsumersB2 xorMid ⟨1, by decide⟩ (.gate ⟨0, by decide⟩) =
      cdjXorConsumer := by
    apply b2DAG_ext_eq
    · rintro ⟨v, hv⟩
      have hv2 : v = 0 ∨ v = 1 := by change v < 2 at hv; omega
      rcases hv2 with rfl | rfl <;> rfl
    · rfl
  have hxor_c : B2Step xorMid cdjXorConsumer := heq_xor_c ▸ hxor_c_raw
  have hxor_p_raw : B2Step xorMid
      (pushNegProducerB2 xorMid ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)) :=
    B2Step.pushNegProducer ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide)
      (by decide) (by decide) hxor_neg
  have heq_xor_p : pushNegProducerB2 xorMid ⟨0, by decide⟩ ⟨1, by decide⟩ (by decide) =
      cdjXorProducer := by
    apply b2DAG_ext_eq
    · rintro ⟨v, hv⟩
      have hv2 : v = 0 ∨ v = 1 := by change v < 2 at hv; omega
      rcases hv2 with rfl | rfl <;> rfl
    · rfl
  have hxor_p : B2Step xorMid cdjXorProducer := heq_xor_p ▸ hxor_p_raw
  have hst_xor_c : ReflTransGen (@B2Step 3) cdjXorStart cdjXorConsumer :=
    ReflTransGen.tail (ReflTransGen.single hxor0) hxor_c
  have hst_xor_p : ReflTransGen (@B2Step 3) cdjXorStart cdjXorProducer :=
    ReflTransGen.tail (ReflTransGen.single hxor0) hxor_p
  have hnf_xor_c : Normal (@B2Step 3) cdjXorConsumer :=
    b2DAG_normal_of_clean_two cdjXorConsumer rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [cdjXorConsumer]) (by simp [cdjXorConsumer])
      (by decide) (by decide)
  have hnf_xor_p : Normal (@B2Step 3) cdjXorProducer :=
    b2DAG_normal_of_clean_two cdjXorProducer rfl
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by simp [cdjXorProducer]) (by simp [cdjXorProducer])
      (by decide) (by decide)
  have hno_iso_xor : ¬ B2DAGIso cdjXorConsumer cdjXorProducer := by
    rw [b2DAGIso_iff]
    rintro ⟨e, hgates, _⟩
    have h1 := (hgates ⟨1, by decide⟩).1
    have hd : (cdjXorConsumer.gates ⟨1, by decide⟩).op = B2Op.xnorOp := rfl
    rw [hd] at h1
    rcases he : e ⟨1, by decide⟩ with ⟨v, hv⟩
    have hv2 : v = 0 ∨ v = 1 := by change v < 2 at hv; omega
    rcases hv2 with rfl | rfl <;> (rw [he] at h1; cases h1)
  have hno_bisim_xor : ¬ B2Bisimilar cdjXorConsumer cdjXorProducer := by
    rw [b2Bisimilar_iff, b2Unroll_gate cdjXorConsumer ⟨1, by decide⟩ rfl,
      b2Unroll_gate cdjXorProducer ⟨1, by decide⟩ rfl,
      b2UnrollAt_lt cdjXorConsumer (by decide), b2UnrollAt_lt cdjXorProducer (by decide)]
    intro hb
    injection hb with hop_eq
    cases hop_eq
  have hnot_conf : ¬ Confluent (@B2Step 3) := by
    intro hconf
    rcases hconf hst_xor_c hst_xor_p with ⟨z, hz1, hz2⟩
    have heq : cdjXorConsumer = cdjXorProducer :=
      (normal_eq_of_reflTransGen hnf_xor_c hz1).trans
        (normal_eq_of_reflTransGen hnf_xor_p hz2).symm
    let topOp (C : B2DAG 3) : Option B2Op :=
      if h : 1 < C.numGates then some (C.gates ⟨1, h⟩).op else none
    have htop : topOp cdjXorConsumer = topOp cdjXorProducer := congrArg topOp heq
    cases htop
  exact ⟨b2Step_terminating 3, hnot_conf,
    hstar_to_b2 hst_u2_c, hstar_to_b2 hst_u2_p, hnf_fig_c, hnf_fig_p, hno_iso_fig,
    hst_xor_c, hst_xor_p, hnf_xor_c, hnf_xor_p, hno_iso_xor, hno_bisim_xor⟩

end Papers.arxiv_2602_17942
