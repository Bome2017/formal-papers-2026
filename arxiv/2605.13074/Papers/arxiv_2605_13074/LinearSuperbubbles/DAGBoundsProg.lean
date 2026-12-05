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

public import Papers.arxiv_2605_13074.LinearSuperbubbles.DAGSpec
public import Papers.arxiv_2605_13074.LinearSuperbubbles.DFSProg
import CslibFrontier.Tactic.Realize

/-!
# Engine 1 (Word-RAM) Pass 4: `outMax` and `inMin` Boundary Arrays

Implements Pass 4 of Engine 1 (`scanArcsStep`, `scanOutStep`, `fixInMinStep`) and certifies exact
computation of `dagOutMax` and `dagInMin` in `O(n + m)` memory operations over `Basis.exact`.

## Main definitions

* `scanOutStep`, `fixInMinStep`: Word-RAM step programs for computing `dagOutMax` and `dagInMin`.

## Main results

* `scanOut_spec`, `fixInMin_spec`: exact functional and `O(n + m)` cost specifications.
-/

public section

namespace Papers.arxiv_2605_13074

open Cslib.Algorithms.Lean.DFS Cslib.Algorithms.WordRAM.DFS Cslib.DataStructure
open Cslib.WordRAM Cslib.WordRAM.Realization StateTransitionSpec

private theorem csrOffset_succ_fin {n : ℕ} (adj : Fin n → List (Fin n)) (u : Fin n) :
    csrOffset adj (u.val + 1) = csrOffset adj u.val + (adj u).length := by
  simpa [Fin.eta] using csrOffset_succ adj u.isLt

/-! ### Pass 4: Compute `outMaxB` and `inMinB` (`scanArcsStep`, `scanOutStep`, `fixInMinStep`) -/

private def scanArcsStep : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ) → Memory.Prog (ℕ × ℕ)
  | (((((edgeB, posB), (outMaxB, inMinB)), pu), (j, jEnd))) => do
    let v ← Memory.read (edgeB + j)
    let pv ← Memory.read (posB + v)
    let curM ← Memory.read (outMaxB + pu)
    let curI ← Memory.read (inMinB + pv)
    let _ ← (if curM < pv then Memory.write (outMaxB + pu) pv else pure ())
    let _ ← (if pu + 1 < curI then Memory.write (inMinB + pv) (pu + 1) else pure ())
    pure (j + 1, jEnd)

private def scanArcsSafe (w : ℕ) (d : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ))
    (s : Memory.State) : Prop :=
  let ((((edgeB, posB), (outMaxB, inMinB)), pu), (j, _jEnd)) := d
  let v := s.mem (edgeB + j)
  let pv := s.mem (posB + v)
  Fits w (edgeB + j) ∧ Fits w (posB + v) ∧ Fits w (outMaxB + pu) ∧
  Fits w (inMinB + pv) ∧ Fits w (pu + 1) ∧ Fits w (j + 1)

private theorem scanArcsStep_realizes :
    Realizes .exact scanArcsStep
      (WordEncoding.encode (α := (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ)))
      (WordEncoding.encode (α := ℕ × ℕ)) scanArcsSafe (fun _ _ => 0) := by
  unfold scanArcsStep
  realize
  all_goals (
    rcases d with ⟨⟨⟨⟨eB, pB⟩, ⟨omB, imB⟩⟩, pu⟩, ⟨j, jEnd⟩⟩
    dsimp only [scanArcsSafe] at *
    first
    | exact h.1 | exact h.2.1 | exact h.2.2.1 | exact h.2.2.2.1
    | exact h.2.2.2.2.1 | exact h.2.2.2.2.2)

private theorem memoryCost_scanArcsStep_pos (x : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ))
    (s : Memory.State) : 1 ≤ memoryCost (scanArcsStep x) s := by
  rcases x with ⟨⟨⟨⟨eB, pB⟩, ⟨omB, imB⟩⟩, pu⟩, ⟨j, jEnd⟩⟩
  unfold scanArcsStep
  rw [memoryCost_bind', memoryCost_read]
  omega

private theorem memoryCost_scanArcsStep_le (x : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ) × (ℕ × ℕ))
    (s : Memory.State) : memoryCost (scanArcsStep x) s ≤ 6 := by
  rcases x with ⟨⟨⟨⟨eB, pB⟩, ⟨omB, imB⟩⟩, pu⟩, ⟨j, jEnd⟩⟩
  unfold scanArcsStep
  rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
    memoryCost_bind']
  have h1 : ∀ a b t, memoryCost (if a < b then Memory.write (omB + pu) b else pure ()) t ≤ 1 := by
    intro a b t; split_ifs <;> simp [memoryCost_write, memoryCost_pure]
  have h2 : ∀ a b c t, memoryCost (do
      let _ ← (if a < b then Memory.write (imB + c) a else pure ())
      pure (j + 1, jEnd)) t ≤ 1 := by
    intro a b c t
    rw [memoryCost_bind', memoryCost_pure]
    split_ifs <;> simp [memoryCost_write, memoryCost_pure]
  have h1' := h1 (s.mem (omB + pu)) (s.mem (pB + s.mem (eB + j))) s
  have h2' := h2 (pu + 1) (s.mem (imB + s.mem (pB + s.mem (eB + j))))
    (s.mem (pB + s.mem (eB + j)))
    ((Memory.spec 0).clientState s (if s.mem (omB + pu) < s.mem (pB + s.mem (eB + j)) then
      Memory.write (omB + pu) (s.mem (pB + s.mem (eB + j))) else pure ()))
  omega

private theorem scanArcs_spec (G : Graph) (hacyc : IsDigraphAcyclic (toDigraph G)) {w : ℕ}
    {offB edgeB posB outMaxB inMinB : ℕ}
    (hle : edgeB + csrOffset G.adj G.n ≤ posB) (hpo : posB + G.n ≤ outMaxB)
    (hoi : outMaxB + G.n ≤ inMinB) (hfit : Fits w (inMinB + G.n + csrOffset G.adj G.n + 2))
    (u : Fin G.n) {s : Memory.State} (hfri : inMinB + G.n ≤ s.frontier)
    (hcsr : CSRAt G.adj offB edgeB s.mem) (hpos : ∀ x : Fin G.n, s.mem (posB + x.val) = dagPos G x)
    (hom0 : s.mem (outMaxB + dagPos G u) = 0) :
    let j0 := csrOffset G.adj u.val
    let jEnd := csrOffset G.adj (u.val + 1)
    let env := (((edgeB, posB), (outMaxB, inMinB)), dagPos G u)
    let prog := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanArcsStep env (jEnd - j0)
      (j0, jEnd)
    let t := (Memory.spec 0).clientState s prog
    whileSafe (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanArcsStep scanArcsSafe w env (jEnd - j0)
      (j0, jEnd) s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 6 * (G.adj u).length ∧
    t.frontier = s.frontier ∧
    t.mem (outMaxB + dagPos G u) = (G.adj u).foldl (fun acc v => max acc (dagPos G v)) 0 ∧
    (∀ i, i < G.n → i ≠ dagPos G u → t.mem (outMaxB + i) = s.mem (outMaxB + i)) ∧
    (∀ v : Fin G.n, t.mem (inMinB + dagPos G v) =
      if v ∈ G.adj u then min (s.mem (inMinB + dagPos G v)) (dagPos G u + 1)
      else s.mem (inMinB + dagPos G v)) ∧
    (∀ a, a < outMaxB ∨ inMinB + G.n ≤ a → t.mem a = s.mem a) := by
  have hoff_u := csrOffset_succ_fin G.adj u
  have hjEnd_le : csrOffset G.adj (u.val + 1) ≤ csrOffset G.adj G.n :=
    csrOffset_mono G.adj (by omega : u.val + 1 ≤ G.n)
  have hpu_lt : dagPos G u < G.n := dagPos_lt hacyc u
  set j0 := csrOffset G.adj u.val
  set jEnd := csrOffset G.adj (u.val + 1)
  set env := (((edgeB, posB), (outMaxB, inMinB)), dagPos G u)
  have hgo : ∀ (rem idx : ℕ) (t : Memory.State),
      idx + rem = (G.adj u).length → t.frontier = s.frontier →
      (∀ a, a < outMaxB ∨ inMinB + G.n ≤ a → t.mem a = s.mem a) →
      let p := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanArcsStep env rem (j0 + idx, jEnd)
      let t' := (Memory.spec 0).clientState t p
      whileSafe (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanArcsStep scanArcsSafe w env rem
        (j0 + idx, jEnd) t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t p) ∧
      memoryCost p t ≤ 6 * rem ∧
      t'.frontier = s.frontier ∧
      t'.mem (outMaxB + dagPos G u) =
        ((G.adj u).drop idx).foldl (fun acc v => max acc (dagPos G v))
          (t.mem (outMaxB + dagPos G u)) ∧
      (∀ i, i < G.n → i ≠ dagPos G u → t'.mem (outMaxB + i) = t.mem (outMaxB + i)) ∧
      (∀ v : Fin G.n, t'.mem (inMinB + dagPos G v) =
        if v ∈ (G.adj u).drop idx then min (t.mem (inMinB + dagPos G v)) (dagPos G u + 1)
        else t.mem (inMinB + dagPos G v)) ∧
      (∀ a, a < outMaxB ∨ inMinB + G.n ≤ a → t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro idx t hsum hfr hout
      have hdrop : (G.adj u).drop idx = [] := List.drop_eq_nil_iff.mpr (by omega)
      refine ⟨by unfold whileSafe; dsimp only; omega, validHistory_pure _ _ _,
        by unfold boundedWhile; rw [memoryCost_pure],
        by unfold boundedWhile; rw [clientState_pure]; exact hfr,
        by unfold boundedWhile; rw [clientState_pure, hdrop]; rfl,
        fun i _ _ => by unfold boundedWhile; rw [clientState_pure],
        fun v => by unfold boundedWhile; rw [clientState_pure, hdrop]; simp,
        fun a ha => by unfold boundedWhile; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro idx t hsum hfr hout
      have hidx : idx < (G.adj u).length := by omega
      have hlt : (fun (_ : (((ℕ × ℕ) × (ℕ × ℕ)) × ℕ)) (p : ℕ × ℕ) => p.1 < p.2)
          env (j0 + idx, jEnd) := by dsimp only; omega
      set v := (G.adj u)[idx]'hidx
      have hpv_lt : dagPos G v < G.n := dagPos_lt hacyc v
      have he_eq : t.mem (edgeB + (j0 + idx)) = v.val := by
        rw [hout _ (Or.inl (by omega)), ← Nat.add_assoc]; exact hcsr.2 u idx hidx
      have hp_eq : t.mem (posB + v.val) = dagPos G v :=
        (hout _ (Or.inl (by have := v.isLt; omega))).trans (hpos v)
      have hstep_safe : scanArcsSafe w (env, (j0 + idx, jEnd)) t := by
        dsimp only [scanArcsSafe, env]
        rw [he_eq, hp_eq]
        exact ⟨hfit.of_le (by omega), hfit.of_le (by have := v.isLt; omega),
          hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega),
          hfit.of_le (by omega)⟩
      set curM := t.mem (outMaxB + dagPos G u)
      set curI := t.mem (inMinB + dagPos G v)
      set m1 := if curM < dagPos G v then Function.update t.mem (outMaxB + dagPos G u) (dagPos G v)
        else t.mem
      set m2 := if dagPos G u + 1 < curI then Function.update m1 (inMinB + dagPos G v)
        (dagPos G u + 1) else m1
      set t₁ : Memory.State := ⟨m2, t.frontier⟩
      have hstep_res : (Memory.spec 0).clientResult t (scanArcsStep (env, (j0 + idx, jEnd))) =
          (j0 + (idx + 1), jEnd) := by
        unfold scanArcsStep
        rw [clientResult_bind_read, he_eq, clientResult_bind_read, hp_eq,
          clientResult_bind_read, clientResult_bind_read, clientResult_bind]
        have hr2 : ∀ st, (Memory.spec 0).clientResult st (do
            let _ ← (if dagPos G u + 1 < curI then Memory.write (inMinB + dagPos G v)
              (dagPos G u + 1) else pure ())
            pure (j0 + idx + 1, jEnd)) = (j0 + (idx + 1), jEnd) := by
          intro st
          split_ifs
          · rw [clientResult_bind_write, clientResult_pure]; rfl
          · rw [clientResult_bind, clientResult_pure]; rfl
        exact hr2 _
      have hstep_st : (Memory.spec 0).clientState t (scanArcsStep (env, (j0 + idx, jEnd))) =
          t₁ := by
        unfold scanArcsStep
        rw [clientState_bind_read, he_eq, clientState_bind_read, hp_eq,
          clientState_bind_read, clientState_bind_read, clientState_bind]
        have hs1 : (Memory.spec 0).clientState t
            (if curM < dagPos G v then Memory.write (outMaxB + dagPos G u) (dagPos G v)
              else pure ()) = ⟨m1, t.frontier⟩ := by
          dsimp only [m1]
          split_ifs
          · rw [clientState_write]
          · rw [clientState_pure]
        rw [hs1]
        dsimp only [t₁, m2]
        split_ifs
        · rw [clientState_bind_write, clientState_pure]
        · rw [clientState_bind, clientState_pure, clientState_pure]
      have hstep_vh : (Memory.spec w).ValidHistory t
          ((Memory.spec w).clientHistory t (scanArcsStep (env, (j0 + idx, jEnd)))) := by
        unfold scanArcsStep
        refine validHistory_read_bind (by omega) ?_
        rw [he_eq]
        refine validHistory_read_bind (by have := v.isLt; omega) ?_
        rw [hp_eq]
        refine validHistory_read_bind (by omega) (validHistory_read_bind (by omega) ?_)
        have hv1 : (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
            (if curM < dagPos G v then Memory.write (outMaxB + dagPos G u) (dagPos G v)
              else pure ())) := by
          split_ifs
          · exact validHistory_write (by omega) (hfit.of_le (by omega))
          · exact validHistory_pure _ _ _
        refine validHistory_bind_step hv1 ?_
        set s1' := (Memory.spec 0).clientState t
          (if curM < dagPos G v then Memory.write (outMaxB + dagPos G u) (dagPos G v)
            else pure ())
        have hfr1 : s1'.frontier = t.frontier := by
          dsimp only [s1']
          split_ifs
          · rw [clientState_write]
          · rw [clientState_pure]
        have hv2 : (Memory.spec w).ValidHistory s1' ((Memory.spec w).clientHistory s1'
            (if dagPos G u + 1 < curI then Memory.write (inMinB + dagPos G v) (dagPos G u + 1)
              else pure ())) := by
          split_ifs
          · exact validHistory_write (by rw [hfr1]; omega) (hfit.of_le (by omega))
          · exact validHistory_pure _ _ _
        exact validHistory_bind_step hv2 (validHistory_pure _ _ _)
      have hm1_out : ∀ a, a ≠ outMaxB + dagPos G u → m1 a = t.mem a := fun a ha => by
        dsimp only [m1]; split_ifs
        · exact Function.update_of_ne ha _ _
        · rfl
      have ht₁_om_u : t₁.mem (outMaxB + dagPos G u) = max curM (dagPos G v) := by
        dsimp only [t₁, m2]
        have hm2_om : (if dagPos G u + 1 < curI then Function.update m1 (inMinB + dagPos G v)
            (dagPos G u + 1) else m1) (outMaxB + dagPos G u) = m1 (outMaxB + dagPos G u) := by
          split_ifs
          · exact Function.update_of_ne (by omega) _ _
          · rfl
        rw [hm2_om]
        dsimp only [m1]
        split_ifs with hltM
        · rw [Function.update_self]; omega
        · omega
      have ht₁_om_other : ∀ i, i < G.n → i ≠ dagPos G u →
          t₁.mem (outMaxB + i) = t.mem (outMaxB + i) := fun i hi hne => by
        dsimp only [t₁, m2]
        have hm2_om : (if dagPos G u + 1 < curI then Function.update m1 (inMinB + dagPos G v)
            (dagPos G u + 1) else m1) (outMaxB + i) = m1 (outMaxB + i) := by
          split_ifs
          · exact Function.update_of_ne (by omega) _ _
          · rfl
        rw [hm2_om]; exact hm1_out _ (by omega)
      have ht₁_im : ∀ x : Fin G.n, t₁.mem (inMinB + dagPos G x) =
          if x = v then min (t.mem (inMinB + dagPos G x)) (dagPos G u + 1)
          else t.mem (inMinB + dagPos G x) := fun x => by
        dsimp only [t₁, m2]
        by_cases hxv : x = v
        · subst hxv
          rw [ite_eq_left rfl]
          split_ifs with hltI
          · rw [Function.update_self]; omega
          · rw [hm1_out _ (by omega)]; omega
        · rw [ite_eq_right hxv]
          have hne_pos : dagPos G x ≠ dagPos G v := fun h => hxv (dagPos_injective hacyc h)
          split_ifs
          · rw [Function.update_of_ne (by omega), hm1_out _ (by omega)]
          · exact hm1_out _ (by omega)
      have ht₁_out : ∀ a, a < outMaxB ∨ inMinB + G.n ≤ a → t₁.mem a = s.mem a := fun a ha => by
        dsimp only [t₁, m2]
        have h1 : (if dagPos G u + 1 < curI then Function.update m1 (inMinB + dagPos G v)
            (dagPos G u + 1) else m1) a = m1 a := by
          split_ifs
          · exact Function.update_of_ne (by omega) _ _
          · rfl
        rw [h1, hm1_out a (by omega)]
        exact hout a ha
      have hrec := ih (idx + 1) t₁ (by omega) hfr ht₁_out
      have hdrop_cons : (G.adj u).drop idx = v :: (G.adj u).drop (idx + 1) :=
        List.drop_eq_getElem_cons hidx
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · unfold whileSafe
        rw [ite_eq_left hlt, hstep_res, hstep_st]
        exact ⟨hstep_safe, hrec.1⟩
      · have hvh1 : (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
            (scanArcsStep (env, (j0 + idx, jEnd)) >>= fun a' =>
              boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanArcsStep env rem a')) :=
          validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hrec.2.1)
        simpa only [boundedWhile, hlt, ↓reduceIte] using hvh1
      · change memoryCost (if j0 + idx < jEnd then scanArcsStep (env, (j0 + idx, jEnd)) >>=
          fun a' => boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanArcsStep env rem a'
          else pure (j0 + idx, jEnd)) t ≤ 6 * (rem + 1)
        rw [ite_eq_left hlt, memoryCost_bind', hstep_res, hstep_st]
        have h1 := memoryCost_scanArcsStep_le (env, (j0 + idx, jEnd)) t
        have h2 := hrec.2.2.1
        omega
      · have hs_eq : (Memory.spec 0).clientState t
            (boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanArcsStep env (rem + 1)
              (j0 + idx, jEnd)) = (Memory.spec 0).clientState t₁
            (boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanArcsStep env rem
              (j0 + (idx + 1), jEnd)) := by
          conv_lhs => unfold boundedWhile
          rw [ite_eq_left hlt, clientState_bind, hstep_res, hstep_st]
        rw [hs_eq]; exact hrec.2.2.2.1
      · have hs_eq : (Memory.spec 0).clientState t
            (boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanArcsStep env (rem + 1)
              (j0 + idx, jEnd)) = (Memory.spec 0).clientState t₁
            (boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanArcsStep env rem
              (j0 + (idx + 1), jEnd)) := by
          conv_lhs => unfold boundedWhile
          rw [ite_eq_left hlt, clientState_bind, hstep_res, hstep_st]
        rw [hs_eq, hrec.2.2.2.2.1, ht₁_om_u, hdrop_cons, List.foldl_cons]
      · intro i hi hne
        have hs_eq : (Memory.spec 0).clientState t
            (boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanArcsStep env (rem + 1)
              (j0 + idx, jEnd)) = (Memory.spec 0).clientState t₁
            (boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanArcsStep env rem
              (j0 + (idx + 1), jEnd)) := by
          conv_lhs => unfold boundedWhile
          rw [ite_eq_left hlt, clientState_bind, hstep_res, hstep_st]
        rw [hs_eq, hrec.2.2.2.2.2.1 i hi hne, ht₁_om_other i hi hne]
      · intro x
        have hs_eq : (Memory.spec 0).clientState t
            (boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanArcsStep env (rem + 1)
              (j0 + idx, jEnd)) = (Memory.spec 0).clientState t₁
            (boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanArcsStep env rem
              (j0 + (idx + 1), jEnd)) := by
          conv_lhs => unfold boundedWhile
          rw [ite_eq_left hlt, clientState_bind, hstep_res, hstep_st]
        rw [hs_eq, hrec.2.2.2.2.2.2.1 x, ht₁_im x, hdrop_cons]
        simp only [List.mem_cons]
        by_cases hxv : x = v
        · subst hxv; simp only [true_or, ↓reduceIte]; split_ifs <;> omega
        · simp only [hxv, false_or, ↓reduceIte]
      · intro a ha
        have hs_eq : (Memory.spec 0).clientState t
            (boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanArcsStep env (rem + 1)
              (j0 + idx, jEnd)) = (Memory.spec 0).clientState t₁
            (boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanArcsStep env rem
              (j0 + (idx + 1), jEnd)) := by
          conv_lhs => unfold boundedWhile
          rw [ite_eq_left hlt, clientState_bind, hstep_res, hstep_st]
        rw [hs_eq]; exact hrec.2.2.2.2.2.2.2 a ha
  have hsub : jEnd - j0 = (G.adj u).length := by omega
  have hres := hgo (G.adj u).length 0 s (Nat.zero_add _) rfl (fun _ _ => rfl)
  simp only [Nat.add_zero, List.drop_zero, hom0] at hres
  dsimp only
  rw [hsub]
  exact hres

/-- Single row step computing `outMin` and `outMax` topological-index bounds. -/
def scanOutStep :
    ((((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ → Memory.Prog ℕ
  | (((((offB, edgeB), posB), (outMaxB, inMinB)), n), u) => do
    let pu ← Memory.read (posB + u)
    let j0 ← Memory.read (offB + u)
    let jEnd ← Memory.read (offB + u + 1)
    if j0 = jEnd then
      Memory.write (outMaxB + pu) n
      pure (u + 1)
    else
      let _ ← boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanArcsStep
        (((edgeB, posB), (outMaxB, inMinB)), pu) (jEnd - j0) (j0, jEnd)
      pure (u + 1)

/-- Realization precondition for `scanOutStep`. -/
def scanOutSafe (w : ℕ)
    (d : ((((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) (s : Memory.State) : Prop :=
  let (((((offB, edgeB), posB), (outMaxB, inMinB)), n), u) := d
  u < n ∧
  offB + n + 1 ≤ posB ∧ edgeB + s.mem (offB + n) ≤ posB ∧
  posB + n ≤ outMaxB ∧ outMaxB + n ≤ inMinB ∧ inMinB + n ≤ s.frontier ∧
  Fits w (inMinB + n + s.mem (offB + n) + 2) ∧
  s.mem (outMaxB + s.mem (posB + u)) = 0 ∧
  ∃ G : Graph, G.n = n ∧ IsDigraphAcyclic (toDigraph G) ∧
    CSRAt G.adj offB edgeB s.mem ∧
    (∀ x : Fin G.n, s.mem (posB + x.val) = dagPos G x)

theorem scanOutStep_realizes :
    Realizes .exact scanOutStep
      (WordEncoding.encode (α := ((((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) scanOutSafe (fun _ _ => 0) := by
  unfold scanOutStep
  have hq : ∀ x s, 1 ≤ memoryCost (scanArcsStep x) s := memoryCost_scanArcsStep_pos
  realize [scanArcsStep_realizes, hq]
  all_goals (
    rcases d with ⟨⟨⟨⟨⟨oB, eB⟩, pB⟩, ⟨omB, imB⟩⟩, n⟩, u⟩
    dsimp only [scanOutSafe] at *
    obtain ⟨hun, hop, hep, hpo, hoi, hfri, hfit, hom0, G, hGn, hacyc, hcsr, hpos⟩ := h
    subst hGn
    have hpu_eq : s.mem (pB + u) = dagPos G ⟨u, hun⟩ := hpos ⟨u, hun⟩
    have hpu_lt : dagPos G ⟨u, hun⟩ < G.n := dagPos_lt hacyc ⟨u, hun⟩
    have hoff_n : s.mem (oB + G.n) = csrOffset G.adj G.n := hcsr.1 G.n le_rfl
    have hoff_0 : s.mem (oB + u) = csrOffset G.adj u := hcsr.1 u (by omega)
    have hoff_1 : s.mem (oB + u + 1) = csrOffset G.adj (u + 1) := by
      simpa [Nat.add_assoc] using hcsr.1 (u + 1) (by omega)
    try exact hfit.of_le (by rw [hpu_eq]; omega)
    try exact hfit.of_le (by omega))
  · intro _
    rw [hpu_eq, hoff_0, hoff_1]
    have hom0' : s.mem (omB + dagPos G ⟨u, hun⟩) = 0 := by rwa [← hpu_eq]
    have hspec := scanArcs_spec G hacyc (by rw [← hoff_n]; exact hep) hpo hoi
      (by rw [← hoff_n]; exact hfit) ⟨u, hun⟩ hfri hcsr hpos hom0'
    exact whileSafe_mono (s₁ := scanArcsSafe)
      (s₂ := fun w x s => scanArcsSafe w ((((eB, pB), (omB, imB)), dagPos G ⟨u, hun⟩),
        x.2.1, x.2.2) s)
      (fun _ _ hs => hs) hspec.1

theorem memoryCost_scanOutStep_pos
    (x : ((((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (scanOutStep x) s := by
  rcases x with ⟨⟨⟨⟨⟨oB, eB⟩, pB⟩, ⟨omB, imB⟩⟩, n⟩, u⟩
  unfold scanOutStep
  rw [memoryCost_bind', memoryCost_read]
  omega

theorem scanOut_spec (G : Graph) (hacyc : IsDigraphAcyclic (toDigraph G)) {w : ℕ}
    {offB edgeB posB outMaxB inMinB : ℕ}
    (hop : offB + G.n + 1 ≤ posB) (hep : edgeB + csrOffset G.adj G.n ≤ posB)
    (hpo : posB + G.n ≤ outMaxB) (hoi : outMaxB + G.n ≤ inMinB)
    (hfit : Fits w (inMinB + G.n + csrOffset G.adj G.n + 2))
    {s : Memory.State} (hfri : inMinB + G.n ≤ s.frontier)
    (hcsr : CSRAt G.adj offB edgeB s.mem)
    (hpos : ∀ x : Fin G.n, s.mem (posB + x.val) = dagPos G x)
    (hom0 : ∀ i < G.n, s.mem (outMaxB + i) = 0)
    (him0 : ∀ i < G.n, s.mem (inMinB + i) = G.n + 1) :
    let env := ((((offB, edgeB), posB), (outMaxB, inMinB)), G.n)
    let prog := iterate scanOutStep env G.n 0
    let t := (Memory.spec 0).clientState s prog
    iterationSafe scanOutStep scanOutSafe w env G.n 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 4 * G.n + 6 * csrOffset G.adj G.n ∧
    t.frontier = s.frontier ∧
    (∀ i < G.n, t.mem (outMaxB + i) = dagOutMax G i) ∧
    (∀ i (hi : i < G.n), t.mem (inMinB + i) =
      let v := (dagOrder G)[i]'(by rw [length_dagOrder hacyc]; exact hi)
      let preds := (List.finRange G.n).filter fun u => decide (v ∈ G.adj u)
      preds.foldl (fun acc u => min acc (dagPos G u + 1)) (G.n + 1)) ∧
    (∀ a, a < outMaxB ∨ inMinB + G.n ≤ a → t.mem a = s.mem a) := by
  have hlen := length_dagOrder hacyc
  set env := ((((offB, edgeB), posB), (outMaxB, inMinB)), G.n)
  have hgo : ∀ (rem u : ℕ) (t : Memory.State),
      u + rem = G.n → t.frontier = s.frontier →
      (∀ x : Fin G.n, x.val < u → t.mem (outMaxB + dagPos G x) = dagOutMax G (dagPos G x)) →
      (∀ x : Fin G.n, u ≤ x.val → t.mem (outMaxB + dagPos G x) = 0) →
      (∀ v : Fin G.n, t.mem (inMinB + dagPos G v) =
        (((List.finRange G.n).take u).filter fun a => decide (v ∈ G.adj a)).foldl
          (fun acc a => min acc (dagPos G a + 1)) (G.n + 1)) →
      (∀ a, a < outMaxB ∨ inMinB + G.n ≤ a → t.mem a = s.mem a) →
      let p := iterate scanOutStep env rem u
      let t' := (Memory.spec 0).clientState t p
      iterationSafe scanOutStep scanOutSafe w env rem u t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t p) ∧
      memoryCost p t + 6 * csrOffset G.adj u ≤ 4 * rem + 6 * csrOffset G.adj G.n ∧
      t'.frontier = s.frontier ∧
      (∀ x : Fin G.n, t'.mem (outMaxB + dagPos G x) = dagOutMax G (dagPos G x)) ∧
      (∀ v : Fin G.n, t'.mem (inMinB + dagPos G v) =
        ((List.finRange G.n).filter fun a => decide (v ∈ G.adj a)).foldl
          (fun acc a => min acc (dagPos G a + 1)) (G.n + 1)) ∧
      (∀ a, a < outMaxB ∨ inMinB + G.n ≤ a → t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro u t hsum hfr hdone _ him hout
      have hu_eq : u = G.n := by omega
      have htake : (List.finRange G.n).take u = List.finRange G.n := by
        rw [hu_eq, List.take_of_length_le (by simp)]
      refine ⟨trivial, validHistory_pure _ _ _,
        by unfold iterate; rw [memoryCost_pure, hu_eq],
        by unfold iterate; rw [clientState_pure]; exact hfr,
        fun x => by unfold iterate; rw [clientState_pure]; exact hdone x (by omega),
        fun v => by unfold iterate; rw [clientState_pure]; rw [htake] at him; exact him v,
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro u t hsum hfr hdone hrem him hout
      have hu : u < G.n := by omega
      set uF : Fin G.n := ⟨u, hu⟩
      have hpu_lt : dagPos G uF < G.n := dagPos_lt hacyc uF
      have hcsr_t : CSRAt G.adj offB edgeB t.mem := csrAt_of_eqOn hcsr le_rfl
        (fun a _ ha2 => hout a (Or.inl (by omega)))
        (fun a _ ha2 => hout a (Or.inl (by omega)))
      have hpos_t : ∀ x : Fin G.n, t.mem (posB + x.val) = dagPos G x := fun x =>
        (hout _ (Or.inl (by have := x.isLt; omega))).trans (hpos x)
      have hoff_n : t.mem (offB + G.n) = csrOffset G.adj G.n := hcsr_t.1 G.n le_rfl
      have hoff_0 : t.mem (offB + u) = csrOffset G.adj u := hcsr_t.1 u (by omega)
      have hoff_1 : t.mem (offB + u + 1) = csrOffset G.adj (u + 1) := by
        simpa [Nat.add_assoc] using hcsr_t.1 (u + 1) (by omega)
      have hoff_u : csrOffset G.adj (u + 1) = csrOffset G.adj u + (G.adj uF).length :=
        csrOffset_succ_fin G.adj uF
      have hstep_safe : scanOutSafe w (env, u) t :=
        ⟨hu, hop, by rw [hoff_n]; exact hep, hpo, hoi, by omega, by rw [hoff_n]; exact hfit,
          by rw [hpos_t uF]; exact hrem uF le_rfl, G, rfl, hacyc, hcsr_t, hpos_t⟩
      have htake_succ : (List.finRange G.n).take (u + 1) =
          (List.finRange G.n).take u ++ [uF] := by
        rw [List.take_succ_eq_append_getElem (by simp only [List.length_finRange]; exact hu)]
        simp [uF]
      have hdag_u : dagOutMax G (dagPos G uF) =
          if (G.adj uF).isEmpty then G.n
          else (G.adj uF).foldl (fun acc v => max acc (dagPos G v)) 0 := by
        rw [dagOutMax_of_lt (by omega), getElem_dagOrder_dagPos hacyc uF]
      by_cases hemp : csrOffset G.adj u = csrOffset G.adj (u + 1)
      · have hadj_nil : G.adj uF = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hstep_res : (Memory.spec 0).clientResult t (scanOutStep (env, u)) = u + 1 := by
          unfold scanOutStep
          rw [clientResult_bind_read, hpos_t uF, clientResult_bind_read, hoff_0,
            clientResult_bind_read, hoff_1, ite_eq_left hemp, clientResult_bind_write,
            clientResult_pure]
        set t₁ : Memory.State := ⟨Function.update t.mem (outMaxB + dagPos G uF) G.n, t.frontier⟩
        have hstep_st : (Memory.spec 0).clientState t (scanOutStep (env, u)) = t₁ := by
          unfold scanOutStep
          rw [clientState_bind_read, hpos_t uF, clientState_bind_read, hoff_0,
            clientState_bind_read, hoff_1, ite_eq_left hemp, clientState_bind_write,
            clientState_pure]
        have hstep_vh : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (scanOutStep (env, u))) := by
          unfold scanOutStep
          refine validHistory_read_bind (by omega) ?_
          rw [hpos_t uF]
          refine validHistory_read_bind (by omega) ?_
          rw [hoff_0]
          refine validHistory_read_bind (by omega) ?_
          rw [hoff_1, ite_eq_left hemp]
          exact validHistory_write_bind (by omega) (hfit.of_le (by omega))
            (validHistory_pure _ _ _)
        have hstep_mc : memoryCost (scanOutStep (env, u)) t = 4 := by
          unfold scanOutStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            hpos_t uF, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            hoff_0, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            hoff_1, ite_eq_left hemp, memoryCost_bind', memoryCost_write, memoryCost_pure]
        have hrec := ih (u + 1) t₁ (by omega) hfr
          (fun x hx => by
            dsimp only [t₁]
            by_cases hxu : x = uF
            · subst hxu; rw [Function.update_self, hdag_u, hadj_nil]; simp
            · have hne : dagPos G x ≠ dagPos G uF := fun h => hxu (dagPos_injective hacyc h)
              rw [Function.update_of_ne (by omega)]
              exact hdone x (by have : x.val ≠ u := fun h => hxu (Fin.ext h); omega))
          (fun x hx => by
            dsimp only [t₁]
            have hxu : x ≠ uF := fun h => by subst h; dsimp only [uF] at hx; omega
            have hne : dagPos G x ≠ dagPos G uF := fun h => hxu (dagPos_injective hacyc h)
            rw [Function.update_of_ne (by omega)]; exact hrem x (by omega))
          (fun v => by
            dsimp only [t₁]
            rw [Function.update_of_ne (by omega), him v, htake_succ, List.filter_append]
            simp [hadj_nil])
          (fun a ha => by
            dsimp only [t₁]; rw [Function.update_of_ne (by omega)]; exact hout a ha)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold iterationSafe; rw [hstep_res, hstep_st]; exact ⟨hstep_safe, hrec.1⟩
        · change (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
            (scanOutStep (env, u) >>= fun a' => iterate scanOutStep env rem a'))
          exact validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hrec.2.1)
        · change memoryCost (scanOutStep (env, u) >>= fun a' => iterate scanOutStep env rem a') t +
            6 * csrOffset G.adj u ≤ 4 * (rem + 1) + 6 * csrOffset G.adj G.n
          rw [memoryCost_bind', hstep_mc, hstep_res, hstep_st]
          have := hrec.2.2.1; omega
        · change ((Memory.spec 0).clientState t (scanOutStep (env, u) >>=
            fun a' => iterate scanOutStep env rem a')).frontier = s.frontier
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.1
        · intro x
          change ((Memory.spec 0).clientState t (scanOutStep (env, u) >>=
            fun a' => iterate scanOutStep env rem a')).mem (outMaxB + dagPos G x) = _
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.1 x
        · intro v
          change ((Memory.spec 0).clientState t (scanOutStep (env, u) >>=
            fun a' => iterate scanOutStep env rem a')).mem (inMinB + dagPos G v) = _
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.2.1 v
        · intro a ha
          change ((Memory.spec 0).clientState t (scanOutStep (env, u) >>=
            fun a' => iterate scanOutStep env rem a')).mem a = s.mem a
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.2.2 a ha
      · have hne_nil : (G.adj uF).isEmpty = false := by
          cases h : G.adj uF with
          | nil => rw [h, List.length_nil] at hoff_u; omega
          | cons _ _ => rfl
        have hspec := scanArcs_spec G hacyc hep hpo hoi hfit uF (by omega) hcsr_t hpos_t
          (hrem uF le_rfl)
        set inner := boundedWhile (fun _ (p : ℕ × ℕ) => p.1 < p.2) scanArcsStep
          (((edgeB, posB), (outMaxB, inMinB)), dagPos G uF)
          (csrOffset G.adj (u + 1) - csrOffset G.adj u)
          (csrOffset G.adj u, csrOffset G.adj (u + 1))
        set t₁ := (Memory.spec 0).clientState t inner
        have hstep_res : (Memory.spec 0).clientResult t (scanOutStep (env, u)) = u + 1 := by
          unfold scanOutStep
          rw [clientResult_bind_read, hpos_t uF, clientResult_bind_read, hoff_0,
            clientResult_bind_read, hoff_1, ite_eq_right hemp, clientResult_bind,
            clientResult_pure]
        have hstep_st : (Memory.spec 0).clientState t (scanOutStep (env, u)) = t₁ := by
          unfold scanOutStep
          rw [clientState_bind_read, hpos_t uF, clientState_bind_read, hoff_0,
            clientState_bind_read, hoff_1, ite_eq_right hemp, clientState_bind, clientState_pure]
        have hstep_vh : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (scanOutStep (env, u))) := by
          unfold scanOutStep
          refine validHistory_read_bind (by omega) ?_
          rw [hpos_t uF]
          refine validHistory_read_bind (by omega) ?_
          rw [hoff_0]
          refine validHistory_read_bind (by omega) ?_
          rw [hoff_1, ite_eq_right hemp]
          exact validHistory_bind_step hspec.2.1 (validHistory_pure _ _ _)
        have hstep_mc : memoryCost (scanOutStep (env, u)) t ≤ 3 + 6 * (G.adj uF).length := by
          unfold scanOutStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            hpos_t uF, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            hoff_0, memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            hoff_1, ite_eq_right hemp, memoryCost_bind', memoryCost_pure]
          have hsmc : memoryCost inner t ≤ 6 * (G.adj uF).length := hspec.2.2.1
          dsimp only [inner] at hsmc
          omega
        have hrec := ih (u + 1) t₁ (by omega) (hspec.2.2.2.1.trans hfr)
          (fun x hx => by
            by_cases hxu : x = uF
            · subst hxu; rw [hspec.2.2.2.2.1, hdag_u, hne_nil]; simp
            · have hne : dagPos G x ≠ dagPos G uF := fun h => hxu (dagPos_injective hacyc h)
              rw [hspec.2.2.2.2.2.1 (dagPos G x) (dagPos_lt hacyc x) hne]
              exact hdone x (by have : x.val ≠ u := fun h => hxu (Fin.ext h); omega))
          (fun x hx => by
            have hxu : x ≠ uF := fun h => by subst h; dsimp only [uF] at hx; omega
            have hne : dagPos G x ≠ dagPos G uF := fun h => hxu (dagPos_injective hacyc h)
            rw [hspec.2.2.2.2.2.1 (dagPos G x) (dagPos_lt hacyc x) hne]
            exact hrem x (by omega))
          (fun v => by
            rw [hspec.2.2.2.2.2.2.1 v, him v, htake_succ, List.filter_append]
            by_cases hv : v ∈ G.adj uF
            · simp [hv]
            · simp [hv])
          (fun a ha => (hspec.2.2.2.2.2.2.2 a ha).trans (hout a ha))
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold iterationSafe; rw [hstep_res, hstep_st]; exact ⟨hstep_safe, hrec.1⟩
        · change (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
            (scanOutStep (env, u) >>= fun a' => iterate scanOutStep env rem a'))
          exact validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hrec.2.1)
        · change memoryCost (scanOutStep (env, u) >>= fun a' => iterate scanOutStep env rem a') t +
            6 * csrOffset G.adj u ≤ 4 * (rem + 1) + 6 * csrOffset G.adj G.n
          rw [memoryCost_bind', hstep_res, hstep_st]
          have := hrec.2.2.1; omega
        · change ((Memory.spec 0).clientState t (scanOutStep (env, u) >>=
            fun a' => iterate scanOutStep env rem a')).frontier = s.frontier
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.1
        · intro x
          change ((Memory.spec 0).clientState t (scanOutStep (env, u) >>=
            fun a' => iterate scanOutStep env rem a')).mem (outMaxB + dagPos G x) = _
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.1 x
        · intro v
          change ((Memory.spec 0).clientState t (scanOutStep (env, u) >>=
            fun a' => iterate scanOutStep env rem a')).mem (inMinB + dagPos G v) = _
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.2.1 v
        · intro a ha
          change ((Memory.spec 0).clientState t (scanOutStep (env, u) >>=
            fun a' => iterate scanOutStep env rem a')).mem a = s.mem a
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.2.2 a ha
  have hres := hgo G.n 0 s (Nat.zero_add _) rfl
    (fun x hx => absurd hx (Nat.not_lt_zero _))
    (fun x _ => hom0 (dagPos G x) (dagPos_lt hacyc x))
    (fun v => by simpa using him0 (dagPos G v) (dagPos_lt hacyc v))
    (fun _ _ => rfl)
  simp only [csrOffset] at hres
  refine ⟨hres.1, hres.2.1, hres.2.2.1, hres.2.2.2.1, fun i hi => ?_, fun i hi => ?_,
    hres.2.2.2.2.2.2⟩
  · have hpi := dagPos_getElem_dagOrder hacyc hi
    simpa [hpi] using hres.2.2.2.2.1 ((dagOrder G)[i]'(by omega))
  · have hpi := dagPos_getElem_dagOrder hacyc hi
    simpa [hpi] using hres.2.2.2.2.2.1 ((dagOrder G)[i]'(by omega))

/-- Single vertex step normalizing sentinel `inMin` entries for source vertices. -/
def fixInMinStep : (ℕ × ℕ) × ℕ → Memory.Prog ℕ
  | ((inMinB, n), i) => do
    let cur ← Memory.read (inMinB + i)
    if cur = n + 1 then
      Memory.write (inMinB + i) 0
      pure (i + 1)
    else
      pure (i + 1)

/-- Realization precondition for `fixInMinStep`. -/
def fixInMinSafe (w : ℕ) (d : (ℕ × ℕ) × ℕ) (_s : Memory.State) : Prop :=
  let ((inMinB, n), i) := d
  Fits w (inMinB + i) ∧ Fits w (n + 1) ∧ Fits w (i + 1)

theorem fixInMinStep_realizes :
    Realizes .exact fixInMinStep (WordEncoding.encode (α := (ℕ × ℕ) × ℕ))
      (WordEncoding.encode (α := ℕ)) fixInMinSafe (fun _ _ => 0) := by
  unfold fixInMinStep
  realize
  all_goals (
    rcases d with ⟨⟨imB, n⟩, i⟩
    dsimp only [fixInMinSafe] at *
    first | exact h.1 | exact h.2.1 | exact h.2.2)

theorem memoryCost_fixInMinStep_pos (x : (ℕ × ℕ) × ℕ) (s : Memory.State) :
    1 ≤ memoryCost (fixInMinStep x) s := by
  rcases x with ⟨⟨imB, n⟩, i⟩
  unfold fixInMinStep; rw [memoryCost_bind', memoryCost_read]; omega

theorem fixInMin_spec (G : Graph) (hacyc : IsDigraphAcyclic (toDigraph G)) {w : ℕ}
    {inMinB : ℕ} (hfit : Fits w (inMinB + G.n + 1)) {s : Memory.State}
    (hfri : inMinB + G.n ≤ s.frontier)
    (him : ∀ i (hi : i < G.n), s.mem (inMinB + i) =
      let v := (dagOrder G)[i]'(by rw [length_dagOrder hacyc]; exact hi)
      let preds := (List.finRange G.n).filter fun u => decide (v ∈ G.adj u)
      preds.foldl (fun acc u => min acc (dagPos G u + 1)) (G.n + 1)) :
    let prog := iterate fixInMinStep (inMinB, G.n) G.n 0
    let t := (Memory.spec 0).clientState s prog
    iterationSafe fixInMinStep fixInMinSafe w (inMinB, G.n) G.n 0 s ∧
    (Memory.spec w).ValidHistory s ((Memory.spec w).clientHistory s prog) ∧
    memoryCost prog s ≤ 2 * G.n ∧
    t.frontier = s.frontier ∧
    (∀ i < G.n, t.mem (inMinB + i) = dagInMin G i) ∧
    (∀ a, a < inMinB ∨ inMinB + G.n ≤ a → t.mem a = s.mem a) := by
  have hlen := length_dagOrder hacyc
  have hgo : ∀ (rem i : ℕ) (t : Memory.State),
      i + rem = G.n → t.frontier = s.frontier →
      (∀ j < i, t.mem (inMinB + j) = dagInMin G j) →
      (∀ j, i ≤ j → j < G.n → t.mem (inMinB + j) = s.mem (inMinB + j)) →
      (∀ a, a < inMinB ∨ inMinB + G.n ≤ a → t.mem a = s.mem a) →
      let p := iterate fixInMinStep (inMinB, G.n) rem i
      let t' := (Memory.spec 0).clientState t p
      iterationSafe fixInMinStep fixInMinSafe w (inMinB, G.n) rem i t ∧
      (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t p) ∧
      memoryCost p t ≤ 2 * rem ∧
      t'.frontier = s.frontier ∧
      (∀ j < G.n, t'.mem (inMinB + j) = dagInMin G j) ∧
      (∀ a, a < inMinB ∨ inMinB + G.n ≤ a → t'.mem a = s.mem a) := by
    intro rem
    induction rem with
    | zero =>
      intro i t hsum hfr hdone _ hout
      refine ⟨trivial, validHistory_pure _ _ _, by unfold iterate; rw [memoryCost_pure],
        by unfold iterate; rw [clientState_pure]; exact hfr,
        fun j hj => by unfold iterate; rw [clientState_pure]; exact hdone j (by omega),
        fun a ha => by unfold iterate; rw [clientState_pure]; exact hout a ha⟩
    | succ rem ih =>
      intro i t hsum hfr hdone hrem hout
      have hi : i < G.n := by omega
      have hstep_safe : fixInMinSafe w ((inMinB, G.n), i) t :=
        ⟨hfit.of_le (by omega), hfit.of_le (by omega), hfit.of_le (by omega)⟩
      set v := (dagOrder G)[i]'(by omega)
      set preds := (List.finRange G.n).filter fun u => decide (v ∈ G.adj u)
      have hcur : t.mem (inMinB + i) =
          preds.foldl (fun acc u => min acc (dagPos G u + 1)) (G.n + 1) :=
        (hrem i le_rfl hi).trans (him i hi)
      have hdag_i : dagInMin G i =
          if preds.isEmpty then 0
          else preds.foldl (fun acc u => min acc (dagPos G u + 1)) (G.n + 1) :=
        dagInMin_of_lt (by omega)
      have hfold_lt : preds ≠ [] →
          preds.foldl (fun acc u => min acc (dagPos G u + 1)) (G.n + 1) ≤ G.n := by
        intro hne
        cases hp : preds with
        | nil => exact absurd hp hne
        | cons hd tl =>
          have hhd : dagPos G hd + 1 ≤ G.n := dagPos_lt hacyc hd
          have hstep : ∀ (l : List (Fin G.n)) (init : ℕ),
              l.foldl (fun acc u => min acc (dagPos G u + 1)) init ≤ init := by
            intro l; induction l with
            | nil => intro _; exact le_rfl
            | cons a r ihr =>
              intro init; rw [List.foldl_cons]; exact le_trans (ihr _) (min_le_left _ _)
          rw [List.foldl_cons]
          exact le_trans (le_trans (hstep tl _) (min_le_right _ _)) hhd
      have heq_iff : t.mem (inMinB + i) = G.n + 1 ↔ preds = [] := by
        rw [hcur]
        constructor
        · intro h; by_contra hne; have := hfold_lt hne; omega
        · intro h; rw [h]; rfl
      by_cases hp_nil : preds = []
      · have hcond : t.mem (inMinB + i) = G.n + 1 := heq_iff.mpr hp_nil
        set t₁ : Memory.State := ⟨Function.update t.mem (inMinB + i) 0, t.frontier⟩
        have hstep_res : (Memory.spec 0).clientResult t (fixInMinStep ((inMinB, G.n), i)) =
            i + 1 := by
          unfold fixInMinStep
          rw [clientResult_bind_read, ite_eq_left hcond, clientResult_bind_write, clientResult_pure]
        have hstep_st : (Memory.spec 0).clientState t (fixInMinStep ((inMinB, G.n), i)) = t₁ := by
          unfold fixInMinStep
          rw [clientState_bind_read, ite_eq_left hcond, clientState_bind_write, clientState_pure]
        have hstep_vh : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (fixInMinStep ((inMinB, G.n), i))) := by
          unfold fixInMinStep
          refine validHistory_read_bind (by omega) ?_
          rw [ite_eq_left hcond]
          exact validHistory_write_bind (by omega) (hfit.of_le (Nat.zero_le _))
            (validHistory_pure _ _ _)
        have hstep_mc : memoryCost (fixInMinStep ((inMinB, G.n), i)) t = 2 := by
          unfold fixInMinStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            ite_eq_left hcond, memoryCost_bind', memoryCost_write, memoryCost_pure]
        have hrec := ih (i + 1) t₁ (by omega) hfr
          (fun j hj => by
            dsimp only [t₁]
            by_cases hji : j = i
            · subst hji; rw [Function.update_self, hdag_i, hp_nil]; simp
            · rw [Function.update_of_ne (by omega)]; exact hdone j (by omega))
          (fun j hj1 hj2 => by
            dsimp only [t₁]; rw [Function.update_of_ne (by omega)]; exact hrem j (by omega) hj2)
          (fun a ha => by
            dsimp only [t₁]; rw [Function.update_of_ne (by omega)]; exact hout a ha)
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold iterationSafe; rw [hstep_res, hstep_st]; exact ⟨hstep_safe, hrec.1⟩
        · change (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
            (fixInMinStep ((inMinB, G.n), i) >>=
              fun a' => iterate fixInMinStep (inMinB, G.n) rem a'))
          exact validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hrec.2.1)
        · change memoryCost (fixInMinStep ((inMinB, G.n), i) >>=
            fun a' => iterate fixInMinStep (inMinB, G.n) rem a') t ≤ 2 * (rem + 1)
          rw [memoryCost_bind', hstep_mc, hstep_res, hstep_st]; have := hrec.2.2.1; omega
        · change ((Memory.spec 0).clientState t (fixInMinStep ((inMinB, G.n), i) >>=
            fun a' => iterate fixInMinStep (inMinB, G.n) rem a')).frontier = s.frontier
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.1
        · intro j hj
          change ((Memory.spec 0).clientState t (fixInMinStep ((inMinB, G.n), i) >>=
            fun a' => iterate fixInMinStep (inMinB, G.n) rem a')).mem (inMinB + j) = _
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.1 j hj
        · intro a ha
          change ((Memory.spec 0).clientState t (fixInMinStep ((inMinB, G.n), i) >>=
            fun a' => iterate fixInMinStep (inMinB, G.n) rem a')).mem a = s.mem a
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.2 a ha
      · have hcond : ¬(t.mem (inMinB + i) = G.n + 1) := fun h => hp_nil (heq_iff.mp h)
        have hne_emp : preds.isEmpty = false := by
          cases hp : preds with
          | nil => exact absurd hp hp_nil
          | cons _ _ => rfl
        have hstep_res : (Memory.spec 0).clientResult t (fixInMinStep ((inMinB, G.n), i)) =
            i + 1 := by
          unfold fixInMinStep
          rw [clientResult_bind_read, ite_eq_right hcond, clientResult_pure]
        have hstep_st : (Memory.spec 0).clientState t (fixInMinStep ((inMinB, G.n), i)) = t := by
          unfold fixInMinStep
          rw [clientState_bind_read, ite_eq_right hcond, clientState_pure]
        have hstep_vh : (Memory.spec w).ValidHistory t
            ((Memory.spec w).clientHistory t (fixInMinStep ((inMinB, G.n), i))) := by
          unfold fixInMinStep
          refine validHistory_read_bind (by omega) ?_
          rw [ite_eq_right hcond]; exact validHistory_pure _ _ _
        have hstep_mc : memoryCost (fixInMinStep ((inMinB, G.n), i)) t = 1 := by
          unfold fixInMinStep
          rw [memoryCost_bind', memoryCost_read, clientResult_read, clientState_read,
            ite_eq_right hcond, memoryCost_pure]
        have hrec := ih (i + 1) t (by omega) hfr
          (fun j hj => by
            by_cases hji : j = i
            · subst hji; rw [hcur, hdag_i, hne_emp]; simp
            · exact hdone j (by omega))
          (fun j hj1 hj2 => hrem j (by omega) hj2) hout
        refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
        · unfold iterationSafe; rw [hstep_res, hstep_st]; exact ⟨hstep_safe, hrec.1⟩
        · change (Memory.spec w).ValidHistory t ((Memory.spec w).clientHistory t
            (fixInMinStep ((inMinB, G.n), i) >>=
              fun a' => iterate fixInMinStep (inMinB, G.n) rem a'))
          exact validHistory_bind_step hstep_vh (by rw [hstep_res, hstep_st]; exact hrec.2.1)
        · change memoryCost (fixInMinStep ((inMinB, G.n), i) >>=
            fun a' => iterate fixInMinStep (inMinB, G.n) rem a') t ≤ 2 * (rem + 1)
          rw [memoryCost_bind', hstep_mc, hstep_res, hstep_st]; have := hrec.2.2.1; omega
        · change ((Memory.spec 0).clientState t (fixInMinStep ((inMinB, G.n), i) >>=
            fun a' => iterate fixInMinStep (inMinB, G.n) rem a')).frontier = s.frontier
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.1
        · intro j hj
          change ((Memory.spec 0).clientState t (fixInMinStep ((inMinB, G.n), i) >>=
            fun a' => iterate fixInMinStep (inMinB, G.n) rem a')).mem (inMinB + j) = _
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.1 j hj
        · intro a ha
          change ((Memory.spec 0).clientState t (fixInMinStep ((inMinB, G.n), i) >>=
            fun a' => iterate fixInMinStep (inMinB, G.n) rem a')).mem a = s.mem a
          rw [clientState_bind, hstep_res, hstep_st]; exact hrec.2.2.2.2.2 a ha
  exact hgo G.n 0 s (Nat.zero_add _) rfl (fun _ hj => absurd hj (Nat.not_lt_zero _))
    (fun _ _ _ => rfl) (fun _ _ => rfl)

/-! ### Standalone pass wrappers for flat `realize` composition -/

/-- Iterated Word-RAM pass computing `outMin` and `outMax` arrays across all vertices. -/
@[expose] def scanOutProg : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ → Memory.Prog ℕ
  | env => iterate scanOutStep env env.2 0

theorem scanOutProg_realizes :
    Realizes .exact scanOutProg (WordEncoding.encode (α := (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe scanOutStep scanOutSafe w d d.2 0 s)
      (fun _ _ => 0) := by
  unfold scanOutProg
  have hq : ∀ x s, 1 ≤ memoryCost (scanOutStep x) s := memoryCost_scanOutStep_pos
  realize [scanOutStep_realizes, hq]
  exact h

/-- Iterated Word-RAM pass normalizing sentinel `inMin` entries across all vertices. -/
@[expose] def fixInMinProg : ℕ × ℕ → Memory.Prog ℕ
  | env => iterate fixInMinStep env env.2 0

theorem fixInMinProg_realizes :
    Realizes .exact fixInMinProg (WordEncoding.encode (α := ℕ × ℕ))
      (WordEncoding.encode (α := ℕ))
      (fun w d s => iterationSafe fixInMinStep fixInMinSafe w d d.2 0 s)
      (fun _ _ => 0) := by
  unfold fixInMinProg
  have hq : ∀ x s, 1 ≤ memoryCost (fixInMinStep x) s := memoryCost_fixInMinStep_pos
  realize [fixInMinStep_realizes, hq]
  exact h

theorem scanOutProg_eq_iterate (env : (((ℕ × ℕ) × ℕ) × (ℕ × ℕ)) × ℕ) :
    scanOutProg env = iterate scanOutStep env env.2 0 := rfl

theorem fixInMinProg_eq_iterate (env : ℕ × ℕ) :
    fixInMinProg env = iterate fixInMinStep env env.2 0 := rfl

end Papers.arxiv_2605_13074
