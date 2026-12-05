module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shravan Mehra, Sagnik Mukhopadhyay, Vihan
   Shah, "Bipartite Matching with Few Rounds of Demand Queries", arXiv:2610.18777,
   https://arxiv.org/abs/2610.18777. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2610_18777.DemandORHigh

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Demand-OR Matching Upper Bounds (`thm:demand-or-upper`)

Formalizes the low-budget (`1 ≤ q < n`) Demand-OR greedy matching algorithm and combines it with
the high-budget and high-probability results from `DemandORHigh` and `DemandORCoupling` into the
complete three-part Theorem `thm:demand-or-upper` (`or-query-ub.tex:18-28, 165-234`).
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow Cslib.Probability.PMF

/-! ### Part 1 (Low-Budget `1 ≤ q < n`): Demand-OR Algorithm & Expected Size -/

/-- Random tape for the low-budget Demand-OR greedy algorithm (`1 ≤ q < n`, `k` rounds, `q` groups,
`T` trials per scale in each Demand-OR sampler). -/
abbrev OrLowTape (n k q : ℕ) (hq : 1 ≤ q) (T : ℕ) : Type :=
  (j : Fin (k * q)) → LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩ × SamplerTape n T

/-- Single-step state transition for the low-budget Demand-OR greedy algorithm. -/
noncomputable def orLowStepUpd {n k q T : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (j : Fin (k * q)) (st : GreedyState n)
    (x : LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩ × SamplerTape n T) : GreedyState n :=
  let u : Fin n := x.1.1
  let st' : GreedyState n :=
    if u ∈ st.L then
      match orSampleNbr G st.Rstart u x.2 with
      | some v => if v ∈ st.R then ⟨insert (u, v) st.M, st.L.erase u, st.R.erase v, st.Rstart⟩
          else st
      | none => st
    else st
  if (j.1 + 1) % q = 0 then ⟨st'.M, st'.L, st'.R, st'.R⟩ else st'

/-- Step-indicator increment (`0` or `1`) of the low-budget Demand-OR greedy algorithm. -/
noncomputable def orLowStepVal {n k q T : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (j : Fin (k * q)) (st : GreedyState n)
    (x : LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩ × SamplerTape n T) : ℝ :=
  if x.1.1 ∈ st.L ∧ ∃ v ∈ st.R, orSampleNbr G st.Rstart x.1.1 x.2 = some v then 1 else 0

/-- State after `m ≤ k * q` steps of the low-budget Demand-OR greedy algorithm. -/
noncomputable def orLowStateAt {n k q T : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (ω : OrLowTape n k q hq T) : (m : ℕ) → m ≤ k * q → GreedyState n
  | 0, _ => GreedyState.init n
  | m + 1, hm =>
      orLowStepUpd hq G ⟨m, hm⟩ (orLowStateAt hq G ω m (Nat.le_of_succ_le hm)) (ω ⟨m, hm⟩)

/-- `orLowStateAt` at step `0`. -/
theorem orLowStateAt_zero {n k q T : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (ω : OrLowTape n k q hq T) (h0 : 0 ≤ k * q) :
    orLowStateAt hq G ω 0 h0 = GreedyState.init n := by rfl

/-- State invariants of `orLowStateAt`. -/
theorem orLowStateAt_inv {n k q T : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (ω : OrLowTape n k q hq T) :
    ∀ (m : ℕ) (hm : m ≤ k * q),
      let st := orLowStateAt hq G ω m hm
      IsMatching G st.M ∧
      st.L = Finset.univ \ st.M.image Prod.fst ∧
      st.R = Finset.univ \ st.M.image Prod.snd ∧
      st.R ⊆ st.Rstart ∧
      (m % q = 0 → st.Rstart = st.R) := by
  intro m
  induction m with
  | zero =>
    intro _
    simp only [orLowStateAt_zero, GreedyState.init_M, GreedyState.init_L, GreedyState.init_R,
      GreedyState.init_Rstart, Finset.image_empty, Finset.sdiff_empty, Finset.Subset.rfl,
      implies_true, and_true]
    refine ⟨fun e he ↦ absurd he (Finset.notMem_empty e),
      fun _ _ _ h ↦ absurd h (Finset.notMem_empty _),
      fun _ _ _ h ↦ absurd h (Finset.notMem_empty _)⟩
  | succ m ih =>
    intro hm
    have hprev := ih (Nat.le_of_succ_le hm)
    set st := orLowStateAt hq G ω m (Nat.le_of_succ_le hm)
    set u : Fin n := (ω ⟨m, hm⟩).1.1
    set st' : GreedyState n :=
      if u ∈ st.L then
        match orSampleNbr G st.Rstart u (ω ⟨m, hm⟩).2 with
        | some v => if v ∈ st.R then ⟨insert (u, v) st.M, st.L.erase u, st.R.erase v, st.Rstart⟩
            else st
        | none => st
      else st
    have hst'_inv :
        IsMatching G st'.M ∧
        st'.L = Finset.univ \ st'.M.image Prod.fst ∧
        st'.R = Finset.univ \ st'.M.image Prod.snd ∧
        st'.R ⊆ st'.Rstart := by
      dsimp only [st']
      by_cases huL : u ∈ st.L
      · simp only [huL, ↓reduceIte]
        cases hsn : orSampleNbr G st.Rstart u (ω ⟨m, hm⟩).2 with
        | none => exact ⟨hprev.1, hprev.2.1, hprev.2.2.1, hprev.2.2.2.1⟩
        | some v =>
          by_cases hvR : v ∈ st.R
          · simp only [hvR, ↓reduceIte]
            have huvG : G (u, v) = true :=
              (mem_leftNeighborsIn.mp (orSampleNbr_eq_some_mem G st.Rstart u v _ hsn)).2
            have hu_notM : ∀ w, (u, w) ∉ st.M := fun w hw ↦ by
              have h1 : u ∈ st.M.image Prod.fst := Finset.mem_image.mpr ⟨(u, w), hw, rfl⟩
              rw [hprev.2.1, Finset.mem_sdiff] at huL; exact huL.2 h1
            have hv_notM : ∀ w, (w, v) ∉ st.M := fun w hw ↦ by
              have h1 : v ∈ st.M.image Prod.snd := Finset.mem_image.mpr ⟨(w, v), hw, rfl⟩
              rw [hprev.2.2.1, Finset.mem_sdiff] at hvR; exact hvR.2 h1
            refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩
            · intro e he; rcases Finset.mem_insert.mp he with rfl | heM
              · exact huvG
              · exact hprev.1.1 e heM
            · intro u' v₁ v₂ h₁ h₂
              rcases Finset.mem_insert.mp h₁ with h₁ | h₁ <;>
                rcases Finset.mem_insert.mp h₂ with h₂ | h₂
              · exact (Prod.mk.inj h₁).2.trans (Prod.mk.inj h₂).2.symm
              · exact absurd ((Prod.mk.inj h₁).1 ▸ h₂) (hu_notM v₂)
              · exact absurd ((Prod.mk.inj h₂).1 ▸ h₁) (hu_notM v₁)
              · exact hprev.1.2.1 u' v₁ v₂ h₁ h₂
            · intro u₁ u₂ v' h₁ h₂
              rcases Finset.mem_insert.mp h₁ with h₁ | h₁ <;>
                rcases Finset.mem_insert.mp h₂ with h₂ | h₂
              · exact (Prod.mk.inj h₁).1.trans (Prod.mk.inj h₂).1.symm
              · exact absurd ((Prod.mk.inj h₁).2 ▸ h₂) (hv_notM u₂)
              · exact absurd ((Prod.mk.inj h₂).2 ▸ h₁) (hv_notM u₁)
              · exact hprev.1.2.2 u₁ u₂ v' h₁ h₂
            · ext w
              simp only [Finset.mem_erase, hprev.2.1, Finset.mem_sdiff, Finset.mem_univ, true_and,
                Finset.image_insert, Finset.mem_insert, not_or]
            · ext w
              simp only [Finset.mem_erase, hprev.2.2.1, Finset.mem_sdiff, Finset.mem_univ, true_and,
                Finset.image_insert, Finset.mem_insert, not_or]
            · exact (Finset.erase_subset v st.R).trans hprev.2.2.2.1
          · simp only [hvR, ↓reduceIte]
            exact ⟨hprev.1, hprev.2.1, hprev.2.2.1, hprev.2.2.2.1⟩
      · simp only [huL, ↓reduceIte]
        exact ⟨hprev.1, hprev.2.1, hprev.2.2.1, hprev.2.2.2.1⟩
    have hstep_eq : orLowStateAt hq G ω (m + 1) hm =
        if (m + 1) % q = 0 then ⟨st'.M, st'.L, st'.R, st'.R⟩ else st' := rfl
    dsimp only
    rw [hstep_eq]
    split_ifs with hmod
    · exact ⟨hst'_inv.1, hst'_inv.2.1, hst'_inv.2.2.1, Finset.Subset.rfl, fun _ ↦ rfl⟩
    · exact ⟨hst'_inv.1, hst'_inv.2.1, hst'_inv.2.2.1, hst'_inv.2.2.2, fun h ↦ absurd h hmod⟩

/-- One round of the low-budget Demand-OR greedy algorithm (`q` parallel copies of
`orSamplerDetAlg`, using `q * samplerQueryCount n T` queries in 1 round). -/
noncomputable def orLowOneRound {n k q T : ℕ} (hq : 1 ≤ q) (ω : OrLowTape n k q hq T)
    (r : ℕ) (hr : r < k) (st : GreedyState n) :
    DetDemandORAlg n (GreedyState n) 1 (q * samplerQueryCount n T) :=
  let algs : List (DetDemandORAlg n (SampleOutcome n) 1 (samplerQueryCount n T)) :=
    (List.finRange q).map fun g ↦
      let j : Fin (k * q) := ⟨r * q + g.1, by nlinarith [g.isLt]⟩
      orSamplerDetAlg (ω j).1.1 st.R (ω j).2
  have hlen : algs.length = q := by simp [algs]
  let raw := (DetDemandORAlg.parList algs).map fun outs ↦
    let stEnd := (List.finRange q).foldl (fun (acc : GreedyState n) (g : Fin q) ↦
      let j : Fin (k * q) := ⟨r * q + g.1, by nlinarith [g.isLt]⟩
      let u : Fin n := (ω j).1.1
      let resp : Option (Fin n) :=
        if hlt : g.1 < outs.length then
          match outs[g.1]'hlt with
          | .nbr v => some v
          | _ => none
        else none
      if u ∈ acc.L then
        match resp with
        | some v => if v ∈ acc.R then ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
            else acc
        | none => acc
      else acc) ⟨st.M, st.L, st.R, st.R⟩
    ⟨stEnd.M, stEnd.L, stEnd.R, stEnd.R⟩
  (by rw [hlen] : algs.length * samplerQueryCount n T = q * samplerQueryCount n T) ▸ raw

/-- Evaluation of `orLowOneRound` advances `orLowStateAt` from `r * q` to `(r + 1) * q`. -/
theorem orLowOneRound_eval {n k q T : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (ω : OrLowTape n k q hq T) (r : ℕ) (hr : r < k) :
    (orLowOneRound hq ω r hr (orLowStateAt hq G ω (r * q) (by nlinarith))).eval G =
      orLowStateAt hq G ω ((r + 1) * q) (by nlinarith) := by
  have hcast : ∀ (q₁ q₂ : ℕ) (heq : q₁ = q₂) (a : DetDemandORAlg n (GreedyState n) 1 q₁),
      (heq ▸ a).eval G = a.eval G := by rintro q₁ _ rfl a; rfl
  unfold orLowOneRound
  rw [hcast, DetDemandORAlg.eval_map, DetDemandORAlg.eval_parList]
  set st := orLowStateAt hq G ω (r * q) (by nlinarith)
  have hRstart : st.Rstart = st.R :=
    (orLowStateAt_inv hq G ω (r * q) (by nlinarith)).2.2.2.2 (Nat.mul_mod_left r q)
  set outs := ((List.finRange q).map fun g ↦
      orSamplerDetAlg (ω ⟨r * q + g.1, by nlinarith [g.isLt]⟩).1.1 st.R
        (ω ⟨r * q + g.1, by nlinarith [g.isLt]⟩).2).map (fun a ↦ a.eval G)
  have hresp : ∀ g : Fin q,
      (if hlt : g.1 < outs.length then
        match outs[g.1]'hlt with
        | .nbr v => some v
        | _ => none
      else none) =
      orSampleNbr G st.R (ω ⟨r * q + g.1, by nlinarith [g.isLt]⟩).1.1
        (ω ⟨r * q + g.1, by nlinarith [g.isLt]⟩).2 := by
    intro g
    have hlt : g.1 < outs.length := by simp [outs]
    simp only [hlt, ↓reduceDIte]
    have hget : outs[g.1]'hlt =
        samplerEvalPure G (ω ⟨r * q + g.1, by nlinarith [g.isLt]⟩).1.1 st.R
          (ω ⟨r * q + g.1, by nlinarith [g.isLt]⟩).2 := by
      dsimp only [outs]
      rw [List.getElem_map, List.getElem_map, List.getElem_finRange]
      exact orSamplerDetAlg_eval_eq_pure G _ st.R _
    rw [hget, orSampleNbr_eq]
    cases samplerEvalPure G (ω ⟨r * q + g.1, by nlinarith [g.isLt]⟩).1.1 st.R
        (ω ⟨r * q + g.1, by nlinarith [g.isLt]⟩).2 <;> rfl
  have hfold : ∀ (m : ℕ) (hm : m ≤ q),
      let acc := (List.finRange m).foldl (fun (acc : GreedyState n) (g : Fin m) ↦
        let j : Fin (k * q) := ⟨r * q + g.1, by nlinarith [g.isLt]⟩
        let u : Fin n := (ω j).1.1
        if u ∈ acc.L then
          match orSampleNbr G st.R u (ω j).2 with
          | some v => if v ∈ acc.R then ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
              else acc
          | none => acc
        else acc) ⟨st.M, st.L, st.R, st.R⟩
      (m < q → acc = orLowStateAt hq G ω (r * q + m) (by nlinarith)) ∧
      (m = q → GreedyState.mk acc.M acc.L acc.R acc.R =
        orLowStateAt hq G ω ((r + 1) * q) (by nlinarith)) := by
    intro m
    induction m with
    | zero =>
      intro _
      refine ⟨fun _ ↦ ?_, fun h0 ↦ absurd h0 (by omega)⟩
      change GreedyState.mk st.M st.L st.R st.R = st
      dsimp only [st] at hRstart ⊢
      cases hst : orLowStateAt hq G ω (r * q) (by nlinarith) with
      | mk M L R Rstart =>
        rw [hst] at hRstart
        dsimp only at hRstart
        rw [hRstart]
    | succ m ih =>
      intro hm
      have hprev := (ih (by omega)).1 (by omega)
      have hfr : List.finRange (m + 1) =
          (List.finRange m).map Fin.castSucc ++ [Fin.last m] := List.finRange_succ_last
      have hstep_fold :
          (List.finRange (m + 1)).foldl (fun (acc : GreedyState n) (g : Fin (m + 1)) ↦
            let j : Fin (k * q) := ⟨r * q + g.1, by nlinarith [g.isLt]⟩
            let u : Fin n := (ω j).1.1
            if u ∈ acc.L then
              match orSampleNbr G st.R u (ω j).2 with
              | some v =>
                  if v ∈ acc.R then ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
                  else acc
              | none => acc
            else acc) ⟨st.M, st.L, st.R, st.R⟩ =
          (let acc := orLowStateAt hq G ω (r * q + m) (by nlinarith)
           let j : Fin (k * q) := ⟨r * q + m, by nlinarith⟩
           let u : Fin n := (ω j).1.1
           if u ∈ acc.L then
             match orSampleNbr G st.R u (ω j).2 with
             | some v =>
                 if v ∈ acc.R then ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
                 else acc
             | none => acc
           else acc) := by
        rw [hfr, List.foldl_append, List.foldl_map, List.foldl_cons, List.foldl_nil]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [hprev]
      rw [hstep_fold]
      set acc := orLowStateAt hq G ω (r * q + m) (by nlinarith)
      have hacc_Rs : acc.Rstart = st.R := by
        have hstep_Rs : ∀ (j : ℕ) (hj : j < q),
            (orLowStateAt hq G ω (r * q + j) (by nlinarith)).Rstart = st.R := by
          intro j
          induction j with
          | zero => intro _; simpa using hRstart
          | succ j ihj =>
            intro hj
            have hjp := ihj (by omega)
            have heq_st : orLowStateAt hq G ω (r * q + (j + 1)) (by nlinarith) =
                orLowStateAt hq G ω ((r * q + j) + 1) (by nlinarith) := by congr 1
            rw [heq_st]
            unfold orLowStateAt orLowStepUpd
            have hmod : (r * q + j + 1) % q ≠ 0 := by
              rw [show r * q + j + 1 = r * q + (j + 1) by omega, Nat.mul_add_mod_self_right,
                Nat.mod_eq_of_lt hj]
              omega
            dsimp only; simp only [hmod, ↓reduceIte]
            split_ifs
            · cases orSampleNbr _ _ _ _ with
              | none => exact hjp
              | some v => dsimp only; split_ifs <;> exact hjp
            · exact hjp
        exact hstep_Rs m (by omega)
      have hsucc_eq : orLowStateAt hq G ω (r * q + m + 1) (by nlinarith) =
          let j : Fin (k * q) := ⟨r * q + m, by nlinarith⟩
          let u : Fin n := (ω j).1.1
          let st' : GreedyState n :=
            if u ∈ acc.L then
              match orSampleNbr G st.R u (ω j).2 with
              | some v =>
                  if v ∈ acc.R then ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
                  else acc
              | none => acc
            else acc
          if (r * q + m + 1) % q = 0 then ⟨st'.M, st'.L, st'.R, st'.R⟩ else st' := by
        unfold orLowStateAt orLowStepUpd
        dsimp only [acc] at hacc_Rs ⊢
        rw [hacc_Rs]
      refine ⟨fun hlt ↦ ?_, fun heq ↦ ?_⟩
      · have hmod0 : (r * q + m + 1) % q ≠ 0 := by
          rw [show r * q + m + 1 = r * q + (m + 1) by omega, Nat.mul_add_mod_self_right,
            Nat.mod_eq_of_lt hlt]
          omega
        have heq_st : orLowStateAt hq G ω (r * q + (m + 1)) (by nlinarith) =
            orLowStateAt hq G ω (r * q + m + 1) (by nlinarith) := by congr 1
        rw [heq_st, hsucc_eq]
        simp only [hmod0, ↓reduceIte]
      · have hmod0 : (r * q + m + 1) % q = 0 := by
          rw [show r * q + m + 1 = (r + 1) * q by nlinarith]
          exact Nat.mul_mod_left (r + 1) q
        rw [show orLowStateAt hq G ω ((r + 1) * q) (by nlinarith) =
            orLowStateAt hq G ω (r * q + m + 1) (by nlinarith) by congr 1; nlinarith, hsucc_eq]
        simp only [hmod0, ↓reduceIte]
  have hfold_q := (hfold q le_rfl).2 rfl
  refine Eq.trans ?_ hfold_q
  dsimp only
  have hfold_eq :
      (List.finRange q).foldl (fun (acc : GreedyState n) (g : Fin q) ↦
        let j : Fin (k * q) := ⟨r * q + g.1, by nlinarith [g.isLt]⟩
        let u : Fin n := (ω j).1.1
        let resp : Option (Fin n) :=
          if hlt : g.1 < outs.length then
            match outs[g.1]'hlt with
            | .nbr v => some v
            | _ => none
          else none
        if u ∈ acc.L then
          match resp with
          | some v => if v ∈ acc.R then ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
              else acc
          | none => acc
        else acc) ⟨st.M, st.L, st.R, st.R⟩ =
      (List.finRange q).foldl (fun (acc : GreedyState n) (g : Fin q) ↦
        let j : Fin (k * q) := ⟨r * q + g.1, by nlinarith [g.isLt]⟩
        let u : Fin n := (ω j).1.1
        if u ∈ acc.L then
          match orSampleNbr G st.R u (ω j).2 with
          | some v => if v ∈ acc.R then ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
              else acc
          | none => acc
        else acc) ⟨st.M, st.L, st.R, st.R⟩ := by
    congr 1
    funext acc g
    dsimp only
    rw [hresp g]
  rw [hfold_eq]

/-- `k`-round deterministic low-budget Demand-OR greedy algorithm. -/
noncomputable def orLowDetAlgCore {n k q T : ℕ} (hq : 1 ≤ q) (ω : OrLowTape n k q hq T) :
    (rem r : ℕ) → (hsum : r + rem = k) → GreedyState n →
      DetDemandORAlg n (GreedyState n) rem (q * samplerQueryCount n T)
  | 0, _, _, st => .done st
  | rem + 1, r, hsum, st =>
      have hadd : 1 + rem = rem + 1 := by omega
      hadd ▸ (orLowOneRound hq ω r (by omega) st).bind fun st' ↦
        orLowDetAlgCore hq ω rem (r + 1) (by omega) st'

/-- Evaluation of `orLowDetAlgCore` matches `orLowStateAt`. -/
theorem orLowDetAlgCore_eval_eq {n k q T : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (ω : OrLowTape n k q hq T) :
    ∀ (rem r : ℕ) (hsum : r + rem = k),
      (orLowDetAlgCore hq ω rem r hsum (orLowStateAt hq G ω (r * q) (by nlinarith))).eval G =
        orLowStateAt hq G ω ((r + rem) * q) (by nlinarith) := by
  intro rem
  induction rem with
  | zero => intro r hsum; simp only [orLowDetAlgCore, DetDemandORAlg.eval_done, Nat.add_zero]
  | succ rem ih =>
    intro r hsum
    have hcast : ∀ (k₁ k₂ : ℕ) (heq : k₁ = k₂)
        (a : DetDemandORAlg n (GreedyState n) k₁ (q * samplerQueryCount n T)),
        (heq ▸ a).eval G = a.eval G := by rintro k₁ _ rfl a; rfl
    unfold orLowDetAlgCore
    rw [hcast, DetDemandORAlg.eval_bind, orLowOneRound_eval hq G ω r (by omega)]
    exact (ih (r + 1) (by omega)).trans (by congr 1; ring)

/-- Step distribution for the low-budget Demand-OR greedy algorithm: independent uniform group
member and independent Demand-OR sampler tape. -/
noncomputable def orLowStepDist {n k q T : ℕ} (hq : 1 ≤ q) (hqn : q < n) (j : Fin (k * q)) :
    PMF (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩ × SamplerTape n T) :=
  let : Nonempty (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩) := nonempty_lowGroup hqn _
  (uniformOfFintype (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩)).bind fun u ↦
    (samplerDist n T).map fun τ ↦ (u, τ)

/-- Expectation under `orLowStepDist` factors as the average over the group of expectations under
`samplerDist n T`. -/
private lemma pmfExpect_orLowStepDist {n k q T : ℕ} (hq : 1 ≤ q) (hqn : q < n) (j : Fin (k * q))
    (f : LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩ × SamplerTape n T → ℝ) :
    pmfExpect (orLowStepDist hq hqn j) f =
      (∑ u : LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩,
        pmfExpect (samplerDist n T) (fun τ ↦ f (u, τ))) /
      (Fintype.card (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩) : ℝ) := by
  let : Nonempty (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩) := nonempty_lowGroup hqn _
  have hprob : ∀ (u : LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩) (τ : SamplerTape n T),
      (orLowStepDist hq hqn j (u, τ)).toReal =
        (Fintype.card (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩) : ℝ)⁻¹ *
          (samplerDist n T τ).toReal := by
    intro u τ
    unfold orLowStepDist
    rw [PMF.bind_apply, tsum_fintype]
    have hsingle : ∀ u' : LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩,
        uniformOfFintype (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩) u' *
          ((samplerDist n T).map fun τ' ↦ (u', τ')) (u, τ) =
        if u' = u then
          (Fintype.card (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩) : ENNReal)⁻¹ *
            samplerDist n T τ
        else 0 := by
      intro u'
      rw [PMF.map_apply, tsum_fintype]
      by_cases hu : u' = u
      · subst hu
        simp only [↓reduceIte, uniformOfFintype_apply]
        congr 1
        rw [Finset.sum_eq_single τ]
        · simp
        · intro τ' _ hne; simp [Ne.symm hne]
        · intro hnot; exact absurd (Finset.mem_univ τ) hnot
      · simp only [hu, ↓reduceIte]
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ' _ ↦ ?_)
        have hne : (u, τ) ≠ (u', τ') := fun h ↦ hu (Prod.mk.inj h).1.symm
        simp [hne]
    simp only [hsingle, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  rw [pmfExpect_eq_sum, Fintype.sum_prod_type]
  simp_rw [hprob, mul_assoc, ← Finset.mul_sum, ← pmfExpect_eq_sum]
  ring

/-- The `k`-round randomised low-budget Demand-OR greedy matching algorithm (`1 ≤ q < n`), using
`q * samplerQueryCount n T` queries per round. -/
noncomputable def orGreedyLow {n k q T : ℕ} (hq : 1 ≤ q) (hqn : q < n) :
    RandDemandORAlg n k (q * samplerQueryCount n T)
      (OrLowTape n k q hq T) (Finset (Fin n × Fin n)) where
  dist := pi (orLowStepDist hq hqn)
  alg := fun ω ↦ (orLowDetAlgCore hq ω k 0 (Nat.zero_add k) (GreedyState.init n)).map GreedyState.M

/-- `orGreedyLow` is always valid. -/
theorem orGreedyLow_alwaysValid {n k q T : ℕ} (hq : 1 ≤ q) (hqn : q < n) :
    (orGreedyLow (n := n) (k := k) (q := q) (T := T) hq hqn).AlwaysValid := by
  rw [RandDemandORAlg.alwaysValid_iff]
  intro ω G
  change IsMatching G (((orLowDetAlgCore hq ω k 0 (Nat.zero_add k)
    (GreedyState.init n)).map GreedyState.M).eval G)
  rw [DetDemandORAlg.eval_map]
  have h0 : GreedyState.init n = orLowStateAt hq G ω (0 * q) (by omega) := by
    simp [orLowStateAt_zero]
  rw [h0, orLowDetAlgCore_eval_eq hq G ω k 0 (Nat.zero_add k)]
  simpa using (orLowStateAt_inv hq G ω (k * q) le_rfl).1

/-- `orLowStateAt` monotonicity and `Rstart` invariance within a round. -/
private lemma orLowStateAt_mono_and_Rstart {n k q T : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (ω : OrLowTape n k q hq T) :
    (∀ {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ k * q) (hm₂ : m₂ ≤ k * q), m₁ ≤ m₂ →
      (orLowStateAt hq G ω m₂ hm₂).L ⊆ (orLowStateAt hq G ω m₁ hm₁).L ∧
      (orLowStateAt hq G ω m₂ hm₂).R ⊆ (orLowStateAt hq G ω m₁ hm₁).R) ∧
    (∀ (r : Fin k) (g : Fin q),
      (orLowStateAt hq G ω (r.1 * q + g.1) (by nlinarith [r.isLt, g.isLt])).Rstart =
        (orLowStateAt hq G ω (r.1 * q) (by nlinarith [r.isLt])).R) := by
  constructor
  · intro m₁ m₂ hm₁ hm₂ hle
    induction m₂ with
    | zero =>
      have h0 : m₁ = 0 := by omega
      subst h0; exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
    | succ m₂ ih =>
      rcases Nat.eq_or_lt_of_le hle with rfl | hlt
      · exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
      · have hprev := ih (Nat.le_of_succ_le hm₂) (Nat.le_of_lt_succ hlt)
        set st := orLowStateAt hq G ω m₂ (Nat.le_of_succ_le hm₂)
        set u := (ω ⟨m₂, hm₂⟩).1.1
        set st' : GreedyState n :=
          if u ∈ st.L then
            match orSampleNbr G st.Rstart u (ω ⟨m₂, hm₂⟩).2 with
            | some v => if v ∈ st.R then ⟨insert (u, v) st.M, st.L.erase u, st.R.erase v, st.Rstart⟩
                        else st
            | none => st
          else st
        have hst'_sub : st'.L ⊆ st.L ∧ st'.R ⊆ st.R := by
          dsimp only [st']
          by_cases huL : u ∈ st.L
          · simp only [huL, ↓reduceIte]
            cases orSampleNbr G st.Rstart u (ω ⟨m₂, hm₂⟩).2 with
            | none => exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
            | some v =>
              dsimp only
              split_ifs
              · exact ⟨Finset.erase_subset _ _, Finset.erase_subset _ _⟩
              · exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
          · simp only [huL, ↓reduceIte]; exact ⟨Finset.Subset.rfl, Finset.Subset.rfl⟩
        have hstep : orLowStateAt hq G ω (m₂ + 1) hm₂ =
            if (m₂ + 1) % q = 0 then ⟨st'.M, st'.L, st'.R, st'.R⟩ else st' := rfl
        rw [hstep]
        split_ifs
        · exact ⟨hst'_sub.1.trans hprev.1, hst'_sub.2.trans hprev.2⟩
        · exact ⟨hst'_sub.1.trans hprev.1, hst'_sub.2.trans hprev.2⟩
  · intro r ⟨m, hm⟩
    induction m with
    | zero =>
      simpa using (orLowStateAt_inv hq G ω (r.1 * q) (by nlinarith [r.isLt])).2.2.2.2
        (Nat.mul_mod_left r.1 q)
    | succ m ih =>
      have hprev := ih (by omega)
      have hmod : (r.1 * q + m + 1) % q ≠ 0 := by
        have h1 : r.1 * q + m + 1 = r.1 * q + (m + 1) := by omega
        rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hm]
        omega
      have hstep : (orLowStateAt hq G ω (r.1 * q + (m + 1)) (by nlinarith [r.isLt, hm])).Rstart =
          (orLowStateAt hq G ω (r.1 * q + m) (by nlinarith [r.isLt, hm])).Rstart := by
        set st := orLowStateAt hq G ω (r.1 * q + m) (by nlinarith [r.isLt, hm])
        have hstep_eq : orLowStateAt hq G ω (r.1 * q + (m + 1)) (by nlinarith [r.isLt, hm]) =
            orLowStepUpd hq G ⟨r.1 * q + m, by nlinarith [r.isLt, hm]⟩ st
              (ω ⟨r.1 * q + m, by nlinarith [r.isLt, hm]⟩) := rfl
        rw [hstep_eq]
        unfold orLowStepUpd
        dsimp only
        simp only [hmod, ↓reduceIte]
        by_cases huL : (ω ⟨r.1 * q + m, by nlinarith [r.isLt, hm]⟩).1.1 ∈ st.L
        · simp only [huL, ↓reduceIte]
          cases orSampleNbr G st.Rstart (ω ⟨r.1 * q + m, by nlinarith [r.isLt, hm]⟩).1.1
              (ω ⟨r.1 * q + m, by nlinarith [r.isLt, hm]⟩).2 with
          | none => rfl
          | some v => dsimp only; split_ifs <;> rfl
        · simp only [huL, ↓reduceIte]
      exact hstep.trans hprev

private lemma orLow_runStepState_snoc {σ : Type*} :
    ∀ {N : ℕ} {β : Fin (N + 1) → Type*} (upd : ∀ i, σ → β i → σ) (s₀ : σ) (τ : ∀ i, β i),
      runStepState upd s₀ τ =
        upd (Fin.last N) (runStepState (fun i : Fin N ↦ upd i.castSucc) s₀ (fun i ↦ τ i.castSucc))
          (τ (Fin.last N))
  | 0, _, _, _, _ => by simp only [runStepState_succ, runStepState_zero]; rfl
  | _ + 1, _, upd, s₀, τ => by
      conv_lhs => rw [runStepState_succ]
      conv_rhs => rw [runStepState_succ]
      exact orLow_runStepState_snoc (fun i ↦ upd i.succ) (upd 0 s₀ (τ 0)) (fun i ↦ τ i.succ)

private lemma orLow_runStepSum_snoc {σ : Type*} :
    ∀ {N : ℕ} {β : Fin (N + 1) → Type*} (upd : ∀ i, σ → β i → σ) (val : ∀ i, σ → β i → ℝ)
      (s₀ : σ) (τ : ∀ i, β i),
      runStepSum upd val s₀ τ =
        runStepSum (fun i : Fin N ↦ upd i.castSucc) (fun i ↦ val i.castSucc) s₀
          (fun i ↦ τ i.castSucc) +
        val (Fin.last N) (runStepState (fun i : Fin N ↦ upd i.castSucc) s₀ (fun i ↦ τ i.castSucc))
          (τ (Fin.last N))
  | 0, _, _, _, _, _ => by
      simp only [runStepSum_succ, runStepSum_zero, runStepState_zero, zero_add, add_zero]; rfl
  | _ + 1, _, upd, val, s₀, τ => by
      conv_lhs => rw [runStepSum_succ]
      conv_rhs => rw [runStepSum_succ, runStepState_succ]
      rw [orLow_runStepSum_snoc (fun i ↦ upd i.succ) (fun i ↦ val i.succ) (upd 0 s₀ (τ 0))
        (fun i ↦ τ i.succ)]
      exact (add_assoc _ _ _).symm

private lemma orLow_runStepComp_snoc {σ : Type*} :
    ∀ {N : ℕ} {β : Fin (N + 1) → Type*} [∀ i, Fintype (β i)] (p : ∀ i, PMF (β i))
      (upd : ∀ i, σ → β i → σ) (val : ∀ i, σ → β i → ℝ) (s₀ : σ) (τ : ∀ i, β i),
      runStepComp p upd val s₀ τ =
        runStepComp (fun i : Fin N ↦ p i.castSucc) (fun i ↦ upd i.castSucc)
          (fun i ↦ val i.castSucc) s₀ (fun i ↦ τ i.castSucc) +
        pmfExpect (p (Fin.last N))
          (val (Fin.last N)
            (runStepState (fun i : Fin N ↦ upd i.castSucc) s₀ (fun i ↦ τ i.castSucc)))
  | 0, _, _, _, _, _, _, _ => by
      simp only [runStepComp_succ, runStepComp_zero, runStepState_zero, zero_add, add_zero]; rfl
  | _ + 1, _, _, p, upd, val, s₀, τ => by
      conv_lhs => rw [runStepComp_succ]
      conv_rhs => rw [runStepComp_succ, runStepState_succ]
      rw [orLow_runStepComp_snoc (fun i ↦ p i.succ) (fun i ↦ upd i.succ) (fun i ↦ val i.succ)
        (upd 0 s₀ (τ 0)) (fun i ↦ τ i.succ)]
      exact (add_assoc _ _ _).symm

/-- `runStepSum` and `runStepComp` identities for the low-budget Demand-OR greedy algorithm. -/
private lemma orLow_runStep_identities {n k q T : ℕ} (hq : 1 ≤ q) (hqn : q < n)
    (G : BipartiteGraph n) (ω : OrLowTape n k q hq T) :
    runStepSum (orLowStepUpd hq G) (orLowStepVal hq G) (GreedyState.init n) ω =
      ((orLowStateAt hq G ω (k * q) le_rfl).M.card : ℝ) ∧
    runStepComp (orLowStepDist (T := T) hq hqn) (orLowStepUpd hq G) (orLowStepVal hq G)
        (GreedyState.init n) ω =
      ∑ j : Fin (k * q),
        pmfExpect (orLowStepDist (T := T) hq hqn j)
          (orLowStepVal hq G j (orLowStateAt hq G ω j.1 j.isLt.le)) := by
  have hst_gen : ∀ (m : ℕ) (hm : m ≤ k * q),
      runStepState (fun i : Fin m ↦ orLowStepUpd hq G ⟨i.1, lt_of_lt_of_le i.isLt hm⟩)
        (GreedyState.init n) (fun i : Fin m ↦ ω ⟨i.1, lt_of_lt_of_le i.isLt hm⟩) =
      orLowStateAt hq G ω m hm := by
    intro m
    induction m with
    | zero => intro _; simp only [runStepState_zero, orLowStateAt_zero]
    | succ m ih =>
      intro hm
      rw [orLow_runStepState_snoc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ih (Nat.le_of_succ_le hm)]
      rfl
  constructor
  · have hgen : ∀ (m : ℕ) (hm : m ≤ k * q),
        runStepSum (fun i : Fin m ↦ orLowStepUpd hq G ⟨i.1, lt_of_lt_of_le i.isLt hm⟩)
          (fun i : Fin m ↦ orLowStepVal hq G ⟨i.1, lt_of_lt_of_le i.isLt hm⟩)
          (GreedyState.init n) (fun i : Fin m ↦ ω ⟨i.1, lt_of_lt_of_le i.isLt hm⟩) =
        ((orLowStateAt hq G ω m hm).M.card : ℝ) := by
      intro m
      induction m with
      | zero =>
        intro _
        simp only [runStepSum_zero, orLowStateAt_zero, GreedyState.init_M, Finset.card_empty,
          Nat.cast_zero]
      | succ m ih =>
        intro hm
        rw [orLow_runStepSum_snoc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hm), hst_gen m (Nat.le_of_succ_le hm)]
        set st := orLowStateAt hq G ω m (Nat.le_of_succ_le hm)
        have hinv := orLowStateAt_inv hq G ω m (Nat.le_of_succ_le hm)
        have hstep : orLowStateAt hq G ω (m + 1) hm =
            orLowStepUpd hq G ⟨m, hm⟩ st (ω ⟨m, hm⟩) := rfl
        rw [hstep]
        unfold orLowStepUpd orLowStepVal
        dsimp only
        by_cases huL : (ω ⟨m, hm⟩).1.1 ∈ st.L
        · cases hsn : orSampleNbr G st.Rstart (ω ⟨m, hm⟩).1.1 (ω ⟨m, hm⟩).2 with
          | none =>
            simp only [huL, reduceCtorEq, and_false, exists_false, ↓reduceIte, add_zero]
            split_ifs <;> rfl
          | some v =>
            by_cases hvR : v ∈ st.R
            · have hnotmem : ((ω ⟨m, hm⟩).1.1, v) ∉ st.M := fun hM ↦ by
                have huM : (ω ⟨m, hm⟩).1.1 ∈ st.M.image Prod.fst :=
                  Finset.mem_image.mpr ⟨((ω ⟨m, hm⟩).1.1, v), hM, rfl⟩
                rw [hinv.2.1, Finset.mem_sdiff] at huL; exact huL.2 huM
              have hex : ∃ w ∈ st.R, some v = some w := ⟨v, hvR, rfl⟩
              simp only [huL, hvR, hex, and_self, ↓reduceIte]
              split_ifs <;> simp [Finset.card_insert_of_notMem hnotmem]
            · have hno : ¬ ∃ w ∈ st.R, some v = some w := by
                rintro ⟨w, hwR, hwv⟩; cases hwv; exact hvR hwR
              simp only [huL, hvR, hno, and_false, ↓reduceIte, add_zero]
              split_ifs <;> rfl
        · simp only [huL, false_and, ↓reduceIte, add_zero]
          split_ifs <;> rfl
    exact hgen (k * q) le_rfl
  · have hgen : ∀ (m : ℕ) (hm : m ≤ k * q),
        runStepComp (fun i : Fin m ↦ orLowStepDist (T := T) hq hqn ⟨i.1, lt_of_lt_of_le i.isLt hm⟩)
          (fun i : Fin m ↦ orLowStepUpd hq G ⟨i.1, lt_of_lt_of_le i.isLt hm⟩)
          (fun i : Fin m ↦ orLowStepVal hq G ⟨i.1, lt_of_lt_of_le i.isLt hm⟩)
          (GreedyState.init n) (fun i : Fin m ↦ ω ⟨i.1, lt_of_lt_of_le i.isLt hm⟩) =
        ∑ i : Fin m,
          pmfExpect (orLowStepDist (T := T) hq hqn ⟨i.1, lt_of_lt_of_le i.isLt hm⟩)
            (orLowStepVal hq G ⟨i.1, lt_of_lt_of_le i.isLt hm⟩
              (orLowStateAt hq G ω i.1 (le_trans i.isLt.le hm))) := by
      intro m
      induction m with
      | zero => intro _; simp only [runStepComp_zero, Finset.univ_eq_empty, Finset.sum_empty]
      | succ m ih =>
        intro hm
        rw [orLow_runStepComp_snoc]
        simp only [Fin.val_castSucc, Fin.val_last]
        rw [ih (Nat.le_of_succ_le hm), hst_gen m (Nat.le_of_succ_le hm), Fin.sum_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last]
    exact hgen (k * q) le_rfl

/-- Low-budget (`1 ≤ q < n`) expected-size guarantee for Demand-OR greedy (`δ = 1 / 16`,
`O(q log² n)` queries/round). -/
theorem demand_or_low_expected_size {n k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (hqn : q < n)
    (G : BipartiteGraph n) :
    let T := samplerTrials (1 / 16 : ℝ)
    let alg := orGreedyLow (n := n) (k := k) (q := q) (T := T) hq hqn
    let α : ℝ := max 1 ((n : ℝ) / (((k : ℝ) * (q : ℝ)) ^ ((k : ℝ) / (k + 1 : ℝ))))
    (maxMatchingSize G : ℝ) ≤ 48 * α * alg.expectedMatchingSize G := by
  classical
  have hn : 1 ≤ n := by omega
  set T := samplerTrials (1 / 16 : ℝ)
  set alg := orGreedyLow (n := n) (k := k) (q := q) (T := T) hq hqn
  set μ : ℝ := (maxMatchingSize G : ℝ)
  set s : ℝ := (q : ℝ) / (n : ℝ)
  set z : ℝ := (k : ℝ) * s
  set α : ℝ := max 1 ((n : ℝ) / (((k : ℝ) * (q : ℝ)) ^ ((k : ℝ) / (k + 1 : ℝ))))
  have hT_ge : 8 * Real.log (1 / (1 / 16 : ℝ)) ≤ (T : ℝ) := eight_mul_log_le_samplerTrials _
  set X : OrLowTape n k q hq T → ℝ :=
    runStepSum (orLowStepUpd hq G) (orLowStepVal hq G) (GreedyState.init n)
  set A : OrLowTape n k q hq T → ℝ :=
    runStepComp (orLowStepDist hq hqn) (orLowStepUpd hq G) (orLowStepVal hq G) (GreedyState.init n)
  have hX_eq : ∀ ω, X ω = ((orLowStateAt hq G ω (k * q) le_rfl).M.card : ℝ) := fun ω ↦
    (orLow_runStep_identities hq hqn G ω).1
  have hexp_eq : alg.expectedMatchingSize G = pmfExpect (pi (orLowStepDist hq hqn)) X := by
    rw [RandDemandORAlg.expectedMatchingSize_eq]
    refine pmfExpect_congr_fun _ fun ω ↦ ?_
    change (validMatchingSize G (((orLowDetAlgCore hq ω k 0 (Nat.zero_add k)
      (GreedyState.init n)).map GreedyState.M).eval G) : ℝ) = X ω
    rw [DetDemandORAlg.eval_map]
    have h0 : GreedyState.init n = orLowStateAt hq G ω (0 * q) (by omega) := by
      simp [orLowStateAt_zero]
    rw [h0, orLowDetAlgCore_eval_eq hq G ω k 0 (Nat.zero_add k)]
    have hst : orLowStateAt hq G ω ((0 + k) * q) (by simp) =
        orLowStateAt hq G ω (k * q) le_rfl := by congr 1; ring
    rw [hst, validMatchingSize_eq_card (orLowStateAt_inv hq G ω (k * q) le_rfl).1, hX_eq ω]
  -- Pathwise progress bound: `A ω ≥ (1 / 4) * max (μ - 2 X ω) 0 * min 1 (z / (X ω + 1)^{1/k})`.
  have hprog : ∀ ω : OrLowTape n k q hq T,
      (1 / 4 : ℝ) * max (μ - 2 * X ω) 0 * min 1 (z / (X ω + 1) ^ ((1 : ℝ) / k)) ≤ A ω := by
    intro ω
    rw [hX_eq ω]
    dsimp only [A]
    rw [(orLow_runStep_identities hq hqn G ω).2]
    set stFin := orLowStateAt hq G ω (k * q) le_rfl
    set Xv : ℝ := (stFin.M.card : ℝ)
    have hinvFin := orLowStateAt_inv hq G ω (k * q) le_rfl
    have hmono : ∀ {m₁ m₂ : ℕ} (hm₁ : m₁ ≤ k * q) (hm₂ : m₂ ≤ k * q), m₁ ≤ m₂ →
        (orLowStateAt hq G ω m₂ hm₂).L ⊆ (orLowStateAt hq G ω m₁ hm₁).L ∧
        (orLowStateAt hq G ω m₂ hm₂).R ⊆ (orLowStateAt hq G ω m₁ hm₁).R :=
      (orLowStateAt_mono_and_Rstart hq G ω).1
    have hRstart := (orLowStateAt_mono_and_Rstart hq G ω).2
    let e : Fin k × Fin q ≃ Fin (k * q) :=
      { toFun := fun p ↦ ⟨p.1.1 * q + p.2.1, by nlinarith [p.1.isLt, p.2.isLt]⟩
        invFun := fun j ↦ (⟨j.1 / q, Nat.div_lt_of_lt_mul (Nat.mul_comm k q ▸ j.isLt)⟩,
          ⟨j.1 % q, Nat.mod_lt j.1 hq⟩)
        left_inv := fun ⟨r, g⟩ ↦ by
          ext
          · dsimp only
            rw [mul_comm r.1 q, Nat.mul_add_div (by omega : 0 < q), Nat.div_eq_of_lt g.isLt]; omega
          · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt g.isLt]
        right_inv := fun j ↦ by
          ext; dsimp only; rw [Nat.mul_comm (j.1 / q) q]; exact Nat.div_add_mod j.1 q }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    let Rof : Fin (k + 1) → Finset (Fin n) := fun r ↦
      (orLowStateAt hq G ω (r.1 * q) (by nlinarith [r.isLt])).R
    -- Lower-bound each round's sum over `g : Fin q` by `(1/4) * s * ∑ u ∈ Usurv, fr r u`.
    obtain ⟨Mstar, hMstar_max, hMstar_card⟩ := exists_isMaxMatching G
    have hMstar : IsMatching G Mstar := hMstar_max.1
    let Usurv : Finset (Fin n) :=
      (Mstar.filter fun e' ↦ e'.1 ∈ stFin.L ∧ e'.2 ∈ stFin.R).image Prod.fst
    have hUsurv_card : max (μ - 2 * Xv) 0 ≤ (Usurv.card : ℝ) := by
      have hinj : (Usurv.card : ℝ) =
          ((Mstar.filter fun e' ↦ e'.1 ∈ stFin.L ∧ e'.2 ∈ stFin.R).card : ℝ) := by
        exact_mod_cast Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq ↦
          Prod.ext heq (hMstar.2.1 e₁.1 e₁.2 e₂.2 (Finset.mem_filter.mp h₁).1
            (heq ▸ (Finset.mem_filter.mp h₂).1))
      rw [hinj]
      have hsurv := card_surviving_opt_edges hinvFin.1 hMstar
      have hfilt_eq : (Mstar.filter fun e' ↦ e'.1 ∈ stFin.L ∧ e'.2 ∈ stFin.R) =
          (Mstar.filter fun e' ↦
            e'.1 ∉ stFin.M.image Prod.fst ∧ e'.2 ∉ stFin.M.image Prod.snd) := by
        have hLfin : stFin.L = Finset.univ \ stFin.M.image Prod.fst := hinvFin.2.1
        have hRfin : stFin.R = Finset.univ \ stFin.M.image Prod.snd := hinvFin.2.2.1
        ext e'
        simp only [Finset.mem_filter, hLfin, hRfin, Finset.mem_sdiff, Finset.mem_univ, true_and]
      rw [hfilt_eq]
      rw [hMstar_card] at hsurv
      have hsub : (maxMatchingSize G : ℝ) - 2 * Xv ≤
          ((Mstar.filter fun e' ↦
            e'.1 ∉ stFin.M.image Prod.fst ∧ e'.2 ∉ stFin.M.image Prod.snd).card : ℝ) := by
        dsimp only [Xv]
        have hcast : (maxMatchingSize G : ℝ) ≤
            ((Mstar.filter fun e' ↦
              e'.1 ∉ stFin.M.image Prod.fst ∧ e'.2 ∉ stFin.M.image Prod.snd).card : ℝ) +
            2 * (stFin.M.card : ℝ) := by exact_mod_cast hsurv
        linarith
      exact max_le hsub (Nat.cast_nonneg _)
    let fr : Fin k → Fin n → ℝ := fun r u ↦
      if (leftNeighborsIn G (Rof r.castSucc) u).Nonempty then
        ((leftNeighborsIn G (Rof r.succ) u).card : ℝ) /
          ((leftNeighborsIn G (Rof r.castSucc) u).card : ℝ)
      else 0
    have hround_ge : ∀ r : Fin k,
        (1 / 4 : ℝ) * s * (∑ u : Fin n, if u ∈ Usurv then fr r u else 0) ≤
          ∑ g : Fin q, pmfExpect (orLowStepDist (T := T) hq hqn (e (r, g)))
            (orLowStepVal hq G (e (r, g))
              (orLowStateAt hq G ω (e (r, g)).1 (e (r, g)).isLt.le)) := by
      intro r
      let eu : (Σ g : Fin q, LowGroup n q g) ≃ Fin n :=
        { toFun := fun p ↦ p.2.1
          invFun := fun u ↦ ⟨⟨u.1 % q, Nat.mod_lt u.1 hq⟩, ⟨u, rfl⟩⟩
          left_inv := fun ⟨g, ⟨u, hu⟩⟩ ↦ by
            cases g
            dsimp only at hu
            subst hu
            rfl
          right_inv := fun _ ↦ rfl }
      have hpart_n : (∑ u : Fin n, if u ∈ Usurv then fr r u else 0) =
          ∑ g : Fin q, ∑ u : LowGroup n q g, if u.1 ∈ Usurv then fr r u.1 else 0 := by
        rw [← Equiv.sum_comp eu, Fintype.sum_sigma]; rfl
      rw [hpart_n, Finset.mul_sum]
      refine Finset.sum_le_sum fun g _ ↦ ?_
      rw [pmfExpect_orLowStepDist hq hqn (e (r, g))]
      have hmod_g : (⟨(e (r, g)).1 % q, Nat.mod_lt (e (r, g)).1 hq⟩ : Fin q) = g :=
        Fin.ext (by dsimp only [e, Equiv.coe_fn_mk]
                    rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt g.isLt])
      -- Cast the group index using `hmod_g`.
      have hcast_g : ∀ (g' : Fin q) (hg' : g' = g)
          (st : GreedyState n),
          (∑ u : LowGroup n q g',
              pmfExpect (samplerDist n T) (fun τ ↦
                if u.1 ∈ st.L ∧ ∃ v ∈ st.R, orSampleNbr G st.Rstart u.1 τ = some v
                then (1 : ℝ) else 0)) /
            (Fintype.card (LowGroup n q g') : ℝ) =
          (∑ u : LowGroup n q g,
              pmfExpect (samplerDist n T) (fun τ ↦
                if u.1 ∈ st.L ∧ ∃ v ∈ st.R, orSampleNbr G st.Rstart u.1 τ = some v
                then (1 : ℝ) else 0)) /
            (Fintype.card (LowGroup n q g) : ℝ) := by
        rintro _ rfl _; rfl
      change _ ≤ (∑ u : LowGroup n q ⟨(e (r, g)).1 % q, Nat.mod_lt (e (r, g)).1 hq⟩,
          pmfExpect (samplerDist n T) (fun τ ↦
            if u.1 ∈ (orLowStateAt hq G ω (e (r, g)).1 (e (r, g)).isLt.le).L ∧
               ∃ v ∈ (orLowStateAt hq G ω (e (r, g)).1 (e (r, g)).isLt.le).R,
                 orSampleNbr G (orLowStateAt hq G ω (e (r, g)).1 (e (r, g)).isLt.le).Rstart u.1 τ =
                   some v
            then (1 : ℝ) else 0)) /
        (Fintype.card (LowGroup n q ⟨(e (r, g)).1 % q, Nat.mod_lt (e (r, g)).1 hq⟩) : ℝ)
      rw [hcast_g _ hmod_g]
      set st := orLowStateAt hq G ω (e (r, g)).1 (e (r, g)).isLt.le
      have hRs : st.Rstart = Rof r.castSucc := hRstart r g
      have hr_cast_le : r.castSucc.1 * q ≤ k * q := by
        simp only [Fin.val_castSucc]; nlinarith [r.isLt]
      have hr_succ_le : r.succ.1 * q ≤ k * q := by
        simp only [Fin.val_succ]; nlinarith [r.isLt]
      have hRsub : Rof r.succ ⊆ st.R :=
        (hmono (e (r, g)).isLt.le hr_succ_le
          (by dsimp only [e, Equiv.coe_fn_mk]; simp only [Fin.val_succ]; nlinarith [g.isLt])).2
      have hcard_pos : (0 : ℝ) < (Fintype.card (LowGroup n q g) : ℝ) := by
        have := nonempty_lowGroup hqn g
        exact_mod_cast Fintype.card_pos (α := LowGroup n q g)
      have hinv_ge : s / 2 ≤ 1 / (Fintype.card (LowGroup n q g) : ℝ) := by
        have hcle := card_lowGroup_le hq hqn g
        dsimp only [s]
        rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hcard_pos]
        have h1 : (q : ℝ) / (n : ℝ) * (Fintype.card (LowGroup n q g) : ℝ) ≤
            (q : ℝ) / (n : ℝ) * (2 * (n : ℝ) / (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hcle (by positivity)
        have hR : (q : ℝ) / (n : ℝ) * (2 * (n : ℝ) / (q : ℝ)) = 2 := by
          have hn0 : (n : ℝ) ≠ 0 := by positivity
          have hq0 : (q : ℝ) ≠ 0 := by positivity
          field_simp
        linarith
      have heach_u : ∀ u : LowGroup n q g,
          (15 / 16 : ℝ) * (if u.1 ∈ Usurv then fr r u.1 else 0) ≤
            pmfExpect (samplerDist n T) (fun τ ↦
              if u.1 ∈ st.L ∧ ∃ v ∈ st.R, orSampleNbr G st.Rstart u.1 τ = some v
              then (1 : ℝ) else 0) := by
        intro u
        by_cases hu : u.1 ∈ Usurv
        · simp only [hu, ↓reduceIte]
          rcases Finset.mem_image.mp hu with ⟨⟨u', v⟩, huv, hu'eq⟩
          have hu' : u' = u.1 := hu'eq
          subst hu'
          rcases Finset.mem_filter.mp huv with ⟨huvM, huLfin, hvRfin⟩
          have huvG : G (u.1, v) = true := hMstar.1 (u.1, v) huvM
          have huL : u.1 ∈ st.L := (hmono (e (r, g)).isLt.le le_rfl (e (r, g)).isLt.le).1 huLfin
          have hvRs : v ∈ Rof r.castSucc :=
            (hmono hr_cast_le le_rfl hr_cast_le).2 hvRfin
          have hne_Rs : (leftNeighborsIn G (Rof r.castSucc) u.1).Nonempty :=
            ⟨v, mem_leftNeighborsIn.mpr ⟨hvRs, huvG⟩⟩
          dsimp only [fr]
          simp only [hne_Rs, ↓reduceIte]
          have hprob_eq : pmfExpect (samplerDist n T) (fun τ ↦
              if u.1 ∈ st.L ∧ ∃ w ∈ st.R, orSampleNbr G st.Rstart u.1 τ = some w
              then (1 : ℝ) else 0) =
              pmfProb (samplerDist n T)
                {τ | ∃ w ∈ st.R, orSampleNbr G st.Rstart u.1 τ = some w} := by
            rw [pmfProb_eq_expect]
            refine pmfExpect_congr_fun _ fun τ ↦ by simp [huL]
          rw [hprob_eq, hRs]
          have hge := prob_orSampleNbr_mem_ge G (Rof r.castSucc) st.R u.1 hne_Rs
            (by norm_num : (0 : ℝ) < 1 / 16) hT_ge
          have hnorm : (1 - (1 / 16 : ℝ)) = 15 / 16 := by norm_num
          rw [hnorm] at hge
          refine le_trans ?_ hge
          refine mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _))
            (by norm_num)
          exact_mod_cast Finset.card_le_card (s := leftNeighborsIn G (Rof r.succ) u.1)
            (t := leftNeighborsIn G (Rof r.castSucc) u.1 ∩ st.R) fun w hw ↦ by
              have hw1 := mem_leftNeighborsIn.mp hw
              have hwRs : w ∈ Rof r.castSucc :=
                (hmono hr_cast_le hr_succ_le
                  (by simp only [Fin.val_castSucc, Fin.val_succ]; nlinarith)).2 hw1.1
              exact Finset.mem_inter.mpr ⟨mem_leftNeighborsIn.mpr ⟨hwRs, hw1.2⟩, hRsub hw1.1⟩
        · simp only [hu, ↓reduceIte, mul_zero]
          exact pmfExpect_nonneg _ fun _ ↦ by split_ifs <;> norm_num
      have hsum_nn : 0 ≤ ∑ u : LowGroup n q g, if u.1 ∈ Usurv then fr r u.1 else 0 :=
        Finset.sum_nonneg fun u _ ↦ by
          split_ifs
          · dsimp only [fr]
            split_ifs
            · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
            · exact le_rfl
          · exact le_rfl
      have hs_nn : 0 ≤ s := div_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg n)
      calc
        (1 / 4 : ℝ) * s * ∑ u : LowGroup n q g, (if u.1 ∈ Usurv then fr r u.1 else 0)
            ≤ (15 / 32 : ℝ) * s * ∑ u : LowGroup n q g, (if u.1 ∈ Usurv then fr r u.1 else 0) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by norm_num) hs_nn) hsum_nn
        _ = (s / 2) * ((15 / 16 : ℝ) * ∑ u : LowGroup n q g,
              if u.1 ∈ Usurv then fr r u.1 else 0) := by ring
        _ ≤ (1 / (Fintype.card (LowGroup n q g) : ℝ)) *
              ∑ u : LowGroup n q g, pmfExpect (samplerDist n T) (fun τ ↦
                if u.1 ∈ st.L ∧ ∃ v ∈ st.R, orSampleNbr G st.Rstart u.1 τ = some v
                then (1 : ℝ) else 0) := by
              refine mul_le_mul hinv_ge ?_ (mul_nonneg (by norm_num) hsum_nn)
                (div_nonneg zero_le_one hcard_pos.le)
              rw [Finset.mul_sum]
              exact Finset.sum_le_sum fun u _ ↦ heach_u u
        _ = (∑ u : LowGroup n q g, pmfExpect (samplerDist n T) (fun τ ↦
                if u.1 ∈ st.L ∧ ∃ v ∈ st.R, orSampleNbr G st.Rstart u.1 τ = some v
                then (1 : ℝ) else 0)) /
              (Fintype.card (LowGroup n q g) : ℝ) := by ring
    -- Sum `hround_ge` over `r : Fin k`, swap sums, and apply `sum_availability_ge` per `u ∈ Usurv`.
    have hsum_vert : ∀ u ∈ Usurv,
        (k : ℝ) / (Xv + 1) ^ ((1 : ℝ) / k) ≤ ∑ r : Fin k, fr r u := by
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨⟨u', v⟩, huv, rfl⟩
      rcases Finset.mem_filter.mp huv with ⟨huvM, _, hvRfin⟩
      have huvG : G (u', v) = true := hMstar.1 (u', v) huvM
      let deg : Fin (k + 1) → ℕ := fun r ↦ (leftNeighborsIn G (Rof r) u').card
      have hdeg_pos : ∀ r : Fin (k + 1), 1 ≤ deg r := fun r ↦ by
        have hr_le : r.1 * q ≤ k * q := Nat.mul_le_mul_right q (Nat.lt_succ_iff.mp r.isLt)
        have hvR : v ∈ Rof r := (hmono hr_le le_rfl hr_le).2 hvRfin
        exact Finset.card_pos.mpr ⟨v, mem_leftNeighborsIn.mpr ⟨hvR, huvG⟩⟩
      have hfr_eq : ∀ r : Fin k, fr r u' = (deg r.succ : ℝ) / (deg r.castSucc : ℝ) := fun r ↦ by
        dsimp only [fr, deg]
        have hne : (leftNeighborsIn G (Rof r.castSucc) u').Nonempty :=
          Finset.card_pos.mp (hdeg_pos r.castSucc)
        simp only [hne, ↓reduceIte]
      simp_rw [hfr_eq]
      have hprod : ∏ r : Fin k, ((deg r.succ : ℝ) / (deg r.castSucc : ℝ)) =
          (deg (Fin.last k) : ℝ) / (deg 0 : ℝ) := by
        have htele : ∀ m : ℕ, (hm : m ≤ k) →
            ∏ r : Fin m, ((deg ⟨r.1 + 1, by omega⟩ : ℝ) / (deg ⟨r.1, by omega⟩ : ℝ)) =
              (deg ⟨m, by omega⟩ : ℝ) / (deg ⟨0, by omega⟩ : ℝ) := by
          intro m
          induction m with
          | zero =>
            intro _
            have h0pos : (deg 0 : ℝ) ≠ 0 := ne_of_gt (by exact_mod_cast hdeg_pos 0)
            simp [div_self h0pos]
          | succ m ihm =>
            intro hm
            rw [Fin.prod_univ_castSucc]
            simp only [Fin.val_castSucc, Fin.val_last]
            rw [ihm (by omega)]
            have hmpos : (deg ⟨m, by omega⟩ : ℝ) ≠ 0 :=
              ne_of_gt (by exact_mod_cast hdeg_pos ⟨m, by omega⟩)
            field_simp
        exact htele k le_rfl
      refine sum_availability_ge hk (Nat.cast_nonneg _) _
        (fun r ↦ div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)) ?_
      rw [hprod]
      have hsub : leftNeighborsIn G (Rof 0) u' \ leftNeighborsIn G (Rof (Fin.last k)) u' ⊆
          stFin.M.image Prod.snd := by
        intro w hw
        rcases Finset.mem_sdiff.mp hw with ⟨hw0, hwK⟩
        have hwG := (mem_leftNeighborsIn.mp hw0).2
        have hwnotR : w ∉ Rof (Fin.last k) := fun hwR ↦ hwK (mem_leftNeighborsIn.mpr ⟨hwR, hwG⟩)
        have hRlast : Rof (Fin.last k) = stFin.R := by dsimp only [Rof, stFin]; rfl
        rw [hRlast, hinvFin.2.2.1, Finset.mem_sdiff] at hwnotR
        push Not at hwnotR; exact hwnotR (Finset.mem_univ w)
      have hcard_diff : deg 0 ≤ deg (Fin.last k) + stFin.M.card := by
        have h1 : (leftNeighborsIn G (Rof 0) u' \ leftNeighborsIn G (Rof (Fin.last k)) u').card ≤
            stFin.M.card :=
          (Finset.card_le_card hsub).trans Finset.card_image_le
        have hsub2 : leftNeighborsIn G (Rof (Fin.last k)) u' ⊆ leftNeighborsIn G (Rof 0) u' :=
          fun w hw ↦ mem_leftNeighborsIn.mpr ⟨(hmono (by simp) le_rfl (by simp)).2
            (mem_leftNeighborsIn.mp hw).1, (mem_leftNeighborsIn.mp hw).2⟩
        have h2 := Finset.card_sdiff_add_card_eq_card hsub2
        dsimp only [deg]; omega
      have h0pos : (0 : ℝ) < (deg 0 : ℝ) := by exact_mod_cast hdeg_pos 0
      have hdk_ge1 : (1 : ℝ) ≤ (deg (Fin.last k) : ℝ) := by exact_mod_cast hdeg_pos (Fin.last k)
      have hXv1_pos : (0 : ℝ) < Xv + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
      rw [div_le_div_iff₀ hXv1_pos h0pos, one_mul]
      have hcast : (deg 0 : ℝ) ≤ (deg (Fin.last k) : ℝ) + Xv := by
        dsimp only [Xv]; exact_mod_cast hcard_diff
      have hXv_nn : (0 : ℝ) ≤ Xv := Nat.cast_nonneg _
      nlinarith
    have hs_nn : 0 ≤ s := div_nonneg (Nat.cast_nonneg q) (Nat.cast_nonneg n)
    have hz_nn : 0 ≤ z := mul_nonneg (Nat.cast_nonneg k) hs_nn
    have hXv1_pos : (0 : ℝ) < Xv + 1 := add_pos_of_nonneg_of_pos (Nat.cast_nonneg _) zero_lt_one
    have hfrac_nn : 0 ≤ z / (Xv + 1) ^ ((1 : ℝ) / k) :=
      div_nonneg hz_nn (Real.rpow_pos_of_pos hXv1_pos _).le
    calc
      (1 / 4 : ℝ) * max (μ - 2 * Xv) 0 * min 1 (z / (Xv + 1) ^ ((1 : ℝ) / k))
          ≤ (1 / 4 : ℝ) * max (μ - 2 * Xv) 0 * (z / (Xv + 1) ^ ((1 : ℝ) / k)) :=
            mul_le_mul_of_nonneg_left (min_le_right _ _)
              (mul_nonneg (by norm_num) (le_max_right _ _))
      _ ≤ (1 / 4 : ℝ) * (Usurv.card : ℝ) * (z / (Xv + 1) ^ ((1 : ℝ) / k)) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hUsurv_card (by norm_num)) hfrac_nn
      _ = (1 / 4 : ℝ) * s * ∑ _u ∈ Usurv, ((k : ℝ) / (Xv + 1) ^ ((1 : ℝ) / k)) := by
            rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [z]; ring
      _ ≤ (1 / 4 : ℝ) * s * ∑ u ∈ Usurv, ∑ r : Fin k, fr r u :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum hsum_vert)
              (mul_nonneg (by norm_num) hs_nn)
      _ = ∑ r : Fin k, (1 / 4 : ℝ) * s * (∑ u : Fin n, if u ∈ Usurv then fr r u else 0) := by
            rw [Finset.sum_comm, Finset.mul_sum]
            refine Finset.sum_congr rfl fun r _ ↦ ?_
            congr 1
            symm
            rw [Finset.sum_ite_mem, Finset.univ_inter]
      _ ≤ ∑ r : Fin k, ∑ g : Fin q, pmfExpect (orLowStepDist hq hqn (e (r, g)))
            (orLowStepVal hq G (e (r, g))
              (orLowStateAt hq G ω (e (r, g)).1 (e (r, g)).isLt.le)) :=
            Finset.sum_le_sum fun r _ ↦ hround_ge r
  have hXnn : ∀ ω, 0 ≤ X ω := fun ω ↦ by rw [hX_eq ω]; exact Nat.cast_nonneg _
  have hAnn : ∀ ω, 0 ≤ A ω := fun ω ↦
    le_trans (mul_nonneg (mul_nonneg (by norm_num) (le_max_right _ _))
      (le_min zero_le_one (by have := hXnn ω; positivity))) (hprog ω)
  have hμn : μ ≤ (n : ℝ) := by dsimp only [μ]; exact_mod_cast maxMatchingSize_le_n G
  have hα_eq : α = max 1 ((n : ℝ) ^ ((1 : ℝ) / (k + 1 : ℝ)) /
      (z ^ ((k : ℝ) / (k + 1 : ℝ)))) := by
    dsimp only [α, z, s]; rw [approx_ratio_form_eq hn hk hq]
  dsimp only
  rw [hexp_eq, hα_eq]
  have hmin_le := or_expected_size_of_progress (pi (orLowStepDist hq hqn)) X A hk
    (Nat.cast_nonneg _) (by positivity) hXnn hAnn
    (pmfExpect_runStepSum_eq_comp (orLowStepDist hq hqn) _ _ _) hprog
  exact approx_factor_of_expected_size hn hk hq (Nat.cast_nonneg _) hμn hmin_le

/-! ### Complete Theorem `thm:demand-or-upper` (`or-query-ub.tex:18-28`) -/

/-- **Theorem `thm:demand-or-upper`** (`or-query-ub.tex:18`):
1. (Expected size, `1 ≤ q ≤ n²`, `k ≥ 1`, `n ≥ 2`) Using `k` rounds and at most
   `140 * q * (log₂ n + 2)²` Demand-OR queries per round, an always-valid randomised algorithm
   obtains a `48 * max {1, n / (k q)^{k/(k+1)}}`-approximation in expectation on every graph `G`.
2. (Constant error `2/3`, `n ≤ q ≤ n²`, `k ≥ 1`, `n ≥ 2`) Using `k` rounds and at most
   `140 * q * (log₂ n + 2)²` Demand-OR queries per round, an always-valid randomised algorithm
   obtains a `96 * max {1, n / (k q)^{k/(k+1)}}`-approximation with probability at least `2 / 3`
   on every graph `G`.
3. (High-probability `(2 + ε)`-approximation) For every fixed `ε > 0` and `c > 0`, for all
   sufficiently large `n`, with `k = ⌈2 log n / log log n⌉` rounds and at most
   `28 (c + 5) n (log₂ n + 2)³` Demand-OR queries per round, an always-valid randomised algorithm
   obtains a `(2 + ε)`-approximation with probability at least `1 - n ^ (-c)` on every graph `G`. -/
theorem thm_demand_or_upper :
    (∀ {n k q : ℕ}, 2 ≤ n → 1 ≤ k → 1 ≤ q → q ≤ n ^ 2 →
      ∃ (Q : ℕ) (Ω : Type) (_ : Fintype Ω) (alg : RandDemandORAlg n k Q Ω (Finset (Fin n × Fin n))),
        (Q : ℝ) ≤ 140 * (q : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 2) ^ 2 ∧
        alg.AlwaysValid ∧
        ∀ G : BipartiteGraph n,
          (maxMatchingSize G : ℝ) ≤
            48 * max 1 ((n : ℝ) / (((k : ℝ) * (q : ℝ)) ^ ((k : ℝ) / (k + 1 : ℝ)))) *
              alg.expectedMatchingSize G) ∧
    (∀ {n k q : ℕ}, 2 ≤ n → 1 ≤ k → n ≤ q → q ≤ n ^ 2 →
      ∃ (Q : ℕ) (Ω : Type) (_ : Fintype Ω) (alg : RandDemandORAlg n k Q Ω (Finset (Fin n × Fin n))),
        (Q : ℝ) ≤ 140 * (q : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 2) ^ 2 ∧
        alg.AlwaysValid ∧
        ∀ G : BipartiteGraph n,
          (2 / 3 : ℝ) ≤
            alg.probMatchingGe G
              ((maxMatchingSize G : ℝ) /
                (96 * max 1 ((n : ℝ) / (((k : ℝ) * (q : ℝ)) ^ ((k : ℝ) / (k + 1 : ℝ))))))) ∧
    (∀ {ε c : ℝ}, 0 < ε → 0 < c →
      ∃ N₀ : ℕ, ∀ (n : ℕ), N₀ ≤ n →
        let k := ⌈2 * Real.log n / Real.log (Real.log n)⌉₊
        let Q := n * 1 * samplerQueryCount n (samplerTrials ((n : ℝ) ^ (-(c + 4))))
        (Q : ℝ) ≤ 28 * (c + 5) * (n : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 2) ^ 3 ∧
        ∃ (Ω : Type) (_ : Fintype Ω) (alg : RandDemandORAlg n k Q Ω (Finset (Fin n × Fin n))),
          alg.AlwaysValid ∧
          ∀ G : BipartiteGraph n,
            1 - (n : ℝ) ^ (-c) ≤ alg.probMatchingGe G ((maxMatchingSize G : ℝ) / (2 + ε))) := by
  refine ⟨?_, ?_, fun hε hc ↦ demand_or_constant_approx_whp hε hc⟩
  · intro n k q hn hk hq _
    set T := samplerTrials (1 / 16 : ℝ)
    have hq_unit := const_delta_query_budget_le hn
    by_cases hnq : n ≤ q
    · have hnt_le : n * (q / n) ≤ q := Nat.mul_div_le q n
      have hQ_le : ((n * (q / n) * samplerQueryCount n T : ℕ) : ℝ) ≤
          140 * (q : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 2) ^ 2 := by
        push_cast
        have h1 : (n : ℝ) * ((q / n : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hnt_le
        have hmul := mul_le_mul h1 hq_unit (Nat.cast_nonneg _) (Nat.cast_nonneg _)
        linarith
      exact ⟨n * (q / n) * samplerQueryCount n T, OrHighTape n k (q / n) T, inferInstance,
        orGreedyHigh (by omega), hQ_le, orGreedyHigh_alwaysValid (by omega),
        fun G ↦ (demand_or_high_guarantees (by omega) hk hnq G).1⟩
    · push Not at hnq
      have hQ_le : ((q * samplerQueryCount n T : ℕ) : ℝ) ≤
          140 * (q : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 2) ^ 2 := by
        push_cast
        have hmul := mul_le_mul_of_nonneg_left hq_unit (Nat.cast_nonneg (α := ℝ) q)
        linarith
      exact ⟨q * samplerQueryCount n T, OrLowTape n k q hq T, inferInstance,
        orGreedyLow hq hnq, hQ_le, orGreedyLow_alwaysValid hq hnq,
        fun G ↦ demand_or_low_expected_size hk hq hnq G⟩
  · intro n k q hn hk hnq _
    set T := samplerTrials (1 / 16 : ℝ)
    have hq_unit := const_delta_query_budget_le hn
    have hnt_le : n * (q / n) ≤ q := Nat.mul_div_le q n
    have hQ_le : ((n * (q / n) * samplerQueryCount n T : ℕ) : ℝ) ≤
        140 * (q : ℝ) * (Real.log (n : ℝ) / Real.log 2 + 2) ^ 2 := by
      push_cast
      have h1 : (n : ℝ) * ((q / n : ℕ) : ℝ) ≤ (q : ℝ) := by exact_mod_cast hnt_le
      have hmul := mul_le_mul h1 hq_unit (Nat.cast_nonneg _) (Nat.cast_nonneg _)
      linarith
    exact ⟨n * (q / n) * samplerQueryCount n T, OrHighTape n k (q / n) T, inferInstance,
      orGreedyHigh (by omega), hQ_le, orGreedyHigh_alwaysValid (by omega),
      fun G ↦ (demand_or_high_guarantees (by omega) hk hnq G).2⟩

end Papers.arxiv_2610_18777
