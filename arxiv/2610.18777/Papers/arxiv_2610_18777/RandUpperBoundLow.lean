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


public import Papers.arxiv_2610_18777.RandUpperBoundTools

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Perm
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Randomised Upper Bounds: Low-Budget Independent-Neighbour Greedy (`1 ≤ q < n`)

Formalizes the low-budget (`1 ≤ q < n`) independent-neighbour greedy algorithm and its pathwise
progress lemma (`ub:lem:progress`) of
"Bipartite Matching with Few Rounds of Demand Queries" (`arXiv:2610.18777`, `k-round-ub.tex`).
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Probability.PMF

section IndepNbrGreedyLow

/-! #### Low-budget case (`1 ≤ q < n`) -/

/-- Balanced group `B_g = {u ∈ Fin n | u.val % q = g.val}` for `g : Fin q` when `1 ≤ q < n`. -/
abbrev LowGroup (n q : ℕ) (g : Fin q) := {u : Fin n // u.val % q = g.val}

/-- Every balanced group `LowGroup n q g` is nonempty when `q < n`. -/
theorem nonempty_lowGroup {n q : ℕ} (hqn : q < n) (g : Fin q) : Nonempty (LowGroup n q g) :=
  ⟨⟨⟨g.val, lt_trans g.isLt hqn⟩, Nat.mod_eq_of_lt g.isLt⟩⟩

/-- Randomness tape for `k` rounds of the low-budget (`1 ≤ q < n`) independent-neighbour greedy
algorithm: at step `j = r * q + g`, independently picks a uniform vertex in group `g` and a uniform
permutation of `R`. -/
abbrev LowTape (n k q : ℕ) (hq : 1 ≤ q) :=
  (j : Fin (k * q)) → LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩ × Equiv.Perm (Fin n)

/-- Product uniform distribution on `LowTape n k q hq`. -/
noncomputable def lowDist (n k q : ℕ) (hq : 1 ≤ q) (hqn : q < n) : PMF (LowTape n k q hq) :=
  pi fun j : Fin (k * q) ↦
    @uniformOfFintype (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩ × Equiv.Perm (Fin n)) _
      ⟨(⟨⟨j.1 % q, lt_trans (Nat.mod_lt j.1 hq) hqn⟩, Nat.mod_eq_of_lt (Nat.mod_lt j.1 hq)⟩,
        Equiv.refl _)⟩

/-- Single processing step of low-budget independent-neighbour greedy at step `j : Fin (k * q)`. -/
noncomputable def lowStepUpd {n k q : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (j : Fin (k * q)) (st : GreedyState n)
    (x : LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩ × Equiv.Perm (Fin n)) : GreedyState n :=
  let u : Fin n := x.1.1
  let st' : GreedyState n :=
    if u ∈ st.L then
      match sampleNbr G st.Rstart u x.2 with
      | some v =>
        if v ∈ st.R then ⟨insert (u, v) st.M, st.L.erase u, st.R.erase v, st.Rstart⟩ else st
      | none => st
    else st
  if j.1 % q + 1 = q then ⟨st'.M, st'.L, st'.R, st'.R⟩ else st'

/-- Indicator `Y_j ∈ {0, 1}` of whether step `j` adds an edge in the low-budget algorithm. -/
noncomputable def lowStepVal {n k q : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (j : Fin (k * q)) (st : GreedyState n)
    (x : LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩ × Equiv.Perm (Fin n)) : ℝ :=
  let u : Fin n := x.1.1
  if u ∈ st.L ∧ ∃ v ∈ st.R, sampleNbr G st.Rstart u x.2 = some v then 1 else 0

/-- `lowStepVal` takes values in `{0, 1}`. -/
theorem lowStepVal_zero_or_one {n k q : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (j : Fin (k * q)) (st : GreedyState n)
    (x : LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩ × Equiv.Perm (Fin n)) :
    lowStepVal hq G j st x = 0 ∨ lowStepVal hq G j st x = 1 := by
  unfold lowStepVal
  dsimp only
  split_ifs <;> simp

/-- Exact deterministic `DetDemandAlg` implementing `k` rounds of low-budget (`1 ≤ q < n`)
independent-neighbour greedy using `q` queries per round for a fixed random tape `ω`. -/
noncomputable def lowDetAlgCore {n k q : ℕ} (hq : 1 ≤ q) (ω : LowTape n k q hq) :
    (rem r : ℕ) → (hsum : r + rem = k) → GreedyState n →
      DetDemandAlg n (Finset (Fin n × Fin n)) rem q
  | 0, _, _, st => .done st.M
  | rem + 1, r, hsum, st =>
      let queries : List (DemandQuery n) :=
        (List.finRange q).map fun g ↦
          let x := ω ⟨r * q + g.1, by nlinarith [g.isLt]⟩
          ⟨x.1.1, prefPerm st.R x.2⟩
      have hqlen : queries.length ≤ q := by simp [queries]
      .step queries hqlen fun ans ↦
        let stEnd : GreedyState n :=
          (List.finRange q).foldl (fun acc g ↦
            let x := ω ⟨r * q + g.1, by nlinarith [g.isLt]⟩
            let u := x.1.1
            let resp := ans ⟨g.1, by simp [queries]⟩
            if u ∈ acc.L then
              match resp with
              | some v =>
                if v ∈ acc.R then ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
                else acc
              | none => acc
            else acc) ⟨st.M, st.L, st.R, st.R⟩
        lowDetAlgCore hq ω rem (r + 1) (by omega) ⟨stEnd.M, stEnd.L, stEnd.R, stEnd.R⟩

/-- The randomised `k`-round independent-neighbour greedy algorithm for `1 ≤ q < n`. -/
noncomputable def indepNbrGreedyLow {n k q : ℕ} (hq : 1 ≤ q) (hqn : q < n) :
    RandDemandAlg n k q (LowTape n k q hq) (Finset (Fin n × Fin n)) where
  dist := lowDist n k q hq hqn
  alg := fun ω ↦ lowDetAlgCore hq ω k 0 (Nat.zero_add k) (GreedyState.init n)

/-- Step-by-step state trajectory for `indepNbrGreedyLow`. -/
noncomputable def lowStateAt {n k q : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (ω : LowTape n k q hq) : (j : ℕ) → j ≤ k * q → GreedyState n
  | 0, _ => GreedyState.init n
  | j + 1, hj =>
      lowStepUpd hq G ⟨j, Nat.lt_of_succ_le hj⟩
        (lowStateAt hq G ω j (Nat.le_of_succ_le hj)) (ω ⟨j, Nat.lt_of_succ_le hj⟩)

/-- Validity invariant of `lowStateAt`. -/
theorem lowStateAt_inv {n k q : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (ω : LowTape n k q hq) :
    ∀ (j : ℕ) (hj : j ≤ k * q),
      let st := lowStateAt hq G ω j hj
      IsMatching G st.M ∧
        st.L = Finset.univ \ st.M.image Prod.fst ∧
        st.R = Finset.univ \ st.M.image Prod.snd ∧
        st.R ⊆ st.Rstart ∧
        (j % q = 0 → st.Rstart = st.R) := by
  intro j
  induction j with
  | zero =>
    intro hj
    simp [lowStateAt, IsMatching]
  | succ j ih =>
    intro hj
    obtain ⟨hM, hL, hR, hRsub, hRmod⟩ := ih (Nat.le_of_succ_le hj)
    set st := lowStateAt hq G ω j (Nat.le_of_succ_le hj)
    set x := ω ⟨j, Nat.lt_of_succ_le hj⟩
    set u : Fin n := x.1.1
    set st' : GreedyState n :=
      if u ∈ st.L then
        match sampleNbr G st.Rstart u x.2 with
        | some v =>
          if v ∈ st.R then ⟨insert (u, v) st.M, st.L.erase u, st.R.erase v, st.Rstart⟩ else st
        | none => st
      else st
    have hst' : IsMatching G st'.M ∧
        st'.L = Finset.univ \ st'.M.image Prod.fst ∧
        st'.R = Finset.univ \ st'.M.image Prod.snd ∧
        st'.R ⊆ st'.Rstart := by
      dsimp only [st']
      by_cases huL : u ∈ st.L
      · simp only [huL, ↓reduceIte]
        cases hsn : sampleNbr G st.Rstart u x.2 with
        | none => exact ⟨hM, hL, hR, hRsub⟩
        | some v =>
          by_cases hvR : v ∈ st.R
          · simp only [hvR, ↓reduceIte]
            have hvG : G (u, v) = true :=
              (mem_leftNeighborsIn.mp ((sampleNbr_eq_some_iff G st.Rstart u v _).mp hsn).1).2
            have hu_notM : u ∉ st.M.image Prod.fst := by
              rw [hL, Finset.mem_sdiff] at huL; exact huL.2
            have hv_notM : v ∉ st.M.image Prod.snd := by
              rw [hR, Finset.mem_sdiff] at hvR; exact hvR.2
            refine ⟨⟨?_, ?_, ?_⟩, ?_, ?_, (Finset.erase_subset v st.R).trans hRsub⟩
            · intro e he
              rcases Finset.mem_insert.mp he with rfl | heM
              · exact hvG
              · exact hM.1 e heM
            · intro a b₁ b₂ h₁ h₂
              rcases Finset.mem_insert.mp h₁ with h1 | h1 <;>
              rcases Finset.mem_insert.mp h₂ with h2 | h2
              · exact (Prod.mk.inj (h1.trans h2.symm)).2
              · exfalso
                exact hu_notM (Finset.mem_image.mpr ⟨(a, b₂), h2, (Prod.mk.inj h1).1⟩)
              · exfalso
                exact hu_notM (Finset.mem_image.mpr ⟨(a, b₁), h1, (Prod.mk.inj h2).1⟩)
              · exact hM.2.1 a b₁ b₂ h1 h2
            · intro a₁ a₂ b h₁ h₂
              rcases Finset.mem_insert.mp h₁ with h1 | h1 <;>
              rcases Finset.mem_insert.mp h₂ with h2 | h2
              · exact (Prod.mk.inj (h1.trans h2.symm)).1
              · exfalso
                exact hv_notM (Finset.mem_image.mpr ⟨(a₂, b), h2, (Prod.mk.inj h1).2⟩)
              · exfalso
                exact hv_notM (Finset.mem_image.mpr ⟨(a₁, b), h1, (Prod.mk.inj h2).2⟩)
              · exact hM.2.2 a₁ a₂ b h1 h2
            · ext z; simp [hL, Finset.image_insert, Finset.mem_erase, Finset.mem_sdiff]
            · ext z; simp [hR, Finset.image_insert, Finset.mem_erase, Finset.mem_sdiff]
          · simp only [hvR, ↓reduceIte]
            exact ⟨hM, hL, hR, hRsub⟩
      · simp only [huL, ↓reduceIte]
        exact ⟨hM, hL, hR, hRsub⟩
    dsimp only [lowStateAt, lowStepUpd]
    have heq_step :
        (if j % q + 1 = q then (⟨st'.M, st'.L, st'.R, st'.R⟩ : GreedyState n) else st') =
        (let st'' : GreedyState n :=
          if u ∈ st.L then
            match sampleNbr G st.Rstart u x.2 with
            | some v =>
              if v ∈ st.R then ⟨insert (u, v) st.M, st.L.erase u, st.R.erase v, st.Rstart⟩ else st
            | none => st
          else st
         if j % q + 1 = q then ⟨st''.M, st''.L, st''.R, st''.R⟩ else st'') := rfl
    rw [← heq_step]
    split_ifs with hlast
    · exact ⟨hst'.1, hst'.2.1, hst'.2.2.1, Finset.Subset.rfl, fun _ ↦ rfl⟩
    · refine ⟨hst'.1, hst'.2.1, hst'.2.2.1, hst'.2.2.2, fun hmod ↦ ?_⟩
      exfalso
      have hlt : j % q < q := Nat.mod_lt j hq
      have hlt1 : j % q + 1 < q := lt_of_le_of_ne hlt hlast
      have h1q : 1 < q := by omega
      have hmod1 : (j + 1) % q = j % q + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt h1q, Nat.mod_eq_of_lt hlt1]
      omega

/-- Exact equivalence between `lowDetAlgCore` evaluation and `lowStateAt`. -/
theorem lowDetAlgCore_eval_eq_lowStateAt {n k q : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (ω : LowTape n k q hq) :
    ∀ (rem r : ℕ) (hsum : r + rem = k),
      (lowDetAlgCore hq ω rem r hsum (lowStateAt hq G ω (r * q) (by nlinarith))).eval G =
        (lowStateAt hq G ω (k * q) le_rfl).M := by
  intro rem
  induction rem with
  | zero =>
    intro r hsum
    have hrk : r = k := by omega
    subst hrk
    simp [lowDetAlgCore]
  | succ rem ih =>
    intro r hsum
    simp only [lowDetAlgCore, DetDemandAlg.eval_step]
    set st := lowStateAt hq G ω (r * q) (by nlinarith)
    have hRstart : st.Rstart = st.R :=
      (lowStateAt_inv hq G ω (r * q) (by nlinarith)).2.2.2.2 (Nat.mul_mod_left r q)
    have hfold : ∀ (m : ℕ) (hm : m ≤ q),
        let acc := (List.finRange m).foldl (fun (acc : GreedyState n) (g : Fin m) ↦
          let x := ω ⟨r * q + g.1, by nlinarith [g.isLt]⟩
          let u := x.1.1
          if u ∈ acc.L then
            match dem G ⟨u, prefPerm st.R x.2⟩ with
            | some v =>
              if v ∈ acc.R then ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
              else acc
            | none => acc
          else acc) ⟨st.M, st.L, st.R, st.R⟩
        (m < q → acc = lowStateAt hq G ω (r * q + m) (by nlinarith)) ∧
        (m = q → ⟨acc.M, acc.L, acc.R, acc.R⟩ =
          lowStateAt hq G ω ((r + 1) * q) (by nlinarith)) := by
      intro m
      induction m with
      | zero =>
        intro hm
        refine ⟨fun _ ↦ ?_, fun h0 ↦ by omega⟩
        simp only [List.finRange_zero, List.foldl_nil, Nat.add_zero]
        exact (show (⟨st.M, st.L, st.R, st.R⟩ : GreedyState n) = ⟨st.M, st.L, st.R, st.Rstart⟩ from
          congrArg (GreedyState.mk st.M st.L st.R) hRstart.symm)
      | succ m ihm =>
        intro hm
        have hprev := (ihm (by omega)).1 (by omega)
        simp only [List.finRange_succ_last, List.foldl_append, List.foldl_cons, List.foldl_nil,
          List.foldl_map, Fin.val_castSucc, Fin.val_last]
        have hcast_eq : (List.finRange m).foldl (fun (acc : GreedyState n) (g : Fin m) ↦
            let x := ω ⟨r * q + g.1, by nlinarith [g.isLt]⟩
            let u := x.1.1
            if u ∈ acc.L then
              match dem G ⟨u, prefPerm st.R x.2⟩ with
              | some v =>
                if v ∈ acc.R then ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
                else acc
              | none => acc
            else acc) ⟨st.M, st.L, st.R, st.R⟩ =
            lowStateAt hq G ω (r * q + m) (by nlinarith) := hprev
        rw [hcast_eq]
        have hRstart_m : (lowStateAt hq G ω (r * q + m) (by nlinarith)).Rstart = st.R := by
          rw [← hprev]
          clear hprev hcast_eq ihm
          suffices ∀ (l : List (Fin m)) (init : GreedyState n),
              init.Rstart = st.R →
              (l.foldl (fun (acc : GreedyState n) (g : Fin m) ↦
                let x := ω ⟨r * q + g.1, by nlinarith [g.isLt]⟩
                let u := x.1.1
                if u ∈ acc.L then
                  match dem G ⟨u, prefPerm st.R x.2⟩ with
                  | some v =>
                    if v ∈ acc.R then
                      ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
                    else acc
                  | none => acc
                else acc) init).Rstart = st.R by
            exact this (List.finRange m) ⟨st.M, st.L, st.R, st.R⟩ rfl
          intro l
          induction l with
          | nil => intro init hi; exact hi
          | cons a as ihl =>
            intro init hi
            apply ihl
            dsimp only
            split_ifs
            · cases dem G _ with
              | none => exact hi
              | some v => dsimp only; split_ifs <;> simp [hi]
            · exact hi
        have hRsub_m : (lowStateAt hq G ω (r * q + m) (by nlinarith)).R ⊆ st.R :=
          (lowStateAt_inv hq G ω (r * q + m) (by nlinarith)).2.2.2.1.trans (by rw [hRstart_m])
        have hmatch_eq : ∀ (acc : GreedyState n) (u : Fin n) (π : Equiv.Perm (Fin n)),
            acc.R ⊆ st.R →
            (match dem G ⟨u, prefPerm st.R π⟩ with
              | some v =>
                if v ∈ acc.R then
                  (⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩ : GreedyState n)
                else acc
              | none => acc) =
            (match sampleNbr G st.R u π with
              | some v =>
                if v ∈ acc.R then
                  (⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩ : GreedyState n)
                else acc
              | none => acc) := by
          intro acc u π hsub
          rw [sampleNbr_eq]
          cases hdem : dem G ⟨u, prefPerm st.R π⟩ with
          | none => rfl
          | some v =>
            by_cases hvR : v ∈ acc.R
            · have hvS : v ∈ st.R := hsub hvR
              simp [hvR, hvS]
            · by_cases hvS : v ∈ st.R <;> simp [hvR, hvS]
        have hmod : (r * q + m) % q = m := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        constructor
        · intro hlt
          change _ = lowStateAt hq G ω ((r * q + m) + 1) (by nlinarith)
          dsimp only [lowStateAt, lowStepUpd]
          have hne : ¬ (m + 1 = q) := by omega
          simp only [hmod, hne, ↓reduceIte, hRstart_m]
          by_cases huL : (ω ⟨r * q + m, by nlinarith⟩).1.1 ∈
              (lowStateAt hq G ω (r * q + m) (by nlinarith)).L
          · simp only [huL, ↓reduceIte]
            exact hmatch_eq _ _ _ hRsub_m
          · simp only [huL, ↓reduceIte]
        · intro heqq
          have heq_idx : (r + 1) * q = r * q + m + 1 := by nlinarith
          have hcast_st : ∀ (j₁ j₂ : ℕ) (h1 : j₁ ≤ k * q) (h2 : j₂ ≤ k * q),
              j₁ = j₂ → lowStateAt hq G ω j₁ h1 = lowStateAt hq G ω j₂ h2 := by
            rintro j₁ _ h1 h2 rfl; rfl
          rw [hcast_st ((r + 1) * q) (r * q + m + 1) (by nlinarith) (by nlinarith) heq_idx]
          dsimp only [lowStateAt, lowStepUpd]
          simp only [hmod, heqq, ↓reduceIte, hRstart_m]
          by_cases huL : (ω ⟨r * q + m, by nlinarith⟩).1.1 ∈
              (lowStateAt hq G ω (r * q + m) (by nlinarith)).L
          · simp only [huL, ↓reduceIte]
            rw [hmatch_eq _ _ _ hRsub_m]
          · simp only [huL, ↓reduceIte]
    have hfold_q := (hfold q le_rfl).2 rfl
    set qs : List (DemandQuery n) :=
      (List.finRange q).map fun g' : Fin q ↦
        let x := ω ⟨r * q + g'.1, by nlinarith [g'.isLt]⟩
        ⟨x.1.1, prefPerm st.R x.2⟩
    have hqlen : ∀ g : Fin q, g.1 < qs.length := fun g ↦ by simp [qs]
    have hget_q : ∀ g : Fin q,
        dem G (qs[g.1]'(hqlen g)) =
        dem G ⟨(ω ⟨r * q + g.1, by nlinarith [g.isLt]⟩).1.1,
          prefPerm st.R (ω ⟨r * q + g.1, by nlinarith [g.isLt]⟩).2⟩ := by
      intro g
      simp only [qs, List.getElem_map]
      have hfr : (List.finRange q)[g.1]'(by simp) = g := List.getElem_finRange _
      exact congrArg (fun g' : Fin q ↦
        dem G ⟨(ω ⟨r * q + g'.1, by nlinarith [g'.isLt]⟩).1.1,
          prefPerm st.R (ω ⟨r * q + g'.1, by nlinarith [g'.isLt]⟩).2⟩) hfr
    have hstep_eq :
        (let stEnd : GreedyState n := (List.finRange q).foldl (fun (acc : GreedyState n) g ↦
            let x := ω ⟨r * q + g.1, by nlinarith [g.isLt]⟩
            let u := x.1.1
            let resp := dem G (qs[g.1]'(hqlen g))
            if u ∈ acc.L then
              match resp with
              | some v =>
                if v ∈ acc.R then ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
                else acc
              | none => acc
            else acc) ⟨st.M, st.L, st.R, st.R⟩
         (⟨stEnd.M, stEnd.L, stEnd.R, stEnd.R⟩ : GreedyState n)) =
        lowStateAt hq G ω ((r + 1) * q) (by nlinarith) := by
      simp_rw [hget_q]
      exact hfold_q
    simp only [Fin.getElem_fin]
    rw [hstep_eq]
    exact ih (r + 1) (by omega)

/-- `indepNbrGreedyLow` always outputs a valid matching on every graph. -/
theorem indepNbrGreedyLow_alwaysValid {n k q : ℕ} (hq : 1 ≤ q) (hqn : q < n) :
    (indepNbrGreedyLow (k := k) hq hqn).AlwaysValid := by
  rw [RandDemandAlg.alwaysValid_iff]
  intro ω G
  dsimp only [indepNbrGreedyLow]
  have h0 : lowStateAt hq G ω (0 * q) (by omega) = GreedyState.init n := by
    simp [lowStateAt]
  rw [← h0, lowDetAlgCore_eval_eq_lowStateAt hq G ω k 0 (Nat.zero_add k)]
  exact (lowStateAt_inv hq G ω (k * q) le_rfl).1

/-- The matching size `|M|` equals `runStepSum` for `indepNbrGreedyLow`. -/
theorem lowStepSum_eq_card {n k q : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (ω : LowTape n k q hq) :
    runStepSum (lowStepUpd hq G) (lowStepVal hq G) (GreedyState.init n) ω =
      ((lowStateAt hq G ω (k * q) le_rfl).M.card : ℝ) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ k * q) (st : GreedyState n),
      st = lowStateAt hq G ω (k * q - m) (by omega) →
      runStepSum
        (fun i : Fin m ↦ lowStepUpd hq G ⟨k * q - m + i.1, by have := i.isLt; omega⟩)
        (fun i : Fin m ↦ lowStepVal hq G ⟨k * q - m + i.1, by have := i.isLt; omega⟩)
        st (fun i : Fin m ↦ ω ⟨k * q - m + i.1, by have := i.isLt; omega⟩) + (st.M.card : ℝ) =
      ((lowStateAt hq G ω (k * q) le_rfl).M.card : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro hm st hst
      simp only [runStepSum_zero, zero_add, Nat.sub_zero] at hst ⊢
      rw [hst]
    | succ m ih =>
      intro hm st hst
      simp only [runStepSum_succ, Fin.val_zero, Nat.add_zero]
      set j := k * q - (m + 1)
      have hst_next :
          lowStepUpd hq G ⟨j, by omega⟩ st (ω ⟨j, by omega⟩) =
            lowStateAt hq G ω (k * q - m) (by omega) := by
        have : lowStateAt hq G ω (j + 1) (by omega) =
            lowStateAt hq G ω (k * q - m) (by omega) := by congr 1; omega
        rw [← this, hst]; rfl
      have hcard_step :
          lowStepVal hq G ⟨j, by omega⟩ st (ω ⟨j, by omega⟩) + (st.M.card : ℝ) =
            ((lowStepUpd hq G ⟨j, by omega⟩ st (ω ⟨j, by omega⟩)).M.card : ℝ) := by
        have hinv := lowStateAt_inv hq G ω j (by omega)
        rw [← hst] at hinv
        unfold lowStepVal lowStepUpd
        dsimp only
        set x := ω ⟨j, by omega⟩
        set u : Fin n := x.1.1
        by_cases huL : u ∈ st.L
        · cases hsn : sampleNbr G st.Rstart u x.2 with
          | none =>
            simp only [huL, reduceCtorEq, and_false, exists_false, ↓reduceIte, zero_add]
            split_ifs <;> rfl
          | some v =>
            by_cases hvR : v ∈ st.R
            · have hyes : ∃ w ∈ st.R, some v = some w := ⟨v, hvR, rfl⟩
              have hnotmem : (u, v) ∉ st.M := by
                intro hmem
                have huM : u ∈ st.M.image Prod.fst := Finset.mem_image.mpr ⟨(u, v), hmem, rfl⟩
                rw [hinv.2.1, Finset.mem_sdiff] at huL
                exact huL.2 huM
              have hcard : (insert (u, v) st.M).card = st.M.card + 1 :=
                Finset.card_insert_of_notMem hnotmem
              simp only [huL, hvR, hyes, and_self, ↓reduceIte]
              split_ifs <;> simp only [hcard, Nat.cast_add, Nat.cast_one, add_comm]
            · have hnot : ¬ ∃ w ∈ st.R, some v = some w := by
                rintro ⟨w, hwR, hsw⟩
                exact hvR ((Option.some.inj hsw) ▸ hwR)
              simp only [huL, hvR, hnot, and_false, ↓reduceIte, zero_add]
              split_ifs <;> rfl
        · simp only [huL, false_and, ↓reduceIte, zero_add]
          split_ifs <;> rfl
      have htail := ih (by omega) (lowStepUpd hq G ⟨j, by omega⟩ st (ω ⟨j, by omega⟩)) hst_next
      have hshift :
          runStepSum
            (fun i : Fin m ↦ lowStepUpd hq G ⟨j + i.succ.1, by have := i.isLt; omega⟩)
            (fun i : Fin m ↦ lowStepVal hq G ⟨j + i.succ.1, by have := i.isLt; omega⟩)
            (lowStepUpd hq G ⟨j, by omega⟩ st (ω ⟨j, by omega⟩))
            (fun i : Fin m ↦ ω ⟨j + i.succ.1, by have := i.isLt; omega⟩) =
          runStepSum
            (fun i : Fin m ↦ lowStepUpd hq G ⟨k * q - m + i.1, by have := i.isLt; omega⟩)
            (fun i : Fin m ↦ lowStepVal hq G ⟨k * q - m + i.1, by have := i.isLt; omega⟩)
            (lowStepUpd hq G ⟨j, by omega⟩ st (ω ⟨j, by omega⟩))
            (fun i : Fin m ↦ ω ⟨k * q - m + i.1, by have := i.isLt; omega⟩) := by
        have hidx : ∀ i : Fin m, (⟨j + i.succ.1, by have := i.isLt; omega⟩ : Fin (k * q)) =
            ⟨k * q - m + i.1, by have := i.isLt; omega⟩ := fun i ↦ Fin.ext (by simp; omega)
        have hcast_eq : ∀ (m' : ℕ) (f₁ f₂ : Fin m' → Fin (k * q)),
            (∀ i, f₁ i = f₂ i) →
            ∀ s₀,
              runStepSum (fun i ↦ lowStepUpd hq G (f₁ i)) (fun i ↦ lowStepVal hq G (f₁ i))
                s₀ (fun i ↦ ω (f₁ i)) =
              runStepSum (fun i ↦ lowStepUpd hq G (f₂ i)) (fun i ↦ lowStepVal hq G (f₂ i))
                s₀ (fun i ↦ ω (f₂ i)) := by
          intro m' f₁ f₂ hf
          have : f₁ = f₂ := funext hf
          subst this; intro _; rfl
        exact hcast_eq m (fun i ↦ ⟨j + i.succ.1, by have := i.isLt; omega⟩)
          (fun i ↦ ⟨k * q - m + i.1, by have := i.isLt; omega⟩) hidx _
      rw [hshift]
      linarith
  have h := hgen (k * q) le_rfl (GreedyState.init n) (by simp [lowStateAt])
  have h0 : (GreedyState.init n).M.card = 0 := by simp
  have hidx0 : ∀ i : Fin (k * q),
      (⟨k * q - k * q + i.1, by have := i.isLt; omega⟩ : Fin (k * q)) = i :=
    fun i ↦ Fin.ext (by simp)
  have hcast_eq : ∀ (f₁ f₂ : Fin (k * q) → Fin (k * q)),
      (∀ i, f₁ i = f₂ i) →
      runStepSum (fun i ↦ lowStepUpd hq G (f₁ i)) (fun i ↦ lowStepVal hq G (f₁ i))
        (GreedyState.init n) (fun i ↦ ω (f₁ i)) =
      runStepSum (fun i ↦ lowStepUpd hq G (f₂ i)) (fun i ↦ lowStepVal hq G (f₂ i))
        (GreedyState.init n) (fun i ↦ ω (f₂ i)) := by
    intro f₁ f₂ hf; have : f₁ = f₂ := funext hf; subst this; rfl
  rw [hcast_eq _ id hidx0] at h
  simp only [id, h0, Nat.cast_zero, add_zero] at h
  exact h

/-- Explicit sum representation of the compensator `A = runStepComp` for `indepNbrGreedyLow`. -/
theorem lowStepComp_eq_sum {n k q : ℕ} (hq : 1 ≤ q) (hqn : q < n) (G : BipartiteGraph n)
    (ω : LowTape n k q hq) :
    let p := fun j : Fin (k * q) ↦
      @uniformOfFintype (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩ × Equiv.Perm (Fin n)) _
        ⟨(⟨⟨j.1 % q, lt_trans (Nat.mod_lt j.1 hq) hqn⟩, Nat.mod_eq_of_lt (Nat.mod_lt j.1 hq)⟩,
          Equiv.refl _)⟩
    runStepComp p (lowStepUpd hq G) (lowStepVal hq G) (GreedyState.init n) ω =
      ∑ j : Fin (k * q), pmfExpect (p j) (lowStepVal hq G j (lowStateAt hq G ω j.1 j.isLt.le)) := by
  let p := fun j : Fin (k * q) ↦
    @uniformOfFintype (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩ × Equiv.Perm (Fin n)) _
      ⟨(⟨⟨j.1 % q, lt_trans (Nat.mod_lt j.1 hq) hqn⟩, Nat.mod_eq_of_lt (Nat.mod_lt j.1 hq)⟩,
        Equiv.refl _)⟩
  have hgen : ∀ (m : ℕ) (hm : m ≤ k * q) (st : GreedyState n),
      st = lowStateAt hq G ω (k * q - m) (by omega) →
      runStepComp
        (fun i : Fin m ↦ p ⟨k * q - m + i.1, by have := i.isLt; omega⟩)
        (fun i : Fin m ↦ lowStepUpd hq G ⟨k * q - m + i.1, by have := i.isLt; omega⟩)
        (fun i : Fin m ↦ lowStepVal hq G ⟨k * q - m + i.1, by have := i.isLt; omega⟩)
        st (fun i : Fin m ↦ ω ⟨k * q - m + i.1, by have := i.isLt; omega⟩) =
      ∑ i : Fin m,
        pmfExpect (p ⟨k * q - m + i.1, by have := i.isLt; omega⟩)
          (lowStepVal hq G ⟨k * q - m + i.1, by have := i.isLt; omega⟩
            (lowStateAt hq G ω (k * q - m + i.1) (by have := i.isLt; omega))) := by
    intro m
    induction m with
    | zero => intro hm st _; simp
    | succ m ih =>
      intro hm st hst
      simp only [runStepComp_succ, Fin.sum_univ_succ, Fin.val_zero, Nat.add_zero]
      set j := k * q - (m + 1)
      have hst_next :
          lowStepUpd hq G ⟨j, by omega⟩ st (ω ⟨j, by omega⟩) =
            lowStateAt hq G ω (k * q - m) (by omega) := by
        have : lowStateAt hq G ω (j + 1) (by omega) =
            lowStateAt hq G ω (k * q - m) (by omega) := by congr 1; omega
        rw [← this, hst]; rfl
      have hidx : ∀ i : Fin m, (⟨j + i.succ.1, by have := i.isLt; omega⟩ : Fin (k * q)) =
          ⟨k * q - m + i.1, by have := i.isLt; omega⟩ := fun i ↦ Fin.ext (by simp; omega)
      have hcast_eq : ∀ (f₁ f₂ : Fin m → Fin (k * q)),
          (∀ i, f₁ i = f₂ i) →
          ∀ s₀,
            runStepComp (fun i ↦ p (f₁ i)) (fun i ↦ lowStepUpd hq G (f₁ i))
              (fun i ↦ lowStepVal hq G (f₁ i)) s₀ (fun i ↦ ω (f₁ i)) =
            runStepComp (fun i ↦ p (f₂ i)) (fun i ↦ lowStepUpd hq G (f₂ i))
              (fun i ↦ lowStepVal hq G (f₂ i)) s₀ (fun i ↦ ω (f₂ i)) := by
        intro f₁ f₂ hf; have : f₁ = f₂ := funext hf; subst this; intro _; rfl
      rw [hst]
      congr 1
      rw [hcast_eq _ _ hidx]
      rw [ih (by omega) _ (hst ▸ hst_next)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq_f : ∀ (a b : Fin (k * q)), a = b →
          pmfExpect (p a) (lowStepVal hq G a (lowStateAt hq G ω a.1 a.isLt.le)) =
          pmfExpect (p b) (lowStepVal hq G b (lowStateAt hq G ω b.1 b.isLt.le)) := by
        rintro a _ rfl; rfl
      exact (heq_f ⟨j + i.succ.1, by have := i.isLt; omega⟩
        ⟨k * q - m + i.1, by have := i.isLt; omega⟩ (hidx i)).symm
  have h := hgen (k * q) le_rfl (GreedyState.init n) (by simp [lowStateAt])
  have hidx0 :
      ∀ i : Fin (k * q), (⟨k * q - k * q + i.1, by have := i.isLt; omega⟩ : Fin (k * q)) = i :=
    fun i ↦ Fin.ext (by simp)
  have hcast_eq : ∀ (f₁ f₂ : Fin (k * q) → Fin (k * q)),
      (∀ i, f₁ i = f₂ i) →
      runStepComp (fun i ↦ p (f₁ i)) (fun i ↦ lowStepUpd hq G (f₁ i))
        (fun i ↦ lowStepVal hq G (f₁ i)) (GreedyState.init n) (fun i ↦ ω (f₁ i)) =
      runStepComp (fun i ↦ p (f₂ i)) (fun i ↦ lowStepUpd hq G (f₂ i))
        (fun i ↦ lowStepVal hq G (f₂ i)) (GreedyState.init n) (fun i ↦ ω (f₂ i)) := by
    intro f₁ f₂ hf; have : f₁ = f₂ := funext hf; subst this; rfl
  rw [hcast_eq _ id hidx0] at h
  simp only [id] at h
  dsimp only
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq_f : ∀ (a b : Fin (k * q)), a = b →
      pmfExpect (p a) (lowStepVal hq G a (lowStateAt hq G ω a.1 a.isLt.le)) =
      pmfExpect (p b) (lowStepVal hq G b (lowStateAt hq G ω b.1 b.isLt.le)) := by
    rintro a _ rfl; rfl
  exact heq_f ⟨k * q - k * q + i.1, by have := i.isLt; omega⟩ i (hidx0 i)

/-- Monotonicity of `R` along `lowStateAt`. -/
theorem lowStateAt_R_anti {n k q : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (ω : LowTape n k q hq) :
    ∀ {j₁ j₂ : ℕ} (h₁ : j₁ ≤ k * q) (h₂ : j₂ ≤ k * q), j₁ ≤ j₂ →
      (lowStateAt hq G ω j₂ h₂).R ⊆ (lowStateAt hq G ω j₁ h₁).R := by
  intro j₁ j₂ h₁ h₂ hle
  induction hle with
  | refl => exact Finset.Subset.rfl
  | @step m hm ih =>
    refine Finset.Subset.trans ?_ (ih (by omega))
    dsimp only [lowStateAt, lowStepUpd]
    split_ifs <;> try exact Finset.Subset.rfl
    all_goals
      cases sampleNbr _ _ _ _ with
      | none => exact Finset.Subset.rfl
      | some v => dsimp only; split_ifs <;> [exact Finset.erase_subset v _; exact Finset.Subset.rfl]

/-- Monotonicity of `L` along `lowStateAt`. -/
theorem lowStateAt_L_anti {n k q : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (ω : LowTape n k q hq) :
    ∀ {j₁ j₂ : ℕ} (h₁ : j₁ ≤ k * q) (h₂ : j₂ ≤ k * q), j₁ ≤ j₂ →
      (lowStateAt hq G ω j₂ h₂).L ⊆ (lowStateAt hq G ω j₁ h₁).L := by
  intro j₁ j₂ h₁ h₂ hle
  induction hle with
  | refl => exact Finset.Subset.rfl
  | @step m hm ih =>
    refine Finset.Subset.trans ?_ (ih (by omega))
    dsimp only [lowStateAt, lowStepUpd]
    split_ifs <;> try exact Finset.Subset.rfl
    all_goals
      cases sampleNbr _ _ _ _ with
      | none => exact Finset.Subset.rfl
      | some v => dsimp only; split_ifs <;> [exact Finset.erase_subset _ _; exact Finset.Subset.rfl]

/-- `Rstart` at step `r * q + g` equals `R` at the start of round `r`. -/
theorem lowStateAt_Rstart_eq {n k q : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (ω : LowTape n k q hq) (r : Fin k) (g : Fin q) :
    (lowStateAt hq G ω (r.1 * q + g.1) (by nlinarith [r.isLt, g.isLt])).Rstart =
      (lowStateAt hq G ω (r.1 * q) (by nlinarith [r.isLt])).R := by
  obtain ⟨gval, hglt⟩ := g
  induction gval with
  | zero =>
    exact (lowStateAt_inv hq G ω (r.1 * q) (by nlinarith [r.isLt])).2.2.2.2 (Nat.mul_mod_left r.1 q)
  | succ m ihm =>
    have hprev := ihm (by omega)
    change (lowStateAt hq G ω ((r.1 * q + m) + 1) (by nlinarith [r.isLt])).Rstart = _
    dsimp only [lowStateAt, lowStepUpd]
    have hne : ¬ ((r.1 * q + m) % q + 1 = q) := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hne, ↓reduceIte]
    split_ifs
    · cases sampleNbr _ _ _ _ with
      | none => exact hprev
      | some v => dsimp only; split_ifs <;> exact hprev
    · exact hprev

/-- Size of a balanced group `LowGroup n q g` is at most `2 n / q` when `1 ≤ q < n`. -/
theorem card_lowGroup_le {n q : ℕ} (hq : 1 ≤ q) (hqn : q < n) (g : Fin q) :
    (Fintype.card (LowGroup n q g) : ℝ) ≤ 2 * (n : ℝ) / (q : ℝ) := by
  have hnat : Fintype.card (LowGroup n q g) ≤ (n - 1) / q + 1 := by
    have hcard : (Finset.univ : Finset (LowGroup n q g)).card ≤
        (Finset.range ((n - 1) / q + 1)).card := by
      refine Finset.card_le_card_of_injOn (fun x : LowGroup n q g ↦ x.1.val / q) ?_ ?_
      · intro x _
        simp only [Finset.mem_coe, Finset.mem_range]
        have : x.1.val / q ≤ (n - 1) / q := Nat.div_le_div_right (by omega)
        omega
      · intro x₁ _ x₂ _ heq
        dsimp only at heq
        apply Subtype.ext; apply Fin.ext
        have h1 := Nat.div_add_mod x₁.1.val q
        have h2 := Nat.div_add_mod x₂.1.val q
        rw [heq, x₁.2] at h1
        rw [x₂.2] at h2
        omega
    simpa [Finset.card_range] using hcard
  have hmul : ((n - 1) / q + 1) * q ≤ 2 * n := by
    have hdiv : (n - 1) / q * q ≤ n - 1 := Nat.div_mul_le_self _ _
    rw [add_mul, one_mul]
    omega
  have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  rw [le_div_iff₀ hqpos]
  have h1 : Fintype.card (LowGroup n q g) * q ≤ 2 * n :=
    (Nat.mul_le_mul_right q hnat).trans hmul
  exact_mod_cast h1

/-- Per-vertex availability sum lower bound for `indepNbrGreedyLow`. -/
private theorem lowStepComp_vertex_lb {n k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q)
    (G : BipartiteGraph n) (ω : LowTape n k q hq) (u v : Fin n) (huv : G (u, v) = true)
    (hu_fin : u ∈ (lowStateAt hq G ω (k * q) le_rfl).L)
    (hv_fin : v ∈ (lowStateAt hq G ω (k * q) le_rfl).R) :
    let X : ℝ := ((lowStateAt hq G ω (k * q) le_rfl).M.card : ℝ)
    (k : ℝ) / (X + 1) ^ ((1 : ℝ) / k) ≤
      ∑ r : Fin k,
        (let g : Fin q := ⟨u.1 % q, Nat.mod_lt u.1 hq⟩
         let st := lowStateAt hq G ω (r.1 * q + g.1) (by nlinarith [r.isLt, g.isLt])
         if u ∈ st.L ∧ (leftNeighborsIn G st.Rstart u).Nonempty then
           (leftDegIn G st.R u : ℝ) / (leftDegIn G st.Rstart u : ℝ) else 0) := by
  set stFin := lowStateAt hq G ω (k * q) le_rfl
  set X : ℝ := (stFin.M.card : ℝ)
  let g : Fin q := ⟨u.1 % q, Nat.mod_lt u.1 hq⟩
  set d : ℕ → ℕ := fun r ↦
    if hr : r ≤ k then leftDegIn G (lowStateAt hq G ω (r * q) (by nlinarith)).R u else 0
  have hd_pos : ∀ r : ℕ, r ≤ k → 1 ≤ d r := by
    intro r hr
    simp only [d, hr, ↓reduceDIte, leftDegIn_eq_card]
    have hvR : v ∈ (lowStateAt hq G ω (r * q) (by nlinarith)).R :=
      lowStateAt_R_anti hq G ω (by nlinarith) le_rfl (by nlinarith) hv_fin
    exact Finset.card_pos.mpr ⟨v, mem_leftNeighborsIn.mpr ⟨hvR, huv⟩⟩
  set f : Fin k → ℝ := fun r ↦
    (leftDegIn G (lowStateAt hq G ω (r.1 * q + g.1) (by nlinarith [r.isLt, g.isLt])).R u : ℝ) /
      (d r.1 : ℝ)
  have hf_ratio : ∀ r : Fin k, (d (r.1 + 1) : ℝ) / (d r.1 : ℝ) ≤ f r := by
    intro r
    have hr1k : r.1 + 1 ≤ k := r.isLt
    have hRsub : (lowStateAt hq G ω ((r.1 + 1) * q) (by nlinarith)).R ⊆
        (lowStateAt hq G ω (r.1 * q + g.1) (by nlinarith [r.isLt, g.isLt])).R :=
      lowStateAt_R_anti hq G ω (by nlinarith [r.isLt, g.isLt]) (by nlinarith)
        (by nlinarith [g.isLt])
    have hle_deg : d (r.1 + 1) ≤
        leftDegIn G (lowStateAt hq G ω (r.1 * q + g.1) (by nlinarith [r.isLt, g.isLt])).R u := by
      simp only [d, hr1k, ↓reduceDIte]
      exact leftDegIn_mono hRsub u
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle_deg) (Nat.cast_nonneg _)
  have hprod_ge : (1 : ℝ) / (X + 1) ≤ ∏ r : Fin k, f r := by
    have htel : (d k : ℝ) / (d 0 : ℝ) = ∏ r : Fin k, (d (r.1 + 1) : ℝ) / (d r.1 : ℝ) := by
      have hind : ∀ (m : ℕ) (hm : m ≤ k),
          (d m : ℝ) / (d 0 : ℝ) = ∏ r : Fin m, (d (r.1 + 1) : ℝ) / (d r.1 : ℝ) := by
        intro m
        induction m with
        | zero =>
          intro _
          have hd0 : (d 0 : ℝ) ≠ 0 := by
            have := hd_pos 0 (Nat.zero_le k); positivity
          simp [div_self hd0]
        | succ m ihm =>
          intro hm
          rw [Fin.prod_univ_castSucc]
          simp only [Fin.val_castSucc, Fin.val_last]
          rw [← ihm (by omega)]
          have hdm : (d m : ℝ) ≠ 0 := by
            have := hd_pos m (by omega); positivity
          field_simp
      exact hind k le_rfl
    have hdiff_le : d 0 ≤ d k + stFin.M.card := by
      simp only [d, Nat.zero_le, le_refl, ↓reduceDIte, Nat.zero_mul, leftDegIn_eq_card]
      have hRk := (lowStateAt_inv hq G ω (k * q) le_rfl).2.2.1
      have hsub : leftNeighborsIn G (lowStateAt hq G ω 0 (by omega)).R u ⊆
          leftNeighborsIn G stFin.R u ∪ stFin.M.image Prod.snd := by
        intro w hw
        rw [Finset.mem_union]
        by_cases hwR : w ∈ stFin.R
        · exact Or.inl (mem_leftNeighborsIn.mpr ⟨hwR, (mem_leftNeighborsIn.mp hw).2⟩)
        · right
          rw [hRk, Finset.mem_sdiff] at hwR; push Not at hwR
          exact hwR (Finset.mem_univ w)
      calc
        (leftNeighborsIn G (lowStateAt hq G ω 0 (by omega)).R u).card
            ≤ (leftNeighborsIn G stFin.R u ∪ stFin.M.image Prod.snd).card :=
          Finset.card_le_card hsub
        _ ≤ (leftNeighborsIn G stFin.R u).card + (stFin.M.image Prod.snd).card :=
          Finset.card_union_le _ _
        _ ≤ (leftNeighborsIn G stFin.R u).card + stFin.M.card :=
          Nat.add_le_add_left Finset.card_image_le _
    have hdk_pos : (1 : ℝ) ≤ (d k : ℝ) := by exact_mod_cast hd_pos k le_rfl
    have hd0_pos : (0 : ℝ) < (d 0 : ℝ) := by exact_mod_cast hd_pos 0 (Nat.zero_le k)
    have hX0 : (0 : ℝ) ≤ X := by dsimp only [X]; positivity
    have hX1_pos : (0 : ℝ) < X + 1 := by linarith
    have hratio : (1 : ℝ) / (X + 1) ≤ (d k : ℝ) / (d 0 : ℝ) := by
      rw [div_le_div_iff₀ hX1_pos hd0_pos]
      have hdiff_r : (d 0 : ℝ) ≤ (d k : ℝ) + X := by dsimp only [X]; exact_mod_cast hdiff_le
      nlinarith
    exact (hratio.trans_eq htel).trans
      (Finset.prod_le_prod₀ (fun r _ ↦ by positivity) (fun r _ ↦ hf_ratio r))
  have hsum_f := sum_availability_ge hk (Nat.cast_nonneg _) f (fun r ↦ by positivity) hprod_ge
  refine hsum_f.trans (le_of_eq (Finset.sum_congr rfl fun r _ ↦ ?_))
  have huL : u ∈ (lowStateAt hq G ω (r.1 * q + g.1) (by nlinarith [r.isLt, g.isLt])).L :=
    lowStateAt_L_anti hq G ω (by nlinarith [r.isLt, g.isLt]) le_rfl
      (by nlinarith [r.isLt, g.isLt]) hu_fin
  have hRs := lowStateAt_Rstart_eq hq G ω r g
  have hne : (leftNeighborsIn G
      (lowStateAt hq G ω (r.1 * q + g.1) (by nlinarith [r.isLt, g.isLt])).Rstart u).Nonempty := by
    rw [hRs]
    have hvR : v ∈ (lowStateAt hq G ω (r.1 * q) (by nlinarith [r.isLt])).R :=
      lowStateAt_R_anti hq G ω (by nlinarith [r.isLt]) le_rfl (by nlinarith [r.isLt]) hv_fin
    exact ⟨v, mem_leftNeighborsIn.mpr ⟨hvR, huv⟩⟩
  dsimp only [g] at huL hne hRs ⊢
  rw [hRs] at hne ⊢
  simp only [huL, hne, and_self, ↓reduceIte]
  dsimp only [f, d]
  simp only [r.isLt.le, ↓reduceDIte]
  rfl

/-- **Lemma `ub:lem:progress`** (`k-round-ub.tex:219`), low-budget case (`1 ≤ q < n`):
`A ≥ (k (q / n) (μ - 2 X)_+) / (2 (X + 1)^{1/k})`. -/
theorem indep_nbr_progress_low {n k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) (hqn : q < n)
    (G : BipartiteGraph n) (ω : LowTape n k q hq) :
    let X : ℝ := ((lowStateAt hq G ω (k * q) le_rfl).M.card : ℝ)
    let p := fun j : Fin (k * q) ↦
      @uniformOfFintype (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩ × Equiv.Perm (Fin n)) _
        ⟨(⟨⟨j.1 % q, lt_trans (Nat.mod_lt j.1 hq) hqn⟩, Nat.mod_eq_of_lt (Nat.mod_lt j.1 hq)⟩,
          Equiv.refl _)⟩
    let A : ℝ := runStepComp p (lowStepUpd hq G) (lowStepVal hq G) (GreedyState.init n) ω
    (k : ℝ) * ((q : ℝ) / (n : ℝ)) * max ((maxMatchingSize G : ℝ) - 2 * X) 0 /
        (2 * (X + 1) ^ ((1 : ℝ) / k)) ≤ A := by
  classical
  set stFin := lowStateAt hq G ω (k * q) le_rfl
  set X : ℝ := (stFin.M.card : ℝ)
  let p := fun j : Fin (k * q) ↦
    @uniformOfFintype (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩ × Equiv.Perm (Fin n)) _
      ⟨(⟨⟨j.1 % q, lt_trans (Nat.mod_lt j.1 hq) hqn⟩, Nat.mod_eq_of_lt (Nat.mod_lt j.1 hq)⟩,
        Equiv.refl _)⟩
  set A : ℝ := runStepComp p (lowStepUpd hq G) (lowStepVal hq G) (GreedyState.init n) ω
  -- Bound each step's conditional probability from below by `(q / (2 n)) * ∑_{u ∈ B_g} f_{r,u}`.
  have hstep_lb : ∀ (r : Fin k) (g : Fin q),
      let j : Fin (k * q) := ⟨r.1 * q + g.1, by nlinarith [r.isLt, g.isLt]⟩
      let st := lowStateAt hq G ω j.1 j.isLt.le
      ((q : ℝ) / (2 * (n : ℝ))) *
          ∑ u : LowGroup n q g,
            (if u.1 ∈ st.L ∧ (leftNeighborsIn G st.Rstart u.1).Nonempty then
              (leftDegIn G st.R u.1 : ℝ) / (leftDegIn G st.Rstart u.1 : ℝ) else 0) ≤
        pmfExpect (p j) (lowStepVal hq G j st) := by
    intro r g
    set j : Fin (k * q) := ⟨r.1 * q + g.1, by nlinarith [r.isLt, g.isLt]⟩
    set st := lowStateAt hq G ω j.1 j.isLt.le
    have hmod : (⟨j.1 % q, Nat.mod_lt j.1 hq⟩ : Fin q) = g := by
      ext; simp [j, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt g.isLt]
    have hRsub := (lowStateAt_inv hq G ω j.1 j.isLt.le).2.2.2.1
    -- Compute `pmfExpect (p j) (lowStepVal hq G j st)` directly via `pmfExpect_uniform`.
    have hexp : pmfExpect (p j) (lowStepVal hq G j st) =
        (∑ u : LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩,
          if u.1 ∈ st.L ∧ (leftNeighborsIn G st.Rstart u.1).Nonempty then
            (leftDegIn G st.R u.1 : ℝ) / (leftDegIn G st.Rstart u.1 : ℝ) else 0) /
        (Fintype.card (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩) : ℝ) := by
      dsimp only [p]
      have : Nonempty (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩) := nonempty_lowGroup hqn _
      rw [pmfExpect_uniform, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul,
        mul_comm (Fintype.card (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩) : ℝ),
        ← div_div, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun u _ ↦ ?_
      by_cases hu : u.1 ∈ st.L ∧ (leftNeighborsIn G st.Rstart u.1).Nonempty
      · simp only [hu]
        have hprob := prob_sampleNbr_mem G st.Rstart st.R u.1 hu.2
        have hinter : leftNeighborsIn G st.Rstart u.1 ∩ st.R = leftNeighborsIn G st.R u.1 := by
          ext v
          simp only [Finset.mem_inter, mem_leftNeighborsIn]
          exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hRsub h.1, h.2⟩, h.1⟩⟩
        rw [hinter, ← leftDegIn_eq_card] at hprob
        rw [← hprob, pmfProb_uniform]
        congr 1
        unfold lowStepVal
        simp only [hu.1, true_and, Set.mem_ofPred_eq, Finset.sum_boole]
      · simp only [hu]
        have hzero : ∀ π : Equiv.Perm (Fin n), lowStepVal hq G j st (u, π) = 0 := by
          intro π
          unfold lowStepVal
          dsimp only
          split_ifs with hcond
          · exfalso
            obtain ⟨huL, v, hvR, hsn⟩ := hcond
            exact hu ⟨huL, ⟨v, ((sampleNbr_eq_some_iff G st.Rstart u.1 v π).mp hsn).1⟩⟩
          · rfl
        simp [hzero]
    dsimp only
    rw [hexp]
    have hsubst : ∀ (g' : Fin q), g' = g →
        ((q : ℝ) / (2 * (n : ℝ))) *
          ∑ u : LowGroup n q g,
            (if u.1 ∈ st.L ∧ (leftNeighborsIn G st.Rstart u.1).Nonempty then
              (leftDegIn G st.R u.1 : ℝ) / (leftDegIn G st.Rstart u.1 : ℝ) else 0) ≤
        (∑ u : LowGroup n q g',
          if u.1 ∈ st.L ∧ (leftNeighborsIn G st.Rstart u.1).Nonempty then
            (leftDegIn G st.R u.1 : ℝ) / (leftDegIn G st.Rstart u.1 : ℝ) else 0) /
        (Fintype.card (LowGroup n q g') : ℝ) := by
      intro g' hgg'
      subst hgg'
      have hcard_le := card_lowGroup_le hq hqn g'
      have hcard_pos : (0 : ℝ) < (Fintype.card (LowGroup n q g') : ℝ) := by
        have := nonempty_lowGroup hqn g'
        exact_mod_cast Fintype.card_pos (α := LowGroup n q g')
      have hsum_nn : 0 ≤ ∑ u : LowGroup n q g',
          if u.1 ∈ st.L ∧ (leftNeighborsIn G st.Rstart u.1).Nonempty then
            (leftDegIn G st.R u.1 : ℝ) / (leftDegIn G st.Rstart u.1 : ℝ) else 0 :=
        Finset.sum_nonneg fun u _ ↦ by split_ifs <;> positivity
      have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
      have hnpos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_trans hq hqn)
      have hinv : (q : ℝ) / (2 * (n : ℝ)) ≤ 1 / (Fintype.card (LowGroup n q g') : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hcard_pos, one_mul]
        rw [le_div_iff₀ hqpos] at hcard_le
        linarith
      calc
        ((q : ℝ) / (2 * (n : ℝ))) * ∑ u : LowGroup n q g', _
            ≤ (1 / (Fintype.card (LowGroup n q g') : ℝ)) * ∑ u : LowGroup n q g', _ :=
          mul_le_mul_of_nonneg_right hinv hsum_nn
        _ = (∑ u : LowGroup n q g', _) / (Fintype.card (LowGroup n q g') : ℝ) := by ring
    exact hsubst _ hmod
  -- Sum over `r : Fin k` and `g : Fin q`, reindexing over `u : Fin n`.
  have hA_ge_sum : ((q : ℝ) / (2 * (n : ℝ))) *
      ∑ u : Fin n, ∑ r : Fin k,
        (let g : Fin q := ⟨u.1 % q, Nat.mod_lt u.1 hq⟩
         let st := lowStateAt hq G ω (r.1 * q + g.1) (by nlinarith [r.isLt, g.isLt])
         if u ∈ st.L ∧ (leftNeighborsIn G st.Rstart u).Nonempty then
           (leftDegIn G st.R u : ℝ) / (leftDegIn G st.Rstart u : ℝ) else 0) ≤ A := by
    dsimp only [A]
    rw [lowStepComp_eq_sum hq hqn G ω]
    let e : Fin k × Fin q ≃ Fin (k * q) :=
      { toFun := fun x ↦ ⟨x.1.1 * q + x.2.1, by nlinarith [x.1.isLt, x.2.isLt]⟩
        invFun := fun j ↦ (⟨j.1 / q, Nat.div_lt_of_lt_mul (by nlinarith [j.isLt])⟩,
          ⟨j.1 % q, Nat.mod_lt j.1 hq⟩)
        left_inv := fun ⟨r, g⟩ ↦ by
          ext
          · dsimp only
            rw [mul_comm r.1 q, Nat.mul_add_div (by omega : 0 < q), Nat.div_eq_of_lt g.isLt]; omega
          · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt g.isLt]
        right_inv := fun j ↦ by
          ext; dsimp only; rw [mul_comm]; exact Nat.div_add_mod j.1 q }
    rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
    have hsum1 : ∑ r : Fin k, ∑ g : Fin q,
        ((q : ℝ) / (2 * (n : ℝ))) *
          ∑ u : LowGroup n q g,
            (let st := lowStateAt hq G ω (r.1 * q + g.1) (by nlinarith [r.isLt, g.isLt])
             if u.1 ∈ st.L ∧ (leftNeighborsIn G st.Rstart u.1).Nonempty then
               (leftDegIn G st.R u.1 : ℝ) / (leftDegIn G st.Rstart u.1 : ℝ) else 0) ≤
        ∑ r : Fin k, ∑ g : Fin q,
          pmfExpect (p (e (r, g)))
            (lowStepVal hq G (e (r, g)) (lowStateAt hq G ω (e (r, g)).1 (e (r, g)).isLt.le)) :=
      Finset.sum_le_sum fun r _ ↦ Finset.sum_le_sum fun g _ ↦ hstep_lb r g
    refine le_trans ?_ hsum1
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine le_of_eq (Finset.sum_congr rfl fun r _ ↦ ?_)
    rw [← Finset.mul_sum]
    congr 1
    let eu : (Σ g : Fin q, LowGroup n q g) ≃ Fin n :=
      { toFun := fun s ↦ s.2.1
        invFun := fun u ↦ ⟨⟨u.1 % q, Nat.mod_lt u.1 hq⟩, ⟨u, rfl⟩⟩
        left_inv := fun ⟨g, ⟨u, hu⟩⟩ ↦ by
          cases g with | mk gv hgv =>
            dsimp only at hu ⊢
            subst hu
            rfl
        right_inv := fun u ↦ rfl }
    let F : Fin n → ℝ := fun u ↦
      let st := lowStateAt hq G ω (r.1 * q + u.1 % q)
        (by have := Nat.mod_lt u.1 hq; nlinarith [r.isLt])
      if u ∈ st.L ∧ (leftNeighborsIn G st.Rstart u).Nonempty then
        (leftDegIn G st.R u : ℝ) / (leftDegIn G st.Rstart u : ℝ) else 0
    have hlhs : (∑ u : Fin n, F u) =
        ∑ g : Fin q, ∑ u : LowGroup n q g, F u.1 := by
      have h1 : (∑ s : Σ g : Fin q, LowGroup n q g, F (eu s)) = ∑ u : Fin n, F u :=
        Equiv.sum_comp eu F
      rw [← h1, Fintype.sum_sigma]
      rfl
    refine hlhs.trans (Finset.sum_congr rfl fun g _ ↦ Finset.sum_congr rfl fun u _ ↦ ?_)
    dsimp only [F]
    have hu_eq : u.1.1 % q = g.1 := u.2
    have hst_eq :
        lowStateAt hq G ω (r.1 * q + u.1.1 % q)
          (by have := Nat.mod_lt u.1.1 hq; nlinarith [r.isLt]) =
        lowStateAt hq G ω (r.1 * q + g.1) (by nlinarith [r.isLt, g.isLt]) := by
      congr 1; omega
    rw [hst_eq]
  -- Now lower-bound each surviving optimum edge's contribution by `k / (X + 1)^{1/k}`.
  obtain ⟨Mstar, hMstar, hMstar_card⟩ := exists_isMaxMatching G
  have hinvFin := lowStateAt_inv hq G ω (k * q) le_rfl
  let surv := Mstar.filter fun e ↦ e.1 ∉ stFin.M.image Prod.fst ∧ e.2 ∉ stFin.M.image Prod.snd
  let Ustar := surv.image Prod.fst
  have hUstar_card : Ustar.card = surv.card := by
    refine Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq ↦ ?_
    simp only [Finset.mem_coe, surv, Finset.mem_filter] at h₁ h₂
    exact Prod.ext heq (hMstar.1.2.1 e₁.1 e₁.2 e₂.2 h₁.1 (heq ▸ h₂.1))
  have hUstar_ge : max ((maxMatchingSize G : ℝ) - 2 * X) 0 ≤ (Ustar.card : ℝ) := by
    rw [hUstar_card]
    have hsurv := card_surviving_opt_edges hinvFin.1 hMstar.1
    rw [hMstar_card] at hsurv
    have hsurv_r : (maxMatchingSize G : ℝ) ≤ (surv.card : ℝ) + 2 * X := by
      dsimp only [X]; exact_mod_cast hsurv
    exact max_le (by linarith) (Nat.cast_nonneg _)
  have hu_contrib : ∀ u ∈ Ustar,
      (k : ℝ) / (X + 1) ^ ((1 : ℝ) / k) ≤
        ∑ r : Fin k,
          (let g : Fin q := ⟨u.1 % q, Nat.mod_lt u.1 hq⟩
           let st := lowStateAt hq G ω (r.1 * q + g.1) (by nlinarith [r.isLt, g.isLt])
           if u ∈ st.L ∧ (leftNeighborsIn G st.Rstart u).Nonempty then
             (leftDegIn G st.R u : ℝ) / (leftDegIn G st.Rstart u : ℝ) else 0) := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
    simp only [surv, Finset.mem_filter] at he
    have hu_fin : e.1 ∈ stFin.L := by
      rw [hinvFin.2.1, Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, he.2.1⟩
    have hv_fin : e.2 ∈ stFin.R := by
      rw [hinvFin.2.2.1, Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, he.2.2⟩
    exact lowStepComp_vertex_lb hk hq G ω e.1 e.2 (hMstar.1.1 e he.1) hu_fin hv_fin
  have hsum_all : (Ustar.card : ℝ) * ((k : ℝ) / (X + 1) ^ ((1 : ℝ) / k)) ≤
      ∑ u : Fin n, ∑ r : Fin k,
        (let g : Fin q := ⟨u.1 % q, Nat.mod_lt u.1 hq⟩
         let st := lowStateAt hq G ω (r.1 * q + g.1) (by nlinarith [r.isLt, g.isLt])
         if u ∈ st.L ∧ (leftNeighborsIn G st.Rstart u).Nonempty then
           (leftDegIn G st.R u : ℝ) / (leftDegIn G st.Rstart u : ℝ) else 0) := by
    calc
      (Ustar.card : ℝ) * ((k : ℝ) / (X + 1) ^ ((1 : ℝ) / k))
          = ∑ _u ∈ Ustar, (k : ℝ) / (X + 1) ^ ((1 : ℝ) / k) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ u ∈ Ustar, ∑ r : Fin k, _ := Finset.sum_le_sum hu_contrib
      _ ≤ ∑ u : Fin n, ∑ r : Fin k, _ :=
        Finset.sum_le_univ_sum_of_nonneg fun u ↦ Finset.sum_nonneg fun r _ ↦ by
          dsimp only; split_ifs <;> positivity
  calc
    (k : ℝ) * ((q : ℝ) / (n : ℝ)) * max ((maxMatchingSize G : ℝ) - 2 * X) 0 /
        (2 * (X + 1) ^ ((1 : ℝ) / k))
        = ((q : ℝ) / (2 * (n : ℝ))) *
            (max ((maxMatchingSize G : ℝ) - 2 * X) 0 * ((k : ℝ) / (X + 1) ^ ((1 : ℝ) / k))) := by
      ring
    _ ≤ ((q : ℝ) / (2 * (n : ℝ))) *
          ((Ustar.card : ℝ) * ((k : ℝ) / (X + 1) ^ ((1 : ℝ) / k))) := by
      refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hUstar_ge (by positivity))
        (by positivity)
    _ ≤ ((q : ℝ) / (2 * (n : ℝ))) * ∑ u : Fin n, ∑ r : Fin k, _ :=
      mul_le_mul_of_nonneg_left hsum_all (by positivity)
    _ ≤ A := hA_ge_sum

/-- At step `0`, `lowStateAt` equals `GreedyState.init n`. -/
theorem lowStateAt_zero {n k q : ℕ} (hq : 1 ≤ q) (G : BipartiteGraph n)
    (ω : LowTape n k q hq) (h0 : 0 ≤ k * q) :
    lowStateAt hq G ω 0 h0 = GreedyState.init n := by rfl

/-- Underlying randomness distribution of `indepNbrGreedyLow`. -/
theorem indepNbrGreedyLow_dist {n k q : ℕ} (hq : 1 ≤ q) (hqn : q < n) :
    (indepNbrGreedyLow (k := k) hq hqn).dist =
      pi fun j : Fin (k * q) ↦
        @uniformOfFintype (LowGroup n q ⟨j.1 % q, Nat.mod_lt j.1 hq⟩ × Equiv.Perm (Fin n)) _
          (nonempty_prod.mpr ⟨nonempty_lowGroup hqn _, ⟨Equiv.refl _⟩⟩) := by
  rfl

/-- Underlying deterministic algorithm family of `indepNbrGreedyLow`. -/
theorem indepNbrGreedyLow_alg {n k q : ℕ} (hq : 1 ≤ q) (hqn : q < n)
    (ω : LowTape n k q hq) :
    (indepNbrGreedyLow (k := k) hq hqn).alg ω =
      lowDetAlgCore hq ω k 0 (Nat.zero_add k) (GreedyState.init n) := by
  rfl

end IndepNbrGreedyLow

end Papers.arxiv_2610_18777
