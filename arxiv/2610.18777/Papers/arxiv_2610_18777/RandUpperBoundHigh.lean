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
# Randomised Upper Bounds: High-Budget Independent-Neighbour Greedy (`q ≥ n`)

Formalizes the high-budget (`q ≥ n`) independent-neighbour greedy algorithm and its pathwise
progress lemma (`ub:lem:progress`, including `ub:eq:cover-progress`) of
"Bipartite Matching with Few Rounds of Demand Queries" (`arXiv:2610.18777`, `k-round-ub.tex`).
-/

public section

namespace Papers.arxiv_2610_18777

open Cslib.Algorithms.Lean.MaxFlow
open Cslib.Probability.PMF

section IndepNbrGreedyHigh

/-! #### High-budget case (`q ≥ n`, `t = ⌊q / n⌋ ≥ 1`) -/

/-- Randomness tape for `k` rounds of the high-budget independent-neighbour greedy algorithm with
`t` samples per active left vertex per round. -/
abbrev HighTape (n k t : ℕ) := Fin (k * n) → (Fin t → Equiv.Perm (Fin n))

/-- Uniform distribution on `HighTape n k t` as a product PMF over steps `Fin (k * n)`. -/
noncomputable def highDist (n k t : ℕ) : PMF (HighTape n k t) :=
  pi fun _ : Fin (k * n) ↦ pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n))

/-- Single processing step of high-budget independent-neighbour greedy at global step
`j : Fin (k * n)` (corresponding to round `j / n`, left vertex `u = j % n`). -/
noncomputable def highStepUpd {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (j : Fin (k * n)) (st : GreedyState n) (πs : Fin t → Equiv.Perm (Fin n)) : GreedyState n :=
  let u : Fin n := ⟨j.1 % n, Nat.mod_lt j.1 hn⟩
  let samps : Fin t → Option (Fin n) := fun i ↦ sampleNbr G st.Rstart u (πs i)
  let st' : GreedyState n :=
    if u ∈ st.L then
      match firstAvail st.R samps with
      | some v => ⟨insert (u, v) st.M, st.L.erase u, st.R.erase v, st.Rstart⟩
      | none => st
    else st
  if j.1 % n + 1 = n then ⟨st'.M, st'.L, st'.R, st'.R⟩ else st'

/-- Indicator `Y_j ∈ {0, 1}` of whether step `j` adds an edge to the matching. -/
noncomputable def highStepVal {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (j : Fin (k * n)) (st : GreedyState n) (πs : Fin t → Equiv.Perm (Fin n)) : ℝ :=
  let u : Fin n := ⟨j.1 % n, Nat.mod_lt j.1 hn⟩
  let samps : Fin t → Option (Fin n) := fun i ↦ sampleNbr G st.Rstart u (πs i)
  if u ∈ st.L ∧ (firstAvail st.R samps).isSome then 1 else 0

/-- `highStepVal` takes values in `{0, 1}`. -/
theorem highStepVal_zero_or_one {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (j : Fin (k * n)) (st : GreedyState n) (πs : Fin t → Equiv.Perm (Fin n)) :
    highStepVal hn G j st πs = 0 ∨ highStepVal hn G j st πs = 1 := by
  unfold highStepVal
  dsimp only
  split_ifs <;> simp

/-- Exact deterministic `DetDemandAlg` implementing `k` rounds of high-budget independent-neighbour
greedy with `t` queries per left vertex (`n * t` queries per round) for a fixed random tape `ω`. -/
noncomputable def highDetAlgCore {n k t : ℕ} (hn : 1 ≤ n) (ω : HighTape n k t) :
    (rem r : ℕ) → (hsum : r + rem = k) → GreedyState n →
      DetDemandAlg n (Finset (Fin n × Fin n)) rem (n * t)
  | 0, _, _, st => .done st.M
  | rem + 1, r, hsum, st =>
      let pairs : List (Fin n × Fin t) :=
        (List.finRange n).flatMap fun u ↦ (List.finRange t).map fun i ↦ (u, i)
      let queries : List (DemandQuery n) :=
        pairs.map fun p ↦
          ⟨p.1, prefPerm st.R (ω ⟨r * n + p.1.1, by nlinarith [p.1.isLt]⟩ p.2)⟩
      have hqlen : queries.length ≤ n * t := by
        simp only [queries, pairs, List.length_map, List.length_flatMap, List.length_finRange,
          List.map_const', List.sum_replicate, smul_eq_mul, le_refl]
      .step queries hqlen fun ans ↦
        let sampsOf (u : Fin n) : Fin t → Option (Fin n) := fun i ↦
          match ans ⟨u.1 * t + i.1, by
            simp only [queries, pairs, List.length_map, List.length_flatMap, List.length_finRange,
              List.map_const', List.sum_replicate, smul_eq_mul]
            have : u.1 * t + i.1 < (u.1 + 1) * t := by nlinarith [i.isLt]
            exact lt_of_lt_of_le this (Nat.mul_le_mul_right t u.isLt)⟩ with
          | some v => if v ∈ st.R then some v else none
          | none => none
        let stEnd : GreedyState n :=
          (List.finRange n).foldl (fun acc u ↦
            if u ∈ acc.L then
              match firstAvail acc.R (sampsOf u) with
              | some v => ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
              | none => acc
            else acc) ⟨st.M, st.L, st.R, st.R⟩
        highDetAlgCore hn ω rem (r + 1) (by omega) ⟨stEnd.M, stEnd.L, stEnd.R, stEnd.R⟩

/-- The randomised `k`-round independent-neighbour greedy algorithm for `q ≥ n` (`t = q / n`). -/
noncomputable def indepNbrGreedyHigh {n k q : ℕ} (hn : 1 ≤ n) (_hnq : n ≤ q) :
    RandDemandAlg n k q (HighTape n k (q / n)) (Finset (Fin n × Fin n)) where
  dist := highDist n k (q / n)
  alg := fun ω ↦
    (highDetAlgCore hn ω k 0 (Nat.zero_add k) (GreedyState.init n)).weakenBudget
      (Nat.mul_div_le q n)

/-- Helper: indexing into the flattened `(Fin n × Fin t)` pair list. -/
private lemma flatMap_finRange_getElem {n t : ℕ} (u : Fin n) (i : Fin t) :
    ((List.finRange n).flatMap fun a ↦ (List.finRange t).map fun b ↦ (a, b))[u.1 * t + i.1]'(by
      simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
        List.sum_replicate, smul_eq_mul]
      have : u.1 * t + i.1 < (u.1 + 1) * t := by nlinarith [i.isLt]
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right t u.isLt)) = (u, i) := by
  have hgen : ∀ (m a : ℕ) (ha : a < m) (b : ℕ) (hb : b < t),
      ((List.finRange m).flatMap fun x ↦ (List.finRange t).map fun y ↦ (x.1, y.1))[a * t + b]'(by
        simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
          List.sum_replicate, smul_eq_mul]
        have : a * t + b < (a + 1) * t := by nlinarith
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right t ha)) = (a, b) := by
    intro m
    induction m with
    | zero => intro a ha; omega
    | succ m ih =>
      intro a ha b hb
      set L1 := (List.finRange (m + 1)).flatMap fun x ↦ (List.finRange t).map fun y ↦ (x.1, y.1)
      set L2 := ((List.finRange m).flatMap fun x ↦ (List.finRange t).map fun y ↦ (x.1, y.1)) ++
        (List.finRange t).map fun y ↦ (m, y.1)
      have heqL : L1 = L2 := by
        simp only [L1, L2, List.finRange_succ_last, List.flatMap_append, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, List.flatMap_map, Fin.val_castSucc, Fin.val_last]
      have hlenL : ((List.finRange m).flatMap fun x ↦
          (List.finRange t).map fun y ↦ (x.1, y.1)).length = m * t := by
        simp [List.length_flatMap, List.map_const', List.sum_replicate]
      have hidx1 : a * t + b < L1.length := by
        simp only [L1, List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
          List.sum_replicate, smul_eq_mul]
        have : a * t + b < (a + 1) * t := by nlinarith
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right t ha)
      have hget : ∀ {l₁ l₂ : List (ℕ × ℕ)} (he : l₁ = l₂) {i} (hi : i < l₁.length),
          l₁[i]'hi = l₂[i]'(he ▸ hi) := by
        rintro _ _ rfl _ _; rfl
      rw [show _ = L1[a * t + b]'hidx1 from rfl, hget heqL hidx1]
      dsimp only [L2]
      by_cases ham : a < m
      · have hlt : a * t + b < m * t := by
          have : a * t + b < (a + 1) * t := by nlinarith
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right t ham)
        rw [List.getElem_append_left (by omega)]
        exact ih a ham b hb
      · have ham_eq : a = m := by omega
        subst ham_eq
        rw [List.getElem_append_right (by omega)]
        simp [hlenL]
  have h := hgen n u.1 u.isLt i.1 i.isLt
  have hmap : (((List.finRange n).flatMap fun a ↦ (List.finRange t).map fun b ↦ (a, b)).map
      fun p ↦ (p.1.1, p.2.1)) =
      ((List.finRange n).flatMap fun a ↦ (List.finRange t).map fun b ↦ (a.1, b.1)) := by
    simp [List.map_flatMap, List.map_map, Function.comp_def]
  have hpair :
      (((List.finRange n).flatMap fun a ↦ (List.finRange t).map fun b ↦ (a, b))[u.1 * t + i.1]'(by
        simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
          List.sum_replicate, smul_eq_mul]
        have : u.1 * t + i.1 < (u.1 + 1) * t := by nlinarith [i.isLt]
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right t u.isLt))).1.1 = u.1 ∧
      (((List.finRange n).flatMap fun a ↦ (List.finRange t).map fun b ↦ (a, b))[u.1 * t + i.1]'(by
        simp only [List.length_flatMap, List.length_map, List.length_finRange, List.map_const',
          List.sum_replicate, smul_eq_mul]
        have : u.1 * t + i.1 < (u.1 + 1) * t := by nlinarith [i.isLt]
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right t u.isLt))).2.1 = i.1 := by
    have hget := List.getElem_map (f := fun p : Fin n × Fin t ↦ (p.1.1, p.2.1))
      (l := (List.finRange n).flatMap fun a ↦ (List.finRange t).map fun b ↦ (a, b))
      (i := u.1 * t + i.1) (h := by
        simp only [List.length_map, List.length_flatMap, List.length_finRange, List.map_const',
          List.sum_replicate, smul_eq_mul]
        have : u.1 * t + i.1 < (u.1 + 1) * t := by nlinarith [i.isLt]
        exact lt_of_lt_of_le this (Nat.mul_le_mul_right t u.isLt))
    have heq : ((((List.finRange n).flatMap fun a ↦ (List.finRange t).map fun b ↦ (a, b)).map
        fun p ↦ (p.1.1, p.2.1))[u.1 * t + i.1]'(by
          simp only [List.length_map, List.length_flatMap, List.length_finRange, List.map_const',
            List.sum_replicate, smul_eq_mul]
          have : u.1 * t + i.1 < (u.1 + 1) * t := by nlinarith [i.isLt]
          exact lt_of_lt_of_le this (Nat.mul_le_mul_right t u.isLt))) = (u.1, i.1) := by
      simp_rw [hmap]
      exact h
    rw [hget] at heq
    exact Prod.mk.inj heq
  exact Prod.ext (Fin.ext hpair.1) (Fin.ext hpair.2)

/-- Step-by-step state trajectory over `Fin (k * n)` steps starting from `st₀`. -/
noncomputable def highStateAt {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : HighTape n k t) : (j : ℕ) → j ≤ k * n → GreedyState n
  | 0, _ => GreedyState.init n
  | j + 1, hj =>
      highStepUpd hn G ⟨j, Nat.lt_of_succ_le hj⟩
        (highStateAt hn G ω j (Nat.le_of_succ_le hj)) (ω ⟨j, Nat.lt_of_succ_le hj⟩)

/-- Validity invariant of `highStateAt`: at every step `j`, `M` is a matching in `G`, `L` is the
set of unmatched left vertices, `R` is the set of unmatched right vertices, and `R ⊆ Rstart`. -/
theorem highStateAt_inv {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : HighTape n k t) :
    ∀ (j : ℕ) (hj : j ≤ k * n),
      let st := highStateAt hn G ω j hj
      IsMatching G st.M ∧
        st.L = Finset.univ \ st.M.image Prod.fst ∧
        st.R = Finset.univ \ st.M.image Prod.snd ∧
        st.R ⊆ st.Rstart ∧
        (j % n = 0 → st.Rstart = st.R) := by
  intro j
  induction j with
  | zero =>
    intro hj
    simp [highStateAt, IsMatching]
  | succ j ih =>
    intro hj
    obtain ⟨hM, hL, hR, hRsub, hRmod⟩ := ih (Nat.le_of_succ_le hj)
    set st := highStateAt hn G ω j (Nat.le_of_succ_le hj)
    set u : Fin n := ⟨j % n, Nat.mod_lt j hn⟩
    set samps : Fin t → Option (Fin n) :=
      fun i ↦ sampleNbr G st.Rstart u (ω ⟨j, Nat.lt_of_succ_le hj⟩ i)
    set st' : GreedyState n :=
      if u ∈ st.L then
        match firstAvail st.R samps with
        | some v => ⟨insert (u, v) st.M, st.L.erase u, st.R.erase v, st.Rstart⟩
        | none => st
      else st
    have hst' : IsMatching G st'.M ∧
        st'.L = Finset.univ \ st'.M.image Prod.fst ∧
        st'.R = Finset.univ \ st'.M.image Prod.snd ∧
        st'.R ⊆ st'.Rstart := by
      dsimp only [st']
      by_cases huL : u ∈ st.L
      · simp only [huL, ↓reduceIte]
        cases hfa : firstAvail st.R samps with
        | none => exact ⟨hM, hL, hR, hRsub⟩
        | some v =>
          obtain ⟨hvR, i, hsi⟩ := firstAvail_eq_some_spec hfa
          have hvG : G (u, v) = true :=
            (mem_leftNeighborsIn.mp ((sampleNbr_eq_some_iff G st.Rstart u v _).mp hsi).1).2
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
          · ext x; simp [hL, Finset.image_insert, Finset.mem_erase, Finset.mem_sdiff]
          · ext x; simp [hR, Finset.image_insert, Finset.mem_erase, Finset.mem_sdiff]
      · simp only [huL, ↓reduceIte]
        exact ⟨hM, hL, hR, hRsub⟩
    dsimp only [highStateAt, highStepUpd]
    have heq_step :
        (if j % n + 1 = n then (⟨st'.M, st'.L, st'.R, st'.R⟩ : GreedyState n) else st') =
        (let st'' : GreedyState n :=
          if u ∈ st.L then
            match firstAvail st.R samps with
            | some v => ⟨insert (u, v) st.M, st.L.erase u, st.R.erase v, st.Rstart⟩
            | none => st
          else st
         if j % n + 1 = n then ⟨st''.M, st''.L, st''.R, st''.R⟩ else st'') := rfl
    rw [← heq_step]
    split_ifs with hlast
    · exact ⟨hst'.1, hst'.2.1, hst'.2.2.1, Finset.Subset.rfl, fun _ ↦ rfl⟩
    · refine ⟨hst'.1, hst'.2.1, hst'.2.2.1, hst'.2.2.2, fun hmod ↦ ?_⟩
      exfalso
      have hlt : j % n < n := Nat.mod_lt j hn
      have hlt1 : j % n + 1 < n := lt_of_le_of_ne hlt hlast
      have h1n : 1 < n := by omega
      have hmod1 : (j + 1) % n = j % n + 1 := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt h1n, Nat.mod_eq_of_lt hlt1]
      omega

/-- Exact equivalence between `highDetAlgCore` evaluation and the final state of `highStateAt`. -/
theorem highDetAlgCore_eval_eq_highStateAt {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : HighTape n k t) :
    ∀ (rem r : ℕ) (hsum : r + rem = k),
      (highDetAlgCore hn ω rem r hsum (highStateAt hn G ω (r * n) (by nlinarith))).eval G =
        (highStateAt hn G ω (k * n) le_rfl).M := by
  intro rem
  induction rem with
  | zero =>
    intro r hsum
    have hrk : r = k := by omega
    subst hrk
    simp [highDetAlgCore]
  | succ rem ih =>
    intro r hsum
    simp only [highDetAlgCore, DetDemandAlg.eval_step]
    set st := highStateAt hn G ω (r * n) (by nlinarith)
    have hRstart : st.Rstart = st.R :=
      (highStateAt_inv hn G ω (r * n) (by nlinarith)).2.2.2.2 (Nat.mul_mod_left r n)
    -- Show the foldl over `List.finRange n` matches `n` steps of `highStateAt`.
    have hfold : ∀ (m : ℕ) (hm : m ≤ n),
        let acc := (List.finRange m).foldl (fun (acc : GreedyState n) (u : Fin m) ↦
          let u' : Fin n := ⟨u.1, by omega⟩
          let samps : Fin t → Option (Fin n) := fun i ↦
            sampleNbr G st.R u' (ω ⟨r * n + u'.1, by nlinarith [u'.isLt]⟩ i)
          if u' ∈ acc.L then
            match firstAvail acc.R samps with
            | some v => ⟨insert (u', v) acc.M, acc.L.erase u', acc.R.erase v, st.R⟩
            | none => acc
          else acc) ⟨st.M, st.L, st.R, st.R⟩
        (m < n → acc = highStateAt hn G ω (r * n + m) (by nlinarith)) ∧
        (m = n → ⟨acc.M, acc.L, acc.R, acc.R⟩ =
          highStateAt hn G ω ((r + 1) * n) (by nlinarith)) := by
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
        have hcast_eq : (List.finRange m).foldl (fun (acc : GreedyState n) (u : Fin m) ↦
            let u' : Fin n := ⟨u.1, by omega⟩
            let samps : Fin t → Option (Fin n) := fun i ↦
              sampleNbr G st.R u' (ω ⟨r * n + u'.1, by nlinarith [u'.isLt]⟩ i)
            if u' ∈ acc.L then
              match firstAvail acc.R samps with
              | some v => ⟨insert (u', v) acc.M, acc.L.erase u', acc.R.erase v, st.R⟩
              | none => acc
            else acc) ⟨st.M, st.L, st.R, st.R⟩ =
            highStateAt hn G ω (r * n + m) (by nlinarith) := hprev
        rw [hcast_eq]
        have hmod : (r * n + m) % n = m := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
        have hRstart_m : (highStateAt hn G ω (r * n + m) (by nlinarith)).Rstart = st.R := by
          rw [← hprev]
          clear hprev hcast_eq ihm
          suffices ∀ (l : List (Fin m)) (init : GreedyState n),
              init.Rstart = st.R →
              (l.foldl (fun (acc : GreedyState n) (u : Fin m) ↦
                let u' : Fin n := ⟨u.1, by omega⟩
                let samps : Fin t → Option (Fin n) := fun i ↦
                  sampleNbr G st.R u' (ω ⟨r * n + u'.1, by nlinarith [u'.isLt]⟩ i)
                if u' ∈ acc.L then
                  match firstAvail acc.R samps with
                  | some v => ⟨insert (u', v) acc.M, acc.L.erase u', acc.R.erase v, st.R⟩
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
            · cases firstAvail init.R _ <;> simp [hi]
            · exact hi
        constructor
        · intro hlt
          change _ = highStateAt hn G ω ((r * n + m) + 1) (by nlinarith)
          dsimp only [highStateAt, highStepUpd]
          have hne : ¬ (m + 1 = n) := by omega
          simp only [hmod, hne, ↓reduceIte, hRstart_m]
        · intro heqn
          have heq_idx : (r + 1) * n = r * n + m + 1 := by nlinarith
          have hcast_st : ∀ (j₁ j₂ : ℕ) (h1 : j₁ ≤ k * n) (h2 : j₂ ≤ k * n),
              j₁ = j₂ → highStateAt hn G ω j₁ h1 = highStateAt hn G ω j₂ h2 := by
            rintro j₁ _ h1 h2 rfl; rfl
          rw [hcast_st ((r + 1) * n) (r * n + m + 1) (by nlinarith) (by nlinarith) heq_idx]
          dsimp only [highStateAt, highStepUpd]
          simp only [hmod, heqn, ↓reduceIte, hRstart_m]
    have hfold_n := (hfold n le_rfl).2 rfl
    set qs : List (DemandQuery n) :=
      ((List.finRange n).flatMap fun a ↦ (List.finRange t).map fun b ↦ (a, b)).map fun p ↦
        ⟨p.1, prefPerm st.R (ω ⟨r * n + p.1.1, by nlinarith [p.1.isLt]⟩ p.2)⟩
    have hqlen : ∀ (u : Fin n) (i : Fin t), u.1 * t + i.1 < qs.length := fun u i ↦ by
      simp only [qs, List.length_map, List.length_flatMap, List.length_finRange, List.map_const',
        List.sum_replicate, smul_eq_mul]
      have : u.1 * t + i.1 < (u.1 + 1) * t := by nlinarith [i.isLt]
      exact lt_of_lt_of_le this (Nat.mul_le_mul_right t u.isLt)
    have hsamps_eq : ∀ (u : Fin n) (i : Fin t),
        (match dem G (qs[u.1 * t + i.1]'(hqlen u i)) with
        | some v => if v ∈ st.R then some v else none
        | none => none) =
        sampleNbr G st.R u (ω ⟨r * n + u.1, by nlinarith [u.isLt]⟩ i) := by
      intro u i
      rw [sampleNbr_eq]
      simp only [qs, List.getElem_map, flatMap_finRange_getElem]
      rfl
    have hstep_eq :
        (let sampsOf (u : Fin n) : Fin t → Option (Fin n) := fun i ↦
            match dem G (qs[u.1 * t + i.1]'(hqlen u i)) with
            | some v => if v ∈ st.R then some v else none
            | none => none
          let stEnd : GreedyState n := (List.finRange n).foldl (fun (acc : GreedyState n) u ↦
            if u ∈ acc.L then
              match firstAvail acc.R (sampsOf u) with
              | some v => ⟨insert (u, v) acc.M, acc.L.erase u, acc.R.erase v, st.R⟩
              | none => acc
            else acc) ⟨st.M, st.L, st.R, st.R⟩
          (⟨stEnd.M, stEnd.L, stEnd.R, stEnd.R⟩ : GreedyState n)) =
        highStateAt hn G ω ((r + 1) * n) (by nlinarith) := by
      simp_rw [hsamps_eq]
      exact hfold_n
    simp only [Fin.getElem_fin]
    rw [hstep_eq]
    exact ih (r + 1) (by omega)

/-- `indepNbrGreedyHigh` always outputs a valid matching on every graph. -/
theorem indepNbrGreedyHigh_alwaysValid {n k q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q) :
    (indepNbrGreedyHigh (k := k) hn hnq).AlwaysValid := by
  rw [RandDemandAlg.alwaysValid_iff]
  intro ω G
  dsimp only [indepNbrGreedyHigh]
  rw [DetDemandAlg.eval_weakenBudget]
  have h0 : highStateAt hn G ω (0 * n) (by omega) = GreedyState.init n := by
    simp [highStateAt]
  rw [← h0, highDetAlgCore_eval_eq_highStateAt hn G ω k 0 (Nat.zero_add k)]
  exact (highStateAt_inv hn G ω (k * n) le_rfl).1

/-- The matching size `|M|` equals the step sum `X = runStepSum` for `indepNbrGreedyHigh`. -/
theorem highStepSum_eq_card {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : HighTape n k t) :
    runStepSum (highStepUpd hn G) (highStepVal hn G) (GreedyState.init n) ω =
      ((highStateAt hn G ω (k * n) le_rfl).M.card : ℝ) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ k * n),
      ∀ (st : GreedyState n),
        st = highStateAt hn G ω (k * n - m) (by omega) →
        runStepSum
          (fun i : Fin m ↦ highStepUpd (k := k) hn G ⟨k * n - m + i.1, by have := i.isLt; omega⟩)
          (fun i : Fin m ↦ highStepVal (k := k) hn G ⟨k * n - m + i.1, by have := i.isLt; omega⟩)
          st (fun i : Fin m ↦ ω ⟨k * n - m + i.1, by have := i.isLt; omega⟩) + (st.M.card : ℝ) =
        ((highStateAt hn G ω (k * n) le_rfl).M.card : ℝ) := by
    intro m
    induction m with
    | zero =>
      intro hm st hst
      simp only [runStepSum_zero, zero_add, Nat.sub_zero] at hst ⊢
      rw [hst]
    | succ m ih =>
      intro hm st hst
      simp only [runStepSum_succ, Fin.val_zero, Nat.add_zero]
      set j := k * n - (m + 1)
      have hj : j + 1 = k * n - m := by omega
      have hst_next :
          highStepUpd (k := k) hn G ⟨j, by omega⟩ st (ω ⟨j, by omega⟩) =
            highStateAt hn G ω (k * n - m) (by omega) := by
        have : highStateAt hn G ω (j + 1) (by omega) =
            highStateAt hn G ω (k * n - m) (by omega) := by congr 1
        rw [← this, hst]
        rfl
      have hcard_step :
          highStepVal (k := k) hn G ⟨j, by omega⟩ st (ω ⟨j, by omega⟩) + (st.M.card : ℝ) =
            ((highStepUpd (k := k) hn G ⟨j, by omega⟩ st (ω ⟨j, by omega⟩)).M.card : ℝ) := by
        have hinv := highStateAt_inv hn G ω j (by omega)
        rw [← hst] at hinv
        unfold highStepVal highStepUpd
        dsimp only
        set u : Fin n := ⟨j % n, Nat.mod_lt j hn⟩
        set samps : Fin t → Option (Fin n) := fun i ↦ sampleNbr G st.Rstart u (ω ⟨j, by omega⟩ i)
        by_cases huL : u ∈ st.L
        · cases hfa : firstAvail st.R samps with
          | none =>
            have : (firstAvail st.R samps).isSome = false := by simp [hfa]
            split_ifs <;> simp_all
          | some v =>
            have hnotmem : (u, v) ∉ st.M := by
              intro hmem
              have huM : u ∈ st.M.image Prod.fst := Finset.mem_image.mpr ⟨(u, v), hmem, rfl⟩
              rw [hinv.2.1, Finset.mem_sdiff] at huL
              exact huL.2 huM
            have hcard : (insert (u, v) st.M).card = st.M.card + 1 :=
              Finset.card_insert_of_notMem hnotmem
            split_ifs <;> simp_all [add_comm]
        · split_ifs <;> simp_all
      have htail := ih (by omega)
        (highStepUpd (k := k) hn G ⟨j, by omega⟩ st (ω ⟨j, by omega⟩)) hst_next
      have hshift :
          runStepSum
            (fun i : Fin m ↦ highStepUpd (k := k) hn G ⟨j + i.succ.1, by have := i.isLt; omega⟩)
            (fun i : Fin m ↦ highStepVal (k := k) hn G ⟨j + i.succ.1, by have := i.isLt; omega⟩)
            (highStepUpd (k := k) hn G ⟨j, by omega⟩ st (ω ⟨j, by omega⟩))
            (fun i : Fin m ↦ ω ⟨j + i.succ.1, by have := i.isLt; omega⟩) =
          runStepSum
            (fun i : Fin m ↦ highStepUpd (k := k) hn G ⟨k * n - m + i.1, by have := i.isLt; omega⟩)
            (fun i : Fin m ↦ highStepVal (k := k) hn G ⟨k * n - m + i.1, by have := i.isLt; omega⟩)
            (highStepUpd (k := k) hn G ⟨j, by omega⟩ st (ω ⟨j, by omega⟩))
            (fun i : Fin m ↦ ω ⟨k * n - m + i.1, by have := i.isLt; omega⟩) := by
        have hidx : ∀ i : Fin m, (⟨j + i.succ.1, by have := i.isLt; omega⟩ : Fin (k * n)) =
            ⟨k * n - m + i.1, by have := i.isLt; omega⟩ := fun i ↦ Fin.ext (by simp; omega)
        have hcast_eq : ∀ (f₁ f₂ : Fin m → Fin (k * n)),
            (∀ i, f₁ i = f₂ i) →
            ∀ s₀,
              runStepSum (fun i ↦ highStepUpd (k := k) hn G (f₁ i))
                (fun i ↦ highStepVal (k := k) hn G (f₁ i)) s₀ (fun i ↦ ω (f₁ i)) =
              runStepSum (fun i ↦ highStepUpd (k := k) hn G (f₂ i))
                (fun i ↦ highStepVal (k := k) hn G (f₂ i)) s₀ (fun i ↦ ω (f₂ i)) := by
          intro f₁ f₂ hf; have : f₁ = f₂ := funext hf; subst this; intro _; rfl
        exact hcast_eq _ _ hidx _
      rw [hshift]
      linarith
  have h := hgen (k * n) le_rfl (GreedyState.init n) (by simp [highStateAt])
  have h0 : (GreedyState.init n).M.card = 0 := by simp
  have hidx0 : ∀ i : Fin (k * n),
      (⟨k * n - k * n + i.1, by have := i.isLt; omega⟩ : Fin (k * n)) = i :=
    fun i ↦ Fin.ext (by simp)
  have hcast_eq : ∀ (f₁ f₂ : Fin (k * n) → Fin (k * n)),
      (∀ i, f₁ i = f₂ i) →
      runStepSum (fun i ↦ highStepUpd (k := k) hn G (f₁ i))
        (fun i ↦ highStepVal (k := k) hn G (f₁ i)) (GreedyState.init n) (fun i ↦ ω (f₁ i)) =
      runStepSum (fun i ↦ highStepUpd (k := k) hn G (f₂ i))
        (fun i ↦ highStepVal (k := k) hn G (f₂ i)) (GreedyState.init n) (fun i ↦ ω (f₂ i)) := by
    intro f₁ f₂ hf; have : f₁ = f₂ := funext hf; subst this; rfl
  rw [hcast_eq _ id hidx0] at h
  simp only [id, h0, Nat.cast_zero, add_zero] at h
  exact h

/-- Explicit sum representation of the compensator `A = runStepComp` for `indepNbrGreedyHigh`. -/
theorem highStepComp_eq_sum {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : HighTape n k t) :
    runStepComp (fun _ : Fin (k * n) ↦ pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        (highStepUpd hn G) (highStepVal hn G) (GreedyState.init n) ω =
      ∑ j : Fin (k * n),
        pmfExpect (pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
          (highStepVal hn G j (highStateAt hn G ω j.1 j.isLt.le)) := by
  have hgen : ∀ (m : ℕ) (hm : m ≤ k * n) (st : GreedyState n),
      st = highStateAt hn G ω (k * n - m) (by omega) →
      runStepComp
        (fun _ : Fin m ↦ pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        (fun i : Fin m ↦ highStepUpd (k := k) hn G ⟨k * n - m + i.1, by have := i.isLt; omega⟩)
        (fun i : Fin m ↦ highStepVal (k := k) hn G ⟨k * n - m + i.1, by have := i.isLt; omega⟩)
        st (fun i : Fin m ↦ ω ⟨k * n - m + i.1, by have := i.isLt; omega⟩) =
      ∑ i : Fin m,
        pmfExpect (pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
          (highStepVal (k := k) hn G ⟨k * n - m + i.1, by have := i.isLt; omega⟩
            (highStateAt hn G ω (k * n - m + i.1) (by have := i.isLt; omega))) := by
    intro m
    induction m with
    | zero => intro hm st _; simp
    | succ m ih =>
      intro hm st hst
      simp only [runStepComp_succ, Fin.sum_univ_succ, Fin.val_zero, Nat.add_zero]
      set j := k * n - (m + 1)
      have hst_next :
          highStepUpd (k := k) hn G ⟨j, by omega⟩ st (ω ⟨j, by omega⟩) =
            highStateAt hn G ω (k * n - m) (by omega) := by
        have : highStateAt hn G ω (j + 1) (by omega) =
            highStateAt hn G ω (k * n - m) (by omega) := by congr 1; omega
        rw [← this, hst]; rfl
      have hidx : ∀ i : Fin m, (⟨j + i.succ.1, by have := i.isLt; omega⟩ : Fin (k * n)) =
          ⟨k * n - m + i.1, by have := i.isLt; omega⟩ := fun i ↦ Fin.ext (by simp; omega)
      have hcast_eq : ∀ (f₁ f₂ : Fin m → Fin (k * n)),
          (∀ i, f₁ i = f₂ i) →
          ∀ s₀,
            runStepComp (fun _ : Fin m ↦ pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
              (fun i ↦ highStepUpd (k := k) hn G (f₁ i))
              (fun i ↦ highStepVal (k := k) hn G (f₁ i)) s₀ (fun i ↦ ω (f₁ i)) =
            runStepComp (fun _ : Fin m ↦ pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
              (fun i ↦ highStepUpd (k := k) hn G (f₂ i))
              (fun i ↦ highStepVal (k := k) hn G (f₂ i)) s₀ (fun i ↦ ω (f₂ i)) := by
        intro f₁ f₂ hf; have : f₁ = f₂ := funext hf; subst this; intro _; rfl
      rw [hst]
      congr 1
      rw [hcast_eq _ _ hidx]
      rw [ih (by omega) _ (hst ▸ hst_next)]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have heq_f : ∀ (a b : Fin (k * n)), a = b →
          pmfExpect (pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
            (highStepVal (k := k) hn G a (highStateAt hn G ω a.1 a.isLt.le)) =
          pmfExpect (pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
            (highStepVal (k := k) hn G b (highStateAt hn G ω b.1 b.isLt.le)) := by
        rintro a _ rfl; rfl
      exact (heq_f ⟨j + i.succ.1, by have := i.isLt; omega⟩
        ⟨k * n - m + i.1, by have := i.isLt; omega⟩ (hidx i)).symm
  have h := hgen (k * n) le_rfl (GreedyState.init n) (by simp [highStateAt])
  have hidx0 : ∀ i : Fin (k * n),
      (⟨k * n - k * n + i.1, by have := i.isLt; omega⟩ : Fin (k * n)) = i :=
    fun i ↦ Fin.ext (by simp)
  have hcast_eq : ∀ (f₁ f₂ : Fin (k * n) → Fin (k * n)),
      (∀ i, f₁ i = f₂ i) →
      runStepComp (fun _ : Fin (k * n) ↦ pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        (fun i ↦ highStepUpd (k := k) hn G (f₁ i))
        (fun i ↦ highStepVal (k := k) hn G (f₁ i)) (GreedyState.init n) (fun i ↦ ω (f₁ i)) =
      runStepComp (fun _ : Fin (k * n) ↦ pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        (fun i ↦ highStepUpd (k := k) hn G (f₂ i))
        (fun i ↦ highStepVal (k := k) hn G (f₂ i)) (GreedyState.init n) (fun i ↦ ω (f₂ i)) := by
    intro f₁ f₂ hf; have : f₁ = f₂ := funext hf; subst this; rfl
  rw [hcast_eq _ id hidx0] at h
  simp only [id] at h
  rw [h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have heq_f : ∀ (a b : Fin (k * n)), a = b →
      pmfExpect (pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        (highStepVal (k := k) hn G a (highStateAt hn G ω a.1 a.isLt.le)) =
      pmfExpect (pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        (highStepVal (k := k) hn G b (highStateAt hn G ω b.1 b.isLt.le)) := by
    rintro a _ rfl; rfl
  exact heq_f ⟨k * n - k * n + i.1, by have := i.isLt; omega⟩ i (hidx0 i)

/-- Conditional matching probability of an active vertex `u` with nonempty round-start neighbourhood
equals `1 - (1 - f_{r,u}) ^ t`. -/
theorem highStep_condProb_eq {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (j : Fin (k * n)) (st : GreedyState n)
    (huL : (⟨j.1 % n, Nat.mod_lt j.1 hn⟩ : Fin n) ∈ st.L)
    (hRsub : st.R ⊆ st.Rstart)
    (hne : (leftNeighborsIn G st.Rstart ⟨j.1 % n, Nat.mod_lt j.1 hn⟩).Nonempty) :
    pmfExpect (pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        (highStepVal hn G j st) =
      1 - (1 - (leftDegIn G st.R ⟨j.1 % n, Nat.mod_lt j.1 hn⟩ : ℝ) /
        (leftDegIn G st.Rstart ⟨j.1 % n, Nat.mod_lt j.1 hn⟩ : ℝ)) ^ t := by
  classical
  set u : Fin n := ⟨j.1 % n, Nat.mod_lt j.1 hn⟩
  have hprob : pmfExpect (pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
      (highStepVal hn G j st) =
      pmfProb (pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        {πs | ∃ i : Fin t, ∃ v ∈ st.R, sampleNbr G st.Rstart u (πs i) = some v} := by
    rw [pmfProb_eq_sum, pmfExpect_eq_sum]
    unfold highStepVal
    dsimp only
    refine Finset.sum_congr rfl fun πs _ ↦ ?_
    have hiff : (u ∈ st.L ∧ (firstAvail st.R (fun i ↦ sampleNbr G st.Rstart u (πs i))).isSome) ↔
        πs ∈ {πs | ∃ i : Fin t, ∃ v ∈ st.R, sampleNbr G st.Rstart u (πs i) = some v} := by
      simp only [huL, true_and, Set.mem_ofPred_eq, firstAvail_isSome_iff]
    change _ * (if u ∈ st.L ∧ (firstAvail st.R fun i ↦ sampleNbr G st.Rstart u (πs i)).isSome then
        (1 : ℝ) else 0) = _
    by_cases h : πs ∈ {πs | ∃ i : Fin t, ∃ v ∈ st.R, sampleNbr G st.Rstart u (πs i) = some v}
    · simp [h, hiff.mpr h]
    · simp [h, mt hiff.mp h]
  rw [hprob, prob_exists_sampleNbr_mem G st.Rstart st.R u t hne]
  have hinter : leftNeighborsIn G st.Rstart u ∩ st.R = leftNeighborsIn G st.R u := by
    ext v
    simp only [Finset.mem_inter, mem_leftNeighborsIn]
    exact ⟨fun h ↦ ⟨h.2, h.1.2⟩, fun h ↦ ⟨⟨hRsub h.1, h.2⟩, h.1⟩⟩
  rw [hinter, ← leftDegIn_eq_card]

/-- Monotonicity of `R` along `highStateAt`: `R` only shrinks over steps. -/
theorem highStateAt_R_anti {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : HighTape n k t) :
    ∀ {j₁ j₂ : ℕ} (h₁ : j₁ ≤ k * n) (h₂ : j₂ ≤ k * n), j₁ ≤ j₂ →
      (highStateAt hn G ω j₂ h₂).R ⊆ (highStateAt hn G ω j₁ h₁).R := by
  intro j₁ j₂ h₁ h₂ hle
  induction hle with
  | refl => exact Finset.Subset.rfl
  | @step m hm ih =>
    refine Finset.Subset.trans ?_ (ih (by omega))
    dsimp only [highStateAt, highStepUpd]
    split_ifs <;> try exact Finset.Subset.rfl
    all_goals
      cases firstAvail _ _ with
      | none => exact Finset.Subset.rfl
      | some v => exact Finset.erase_subset v _

/-- Monotonicity of `L` along `highStateAt`: `L` only shrinks over steps. -/
theorem highStateAt_L_anti {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : HighTape n k t) :
    ∀ {j₁ j₂ : ℕ} (h₁ : j₁ ≤ k * n) (h₂ : j₂ ≤ k * n), j₁ ≤ j₂ →
      (highStateAt hn G ω j₂ h₂).L ⊆ (highStateAt hn G ω j₁ h₁).L := by
  intro j₁ j₂ h₁ h₂ hle
  induction hle with
  | refl => exact Finset.Subset.rfl
  | @step m hm ih =>
    refine Finset.Subset.trans ?_ (ih (by omega))
    dsimp only [highStateAt, highStepUpd]
    split_ifs <;> try exact Finset.Subset.rfl
    all_goals
      cases firstAvail _ _ with
      | none => exact Finset.Subset.rfl
      | some v => exact Finset.erase_subset _ _

/-- `Rstart` at step `r * n + u` equals `R` at the start of round `r` (step `r * n`). -/
theorem highStateAt_Rstart_eq {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : HighTape n k t) (r : Fin k) (u : Fin n) :
    (highStateAt hn G ω (r.1 * n + u.1) (by nlinarith [r.isLt, u.isLt])).Rstart =
      (highStateAt hn G ω (r.1 * n) (by nlinarith [r.isLt])).R := by
  obtain ⟨uval, hult⟩ := u
  induction uval with
  | zero =>
    exact (highStateAt_inv hn G ω (r.1 * n)
      (by nlinarith [r.isLt])).2.2.2.2 (Nat.mul_mod_left r.1 n)
  | succ m ihm =>
    have hprev := ihm (by omega)
    change (highStateAt hn G ω ((r.1 * n + m) + 1) (by nlinarith [r.isLt])).Rstart = _
    dsimp only [highStateAt, highStepUpd]
    have hne : ¬ ((r.1 * n + m) % n + 1 = n) := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]; omega
    simp only [hne, ↓reduceIte]
    split_ifs
    · cases firstAvail _ _ <;> exact hprev
    · exact hprev

/-- Per-vertex compensator lower bound (`ub:eq:sum-availability` + `ub:eq:cover-progress`):
for any left vertex `u` that remains unmatched at termination and still has an unmatched neighbour
`v ∈ R_final` (`G (u, v) = true`), the sum of its conditional probabilities across the `k` rounds is
at least `(1 - e⁻¹) * min 1 (k * t / (X + 1)^{1/k})`, and when `t = 1` it is at least
`k / (X + 1)^{1/k}` (with no truncation or constant loss). -/
theorem highStepComp_vertex_lb {n k t : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (ht : 1 ≤ t)
    (G : BipartiteGraph n) (ω : HighTape n k t) (u v : Fin n)
    (huv : G (u, v) = true)
    (hu_fin : u ∈ (highStateAt hn G ω (k * n) le_rfl).L)
    (hv_fin : v ∈ (highStateAt hn G ω (k * n) le_rfl).R) :
    let X : ℝ := ((highStateAt hn G ω (k * n) le_rfl).M.card : ℝ)
    let contrib : ℝ := ∑ r : Fin k,
      pmfExpect (pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        (highStepVal (k := k) hn G ⟨r.1 * n + u.1, by nlinarith [r.isLt, u.isLt]⟩
          (highStateAt hn G ω (r.1 * n + u.1) (by nlinarith [r.isLt, u.isLt])))
    (1 - (Real.exp 1)⁻¹) * min 1 ((k : ℝ) * (t : ℝ) / (X + 1) ^ ((1 : ℝ) / k)) ≤ contrib ∧
      (t = 1 → (k : ℝ) / (X + 1) ^ ((1 : ℝ) / k) ≤ contrib) := by
  set stFin := highStateAt hn G ω (k * n) le_rfl
  set X : ℝ := (stFin.M.card : ℝ)
  set d : ℕ → ℕ := fun r ↦
    if hr : r ≤ k then leftDegIn G (highStateAt hn G ω (r * n) (by nlinarith)).R u else 0
  have hd_pos : ∀ r : ℕ, r ≤ k → 1 ≤ d r := by
    intro r hr
    simp only [d, hr, ↓reduceDIte, leftDegIn_eq_card]
    have hvR : v ∈ (highStateAt hn G ω (r * n) (by nlinarith)).R :=
      highStateAt_R_anti hn G ω (by nlinarith) le_rfl (by nlinarith) hv_fin
    exact Finset.card_pos.mpr ⟨v, mem_leftNeighborsIn.mpr ⟨hvR, huv⟩⟩
  -- Availability fraction `f r = d_curr(u) / d_r(u)` at step `r * n + u`.
  set f : Fin k → ℝ := fun r ↦
    (leftDegIn G (highStateAt hn G ω (r.1 * n + u.1) (by nlinarith [r.isLt, u.isLt])).R u : ℝ) /
      (d r.1 : ℝ)
  have hf_ratio : ∀ r : Fin k, (d (r.1 + 1) : ℝ) / (d r.1 : ℝ) ≤ f r := by
    intro r
    have hrk : r.1 ≤ k := r.isLt.le
    have hr1k : r.1 + 1 ≤ k := r.isLt
    have hRsub : (highStateAt hn G ω ((r.1 + 1) * n) (by nlinarith)).R ⊆
        (highStateAt hn G ω (r.1 * n + u.1) (by nlinarith [r.isLt, u.isLt])).R :=
      highStateAt_R_anti hn G ω (by nlinarith [r.isLt, u.isLt]) (by nlinarith)
        (by nlinarith [u.isLt])
    have hle_deg : d (r.1 + 1) ≤
        leftDegIn G (highStateAt hn G ω (r.1 * n + u.1) (by nlinarith [r.isLt, u.isLt])).R u := by
      simp only [d, hr1k, ↓reduceDIte]
      exact leftDegIn_mono hRsub u
    exact div_le_div_of_nonneg_right (by exact_mod_cast hle_deg) (Nat.cast_nonneg _)
  have hf_ge0 : ∀ r : Fin k, 0 ≤ f r := fun r ↦ by positivity
  have hf_le1 : ∀ r : Fin k, f r ≤ 1 := by
    intro r
    have hrk : r.1 ≤ k := r.isLt.le
    have hRsub : (highStateAt hn G ω (r.1 * n + u.1) (by nlinarith [r.isLt, u.isLt])).R ⊆
        (highStateAt hn G ω (r.1 * n) (by nlinarith)).R :=
      highStateAt_R_anti hn G ω (by nlinarith) (by nlinarith [r.isLt, u.isLt]) (by omega)
    have hle_deg :
        leftDegIn G (highStateAt hn G ω (r.1 * n + u.1) (by nlinarith [r.isLt, u.isLt])).R u ≤
          d r.1 := by
      simp only [d, hrk, ↓reduceDIte]
      exact leftDegIn_mono hRsub u
    have hdpos : (0 : ℝ) < (d r.1 : ℝ) := by exact_mod_cast hd_pos r.1 hrk
    rw [div_le_one hdpos]
    exact_mod_cast hle_deg
  -- Telescoping product: `∏ r, f r ≥ d_k / d_0 ≥ 1 / (X + 1)`.
  have hprod_ge : (1 : ℝ) / (X + 1) ≤ ∏ r : Fin k, f r := by
    have htel : (d k : ℝ) / (d 0 : ℝ) = ∏ r : Fin k, (d (r.1 + 1) : ℝ) / (d r.1 : ℝ) := by
      have hind : ∀ (m : ℕ) (hm : m ≤ k),
          (d m : ℝ) / (d 0 : ℝ) =
            ∏ r : Fin m, (d (r.1 + 1) : ℝ) / (d r.1 : ℝ) := by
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
      have hRk := (highStateAt_inv hn G ω (k * n) le_rfl).2.2.1
      have hsub : leftNeighborsIn G (highStateAt hn G ω 0 (by omega)).R u ⊆
          leftNeighborsIn G stFin.R u ∪ stFin.M.image Prod.snd := by
        intro w hw
        rw [Finset.mem_union]
        by_cases hwR : w ∈ stFin.R
        · exact Or.inl (mem_leftNeighborsIn.mpr ⟨hwR, (mem_leftNeighborsIn.mp hw).2⟩)
        · right
          rw [hRk, Finset.mem_sdiff] at hwR
          push Not at hwR
          exact hwR (Finset.mem_univ w)
      calc
        (leftNeighborsIn G (highStateAt hn G ω 0 (by omega)).R u).card
            ≤ (leftNeighborsIn G stFin.R u ∪ stFin.M.image Prod.snd).card :=
          Finset.card_le_card hsub
        _ ≤ (leftNeighborsIn G stFin.R u).card + (stFin.M.image Prod.snd).card :=
          Finset.card_union_le _ _
        _ ≤ (leftNeighborsIn G stFin.R u).card + stFin.M.card :=
          Nat.add_le_add_left Finset.card_image_le _
    have hdk_pos : (1 : ℝ) ≤ (d k : ℝ) := by exact_mod_cast hd_pos k le_rfl
    have hd0_pos : (0 : ℝ) < (d 0 : ℝ) := by exact_mod_cast hd_pos 0 (Nat.zero_le k)
    have hratio : (1 : ℝ) / (X + 1) ≤ (d k : ℝ) / (d 0 : ℝ) := by
      have hX0 : (0 : ℝ) ≤ X := by dsimp only [X]; positivity
      have hX1 : (0 : ℝ) < X + 1 := by linarith
      rw [div_le_div_iff₀ hX1 hd0_pos]
      have hdiff_r : (d 0 : ℝ) ≤ (d k : ℝ) + X := by dsimp only [X]; exact_mod_cast hdiff_le
      nlinarith
    calc
      (1 : ℝ) / (X + 1) ≤ (d k : ℝ) / (d 0 : ℝ) := hratio
      _ = ∏ r : Fin k, (d (r.1 + 1) : ℝ) / (d r.1 : ℝ) := htel
      _ ≤ ∏ r : Fin k, f r :=
        Finset.prod_le_prod₀ (fun r _ ↦ by positivity) (fun r _ ↦ hf_ratio r)
  have hsum_f : (k : ℝ) / (X + 1) ^ ((1 : ℝ) / k) ≤ ∑ r : Fin k, f r :=
    sum_availability_ge hk (Nat.cast_nonneg _) f hf_ge0 hprod_ge
  -- Relate each round's conditional probability to `f r`.
  have hterm_eq : ∀ r : Fin k,
      pmfExpect (pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        (highStepVal (k := k) hn G ⟨r.1 * n + u.1, by nlinarith [r.isLt, u.isLt]⟩
          (highStateAt hn G ω (r.1 * n + u.1) (by nlinarith [r.isLt, u.isLt]))) =
      1 - (1 - f r) ^ t := by
    intro r
    have hmod : (r.1 * n + u.1) % n = u.1 := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
    have hu_eq : (⟨(r.1 * n + u.1) % n, Nat.mod_lt _ hn⟩ : Fin n) = u := Fin.ext hmod
    have huL : (⟨(r.1 * n + u.1) % n, Nat.mod_lt _ hn⟩ : Fin n) ∈
        (highStateAt hn G ω (r.1 * n + u.1) (by nlinarith [r.isLt, u.isLt])).L := by
      rw [hu_eq]
      exact highStateAt_L_anti hn G ω (by nlinarith [r.isLt, u.isLt]) le_rfl
        (by nlinarith [r.isLt, u.isLt]) hu_fin
    have hRsub := (highStateAt_inv hn G ω (r.1 * n + u.1) (by nlinarith [r.isLt, u.isLt])).2.2.2.1
    have hRs := highStateAt_Rstart_eq hn G ω r u
    have hne : (leftNeighborsIn G
        (highStateAt hn G ω (r.1 * n + u.1) (by nlinarith [r.isLt, u.isLt])).Rstart
        ⟨(r.1 * n + u.1) % n, Nat.mod_lt _ hn⟩).Nonempty := by
      rw [hu_eq, hRs]
      have hvR : v ∈ (highStateAt hn G ω (r.1 * n) (by nlinarith [r.isLt])).R :=
        highStateAt_R_anti hn G ω (by nlinarith [r.isLt]) le_rfl (by nlinarith [r.isLt]) hv_fin
      exact ⟨v, mem_leftNeighborsIn.mpr ⟨hvR, huv⟩⟩
    rw [highStep_condProb_eq hn G ⟨r.1 * n + u.1, by nlinarith [r.isLt, u.isLt]⟩ _ huL hRsub hne]
    simp only [hu_eq, hRs, f, d, r.isLt.le, ↓reduceDIte]
  simp_rw [hterm_eq]
  constructor
  · calc
      (1 - (Real.exp 1)⁻¹) * min 1 ((k : ℝ) * (t : ℝ) / (X + 1) ^ ((1 : ℝ) / k))
          ≤ (1 - (Real.exp 1)⁻¹) * min 1 (∑ r : Fin k, (t : ℝ) * f r) := by
        refine mul_le_mul_of_nonneg_left (min_le_min_left 1 ?_) ?_
        · rw [← Finset.mul_sum]
          have hmul := mul_le_mul_of_nonneg_left hsum_f (Nat.cast_nonneg t)
          calc
            (k : ℝ) * (t : ℝ) / (X + 1) ^ ((1 : ℝ) / k)
                = (t : ℝ) * ((k : ℝ) / (X + 1) ^ ((1 : ℝ) / k)) := by ring
            _ ≤ (t : ℝ) * ∑ r : Fin k, f r := hmul
        · have : (Real.exp 1)⁻¹ ≤ 1 :=
            inv_le_one_of_one_le₀ (by linarith [Real.add_one_le_exp (1 : ℝ)])
          linarith
      _ ≤ (1 - (Real.exp 1)⁻¹) * ∑ r : Fin k, min 1 ((t : ℝ) * f r) := by
        refine mul_le_mul_of_nonneg_left
          (min_one_sum_le_sum_min_one Finset.univ _ fun r _ ↦ by positivity) ?_
        have : (Real.exp 1)⁻¹ ≤ 1 :=
          inv_le_one_of_one_le₀ (by linarith [Real.add_one_le_exp (1 : ℝ)])
        linarith
      _ = ∑ r : Fin k, (1 - (Real.exp 1)⁻¹) * min 1 ((t : ℝ) * f r) := Finset.mul_sum _ _ _
      _ ≤ ∑ r : Fin k, (1 - (1 - f r) ^ t) :=
        Finset.sum_le_sum fun r _ ↦ one_sub_pow_ge_one_sub_inv_exp_mul_min (hf_ge0 r) (hf_le1 r) ht
  · intro ht1
    subst ht1
    simpa using hsum_f

/-- **Lemma `ub:lem:progress`** (`k-round-ub.tex:209`), high-budget (`q ≥ n`, `t = q / n`) and
one-sample (`t = 1`) forms, plus `ub:eq:cover-progress` for any set `U` of unmatched left vertices
each having an unmatched neighbour at termination. -/
theorem indep_nbr_progress_high {n k t : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) (ht : 1 ≤ t)
    (G : BipartiteGraph n) (ω : HighTape n k t) :
    let X : ℝ := ((highStateAt hn G ω (k * n) le_rfl).M.card : ℝ)
    let A : ℝ := runStepComp
      (fun _ : Fin (k * n) ↦ pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
      (highStepUpd hn G) (highStepVal hn G) (GreedyState.init n) ω
    (1 - (Real.exp 1)⁻¹) * max ((maxMatchingSize G : ℝ) - 2 * X) 0 *
        min 1 ((k : ℝ) * (t : ℝ) / (X + 1) ^ ((1 : ℝ) / k)) ≤ A ∧
      (t = 1 →
        (k : ℝ) * max ((maxMatchingSize G : ℝ) - 2 * X) 0 / (X + 1) ^ ((1 : ℝ) / k) ≤ A) ∧
      (t = 1 → ∀ U : Finset (Fin n),
        (∀ u ∈ U, u ∈ (highStateAt hn G ω (k * n) le_rfl).L ∧
          (leftNeighborsIn G (highStateAt hn G ω (k * n) le_rfl).R u).Nonempty) →
        (k : ℝ) * (U.card : ℝ) / (X + 1) ^ ((1 : ℝ) / k) ≤ A) := by
  classical
  set stFin := highStateAt hn G ω (k * n) le_rfl
  set X : ℝ := (stFin.M.card : ℝ)
  set A : ℝ := runStepComp
    (fun _ : Fin (k * n) ↦ pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
    (highStepUpd hn G) (highStepVal hn G) (GreedyState.init n) ω
  have hA_eq : A = ∑ u : Fin n, ∑ r : Fin k,
      pmfExpect (pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
        (highStepVal (k := k) hn G ⟨r.1 * n + u.1, by nlinarith [r.isLt, u.isLt]⟩
          (highStateAt hn G ω (r.1 * n + u.1) (by nlinarith [r.isLt, u.isLt]))) := by
    dsimp only [A]
    rw [highStepComp_eq_sum]
    rw [Finset.sum_comm]
    let e : Fin k × Fin n ≃ Fin (k * n) :=
      { toFun := fun p ↦ ⟨p.1.1 * n + p.2.1, by nlinarith [p.1.isLt, p.2.isLt]⟩
        invFun := fun j ↦ (⟨j.1 / n, Nat.div_lt_of_lt_mul (by nlinarith [j.isLt])⟩,
          ⟨j.1 % n, Nat.mod_lt j.1 hn⟩)
        left_inv := fun ⟨r, u⟩ ↦ by
          ext
          · dsimp only
            rw [mul_comm r.1 n, Nat.mul_add_div (by omega : 0 < n), Nat.div_eq_of_lt u.isLt]; omega
          · simp [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt u.isLt]
        right_inv := fun j ↦ by
          ext; dsimp only; rw [mul_comm]; exact Nat.div_add_mod j.1 n }
    rw [← Fintype.sum_prod_type', ← Equiv.sum_comp e]
    rfl
  have hterm_nn : ∀ u : Fin n,
      0 ≤ ∑ r : Fin k,
        pmfExpect (pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
          (highStepVal (k := k) hn G ⟨r.1 * n + u.1, by nlinarith [r.isLt, u.isLt]⟩
            (highStateAt hn G ω (r.1 * n + u.1) (by nlinarith [r.isLt, u.isLt]))) := by
    intro u
    refine Finset.sum_nonneg fun r _ ↦ pmfExpect_nonneg _ fun πs ↦ ?_
    unfold highStepVal; dsimp only; split_ifs <;> norm_num
  have hU_lb : ∀ U : Finset (Fin n),
      (∀ u ∈ U, u ∈ stFin.L ∧ (leftNeighborsIn G stFin.R u).Nonempty) →
      (1 - (Real.exp 1)⁻¹) * (U.card : ℝ) *
          min 1 ((k : ℝ) * (t : ℝ) / (X + 1) ^ ((1 : ℝ) / k)) ≤ A ∧
        (t = 1 → (k : ℝ) * (U.card : ℝ) / (X + 1) ^ ((1 : ℝ) / k) ≤ A) := by
    intro U hU
    have hsub : ∑ u ∈ U, ∑ r : Fin k,
        pmfExpect (pi fun _ : Fin t ↦ uniformOfFintype (Equiv.Perm (Fin n)))
          (highStepVal (k := k) hn G ⟨r.1 * n + u.1, by nlinarith [r.isLt, u.isLt]⟩
            (highStateAt hn G ω (r.1 * n + u.1) (by nlinarith [r.isLt, u.isLt]))) ≤ A := by
      rw [hA_eq]
      exact Finset.sum_le_univ_sum_of_nonneg hterm_nn
    constructor
    · calc
        (1 - (Real.exp 1)⁻¹) * (U.card : ℝ) *
            min 1 ((k : ℝ) * (t : ℝ) / (X + 1) ^ ((1 : ℝ) / k))
            = ∑ _u ∈ U, (1 - (Real.exp 1)⁻¹) *
                min 1 ((k : ℝ) * (t : ℝ) / (X + 1) ^ ((1 : ℝ) / k)) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ u ∈ U, ∑ r : Fin k, _ := Finset.sum_le_sum fun u hu ↦ by
          obtain ⟨huL, ⟨v, hv⟩⟩ := hU u hu
          exact (highStepComp_vertex_lb hn hk ht G ω u v
            (mem_leftNeighborsIn.mp hv).2 huL (mem_leftNeighborsIn.mp hv).1).1
        _ ≤ A := hsub
    · intro ht1
      calc
        (k : ℝ) * (U.card : ℝ) / (X + 1) ^ ((1 : ℝ) / k)
            = ∑ _u ∈ U, (k : ℝ) / (X + 1) ^ ((1 : ℝ) / k) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
        _ ≤ ∑ u ∈ U, ∑ r : Fin k, _ := Finset.sum_le_sum fun u hu ↦ by
          obtain ⟨huL, ⟨v, hv⟩⟩ := hU u hu
          exact (highStepComp_vertex_lb hn hk ht G ω u v
            (mem_leftNeighborsIn.mp hv).2 huL (mem_leftNeighborsIn.mp hv).1).2 ht1
        _ ≤ A := hsub
  -- Pick a maximum matching `Mstar` and let `Ustar` be the left endpoints of its surviving edges.
  obtain ⟨Mstar, hMstar, hMstar_card⟩ := exists_isMaxMatching G
  have hinvFin := highStateAt_inv hn G ω (k * n) le_rfl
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
  have hUstar_ok : ∀ u ∈ Ustar, u ∈ stFin.L ∧ (leftNeighborsIn G stFin.R u).Nonempty := by
    intro u hu
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hu
    simp only [surv, Finset.mem_filter] at he
    refine ⟨by rw [hinvFin.2.1, Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, he.2.1⟩,
      ⟨e.2, mem_leftNeighborsIn.mpr
        ⟨by rw [hinvFin.2.2.1, Finset.mem_sdiff]; exact ⟨Finset.mem_univ _, he.2.2⟩,
          hMstar.1.1 e he.1⟩⟩⟩
  have hmain := hU_lb Ustar hUstar_ok
  have he1 : 0 ≤ 1 - (Real.exp 1)⁻¹ := by
    have : (Real.exp 1)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by linarith [Real.add_one_le_exp (1 : ℝ)])
    linarith
  refine ⟨?_, ?_, fun ht1 U hU ↦ (hU_lb U hU).2 ht1⟩
  · calc
      (1 - (Real.exp 1)⁻¹) * max ((maxMatchingSize G : ℝ) - 2 * X) 0 *
          min 1 ((k : ℝ) * (t : ℝ) / (X + 1) ^ ((1 : ℝ) / k))
          ≤ (1 - (Real.exp 1)⁻¹) * (Ustar.card : ℝ) *
              min 1 ((k : ℝ) * (t : ℝ) / (X + 1) ^ ((1 : ℝ) / k)) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hUstar_ge he1) (le_min zero_le_one (by positivity))
      _ ≤ A := hmain.1
  · intro ht1
    calc
      (k : ℝ) * max ((maxMatchingSize G : ℝ) - 2 * X) 0 / (X + 1) ^ ((1 : ℝ) / k)
          ≤ (k : ℝ) * (Ustar.card : ℝ) / (X + 1) ^ ((1 : ℝ) / k) :=
        div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hUstar_ge (Nat.cast_nonneg k))
          (by positivity)
      _ ≤ A := hmain.2 ht1


/-- Unfolding equation for `highStepVal`. -/
theorem highStepVal_eq {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (j : Fin (k * n)) (st : GreedyState n) (πs : Fin t → Equiv.Perm (Fin n)) :
    highStepVal hn G j st πs =
      let u : Fin n := ⟨j.1 % n, Nat.mod_lt j.1 hn⟩
      let samps : Fin t → Option (Fin n) := fun i ↦ sampleNbr G st.Rstart u (πs i)
      if u ∈ st.L ∧ (firstAvail st.R samps).isSome then 1 else 0 := by rfl

/-- Unfolding equation for `highStepUpd`. -/
theorem highStepUpd_eq {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (j : Fin (k * n)) (st : GreedyState n) (πs : Fin t → Equiv.Perm (Fin n)) :
    highStepUpd hn G j st πs =
      let u : Fin n := ⟨j.1 % n, Nat.mod_lt j.1 hn⟩
      let samps : Fin t → Option (Fin n) := fun i ↦ sampleNbr G st.Rstart u (πs i)
      let st' : GreedyState n :=
        if u ∈ st.L then
          match firstAvail st.R samps with
          | some v => ⟨insert (u, v) st.M, st.L.erase u, st.R.erase v, st.Rstart⟩
          | none => st
        else st
      if j.1 % n + 1 = n then ⟨st'.M, st'.L, st'.R, st'.R⟩ else st' := by rfl

/-- At step `0`, `highStateAt` equals `GreedyState.init n`. -/
theorem highStateAt_zero {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : HighTape n k t) (h0 : 0 ≤ k * n) :
    highStateAt hn G ω 0 h0 = GreedyState.init n := by rfl

/-- Recursive step equation for `highStateAt`. -/
theorem highStateAt_succ {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : HighTape n k t) (j : ℕ) (hj : j + 1 ≤ k * n) :
    highStateAt hn G ω (j + 1) hj =
      highStepUpd hn G ⟨j, Nat.lt_of_succ_le hj⟩
        (highStateAt hn G ω j (Nat.le_of_succ_le hj)) (ω ⟨j, Nat.lt_of_succ_le hj⟩) := by rfl

/-- At every step `j`, `L.card + M.card = n` and `R.card + M.card = n`. -/
theorem highStateAt_card_add_M {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : HighTape n k t) {j : ℕ} (hj : j ≤ k * n) :
    (highStateAt hn G ω j hj).L.card + (highStateAt hn G ω j hj).M.card = n ∧
      (highStateAt hn G ω j hj).R.card + (highStateAt hn G ω j hj).M.card = n := by
  have hinv := highStateAt_inv hn G ω j hj
  have hfst : ((highStateAt hn G ω j hj).M.image Prod.fst).card =
      (highStateAt hn G ω j hj).M.card :=
    Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq ↦
      Prod.ext heq (hinv.1.2.1 e₁.1 e₁.2 e₂.2 h₁ (heq ▸ h₂))
  have hsnd : ((highStateAt hn G ω j hj).M.image Prod.snd).card =
      (highStateAt hn G ω j hj).M.card :=
    Finset.card_image_of_injOn fun e₁ h₁ e₂ h₂ heq ↦
      Prod.ext (hinv.1.2.2 e₁.1 e₂.1 e₁.2 h₁ (heq ▸ h₂)) heq
  have hle : (highStateAt hn G ω j hj).M.card ≤ n := by
    rw [← hfst]
    exact (Finset.card_le_univ _).trans (by simp)
  constructor
  · rw [hinv.2.1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hfst]
    omega
  · rw [hinv.2.2.1, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
      Fintype.card_fin, hsnd]
    omega

/-- The matching cardinality of `highStateAt` is monotone in the step index. -/
theorem highStateAt_M_mono {n k t : ℕ} (hn : 1 ≤ n) (G : BipartiteGraph n)
    (ω : HighTape n k t) {j₁ j₂ : ℕ} (h1 : j₁ ≤ k * n) (h2 : j₂ ≤ k * n) (hle : j₁ ≤ j₂) :
    (highStateAt hn G ω j₁ h1).M.card ≤ (highStateAt hn G ω j₂ h2).M.card := by
  have hL := Finset.card_le_card (highStateAt_L_anti hn G ω h1 h2 hle)
  have hc1 := (highStateAt_card_add_M hn G ω h1).1
  have hc2 := (highStateAt_card_add_M hn G ω h2).1
  omega

/-- Underlying randomness distribution of `indepNbrGreedyHigh`. -/
theorem indepNbrGreedyHigh_dist {n k q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q) :
    (indepNbrGreedyHigh (k := k) hn hnq).dist =
      pi fun _ : Fin (k * n) ↦ pi fun _ : Fin (q / n) ↦ uniformOfFintype (Equiv.Perm (Fin n)) := by
  rfl

/-- Underlying deterministic algorithm family of `indepNbrGreedyHigh`. -/
theorem indepNbrGreedyHigh_alg {n k q : ℕ} (hn : 1 ≤ n) (hnq : n ≤ q)
    (ω : HighTape n k (q / n)) :
    (indepNbrGreedyHigh (k := k) hn hnq).alg ω =
      (highDetAlgCore hn ω k 0 (Nat.zero_add k) (GreedyState.init n)).weakenBudget
        (Nat.mul_div_le q n) := by
  rfl

end IndepNbrGreedyHigh

end Papers.arxiv_2610_18777
