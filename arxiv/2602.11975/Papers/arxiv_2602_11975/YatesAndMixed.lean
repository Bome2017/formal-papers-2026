module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cornelius Brand, Radu Curticapean, Petteri
   Kaski, Baitian Li, Ian Orzel, Tim Seppelt, Jiaheng Wang, "Beyond Bilinear Complexity: What
   Works and What Breaks with Many Modes?", arXiv:2602.11975, https://arxiv.org/abs/2602.11975.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_11975.CircuitBasics

import CslibFrontier.Computability.Circuit.Arithmetic.Synthesis
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Rat.Defs
import Mathlib.Tactic

/-!
# Cslib Circuit Bridge, Yates's Algorithm, and Mixed Rank–Circuit Bounds

This module bridges weighted-wire arithmetic circuits to `Cslib.Circuits.Arithmetic.ComputedWithin`,
formalizes generalized Yates's algorithm (`thm:yates`), proves the Appendix B closure properties
(`fact:res-submult-circuit` and `fact:submult-montone`), and establishes the mixed rank–circuit
bounds (`lem:rank_and_circuit` and `thm:circuit-and-rank`).
-/

public section

namespace Papers.arxiv_2602_11975

open scoped BigOperators Topology
open Finset Filter

/-! ### Bridge to `Cslib.Circuits.Arithmetic.ComputedWithin` -/

/-- Convert a weighted-wire `ArithCircuit F σ` to a `Cslib.Circuits.Arithmetic.ComputedWithin`
bound of `5 * C.size + 2` nodes. -/
theorem ArithCircuit.to_computedWithin {F σ : Type*} [CommSemiring F]
    (C : ArithCircuit F σ) :
    Cslib.Circuits.Arithmetic.ComputedWithin C.eval (5 * C.size + 2) := by
  classical
  -- Define reachable gates from `C.output` via backward reachability in the DAG.
  let preds : Fin C.numGates → List (Fin C.numGates) := fun i =>
    match C.gates i with
    | .input _ => []
    | .const _ => []
    | .add ws => ws.map fun p => ⟨p.1.1, Nat.lt_trans p.1.2 i.2⟩
    | .mul ws => ws.map fun p => ⟨p.1.1, Nat.lt_trans p.1.2 i.2⟩
  -- Build reachable set by iterating downward `C.numGates` times starting from `{C.output}`.
  let step : Finset (Fin C.numGates) → Finset (Fin C.numGates) := fun S =>
    S ∪ S.biUnion fun i => (preds i).toFinset
  let R : Finset (Fin C.numGates) := Nat.iterate step C.numGates {C.output}
  have hstep_mono : ∀ S, S ⊆ step S := fun _ => Finset.subset_union_left
  have hOut_R : C.output ∈ R := by
    have hinc : ∀ n, ({C.output} : Finset (Fin C.numGates)) ⊆ Nat.iterate step n {C.output} := by
      intro n; induction n with
      | zero => exact Subset.rfl
      | succ n ih => rw [Function.iterate_succ_apply']; exact ih.trans (hstep_mono _)
    exact hinc C.numGates (Finset.mem_singleton_self _)
  -- `step` reaches a fixed point in `≤ C.numGates` steps because `|R| ≤ numGates`.
  have hR_closed : ∀ i ∈ R, ∀ j ∈ preds i, j ∈ R := by
    -- By pigeonhole on `Finset (Fin C.numGates)`, `iter k` stabilizes by `k = C.numGates`!
    have hstab : step R = R := by
      -- Either `iter (k+1) = iter k` for some `k < C.numGates`, or `card (iter k) ≥ k + 1`!
      by_contra hne
      have hstrict : ∀ k ≤ C.numGates,
          k + 1 ≤ (Nat.iterate step k {C.output}).card := by
        intro k hk
        induction k with
        | zero => simp
        | succ k ih =>
          have hne_k : Nat.iterate step k {C.output} ≠ Nat.iterate step (k + 1) {C.output} := by
            intro heq
            have hfix : ∀ m, Nat.iterate step (k + m) {C.output} =
                Nat.iterate step k {C.output} := by
              intro m; induction m with
              | zero => simp
              | succ m ihm =>
                rw [← Nat.add_assoc, Function.iterate_succ_apply', ihm]
                simpa [Function.iterate_succ_apply'] using heq.symm
            have h1 := hfix (C.numGates - k)
            have h2 := hfix (C.numGates + 1 - k)
            rw [Nat.add_sub_cancel' (by omega)] at h1
            rw [Nat.add_sub_cancel' (by omega)] at h2
            rw [Function.iterate_succ_apply'] at h2
            exact hne (h2.trans h1.symm)
          have hsub : Nat.iterate step k {C.output} ⊂ Nat.iterate step (k + 1) {C.output} :=
            Finset.ssubset_iff_subset_ne.mpr
              ⟨by rw [Function.iterate_succ_apply']; exact hstep_mono _, hne_k⟩
          have hlt := Finset.card_lt_card hsub
          have := ih (by omega)
          omega
      have hbig : C.numGates + 1 ≤ R.card := hstrict C.numGates le_rfl
      have hle : R.card ≤ C.numGates := by
        simpa [Fintype.card_fin] using Finset.card_le_univ R
      omega
    intro i hi j hj
    rw [← hstab]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hi, List.mem_toFinset.mpr hj⟩)
  have hiter_sub : ∀ m ≤ C.numGates, Nat.iterate step m {C.output} ⊆ R := by
    intro m hm
    have hmono : ∀ a b, a ≤ b → Nat.iterate step a {C.output} ⊆ Nat.iterate step b {C.output} := by
      intro a b hab
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hab
      induction d with
      | zero => exact Finset.Subset.rfl
      | succ d ih =>
        rw [← Nat.add_assoc, Function.iterate_succ_apply']
        exact (ih (Nat.le_add_right a d)).trans (hstep_mono _)
    exact hmono m C.numGates hm
  -- Every `j ∈ R \ {C.output}` is in `preds i` for some `i ∈ R`, so `R.card ≤ C.size + 1`!
  have hR_card : R.card ≤ C.size + 1 := by
    have hind : ∀ n ≤ C.numGates, Nat.iterate step n {C.output} ⊆
        insert C.output (R.biUnion fun i => (preds i).toFinset) := by
      intro n hn
      induction n with
      | zero => simp
      | succ n ih =>
        rw [Function.iterate_succ_apply']
        intro j hj
        rcases Finset.mem_union.mp hj with hj1 | hj2
        · exact ih (Nat.le_of_succ_le hn) hj1
        · rcases Finset.mem_biUnion.mp hj2 with ⟨i, hi, hji⟩
          have hiR : i ∈ R := hiter_sub n (Nat.le_of_succ_le hn) hi
          exact Finset.mem_insert_of_mem (Finset.mem_biUnion.mpr ⟨i, hiR, hji⟩)
    have hsub := hind C.numGates le_rfl
    have hlen : ∀ i, (preds i).length = (C.gates i).wireCount := by
      intro i; cases hg : C.gates i <;> simp [preds, hg]
    calc R.card
        ≤ (insert C.output (R.biUnion fun i => (preds i).toFinset)).card := Finset.card_le_card hsub
      _ ≤ (R.biUnion fun i => (preds i).toFinset).card + 1 := Finset.card_insert_le _ _
      _ ≤ (∑ i ∈ R, (preds i).toFinset.card) + 1 :=
          Nat.add_le_add_right Finset.card_biUnion_le 1
      _ ≤ (∑ i ∈ R, (preds i).length) + 1 :=
          Nat.add_le_add_right (Finset.sum_le_sum fun i _ => List.toFinset_card_le _) 1
      _ ≤ (∑ i : Fin C.numGates, (preds i).length) + 1 :=
          Nat.add_le_add_right (Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _) 1
      _ = C.size + 1 := by simp [ArithCircuit.size_eq_sum, hlen]
  -- Enumerate the input gates in `R`.
  let inGates : Finset (Fin C.numGates) := R.filter fun i => ∃ x, C.gates i = .input x
  let n : ℕ := inGates.card
  let eIn : inGates ≃ Fin n :=
    (Fintype.equivFin inGates).trans (finCongr (Fintype.card_coe inGates))
  let xIn : Fin n → σ := fun k =>
    Classical.choose (Finset.mem_filter.mp (eIn.symm k).2).2
  have hxIn : ∀ k : Fin n, C.gates (eIn.symm k).1 = .input (xIn k) := fun k =>
    Classical.choose_spec (Finset.mem_filter.mp (eIn.symm k).2).2
  let M := MvPolynomial (Fin n) F
  let I := Cslib.Circuits.arithInterpretationWith F (MvPolynomial.C : F → M)
  -- Evaluate each gate `i` as a function `(Fin n → M) → M`.
  let evalFunAux : ∀ (i : ℕ), i < C.numGates → (Fin n → M) → M :=
    WellFounded.fix Nat.lt_wfRel.wf fun i ih hi z =>
      match hgi : C.gates ⟨i, hi⟩ with
      | .input x =>
        if hmem : (⟨i, hi⟩ : Fin C.numGates) ∈ inGates then
          z (eIn ⟨⟨i, hi⟩, hmem⟩)
        else 0
      | .const c => MvPolynomial.C c
      | .add ws =>
        (ws.map fun p => MvPolynomial.C p.2 * ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hi) z).sum
      | .mul ws =>
        (ws.map fun p => MvPolynomial.C p.2 * ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hi) z).prod
  let evalFun : Fin C.numGates → (Fin n → M) → M := fun i => evalFunAux i.1 i.2
  have hevalFun_eq : ∀ (i : Fin C.numGates) (z : Fin n → M),
      evalFun i z =
        match C.gates i with
        | .input _ => if hmem : i ∈ inGates then z (eIn ⟨i, hmem⟩) else 0
        | .const c => MvPolynomial.C c
        | .add ws => (ws.map fun p =>
            MvPolynomial.C p.2 * evalFun ⟨p.1.1, Nat.lt_trans p.1.2 i.2⟩ z).sum
        | .mul ws => (ws.map fun p =>
            MvPolynomial.C p.2 * evalFun ⟨p.1.1, Nat.lt_trans p.1.2 i.2⟩ z).prod := by
    intro ⟨i, hi⟩ z
    dsimp only [evalFun, evalFunAux]
    rw [WellFounded.fix_eq]
    cases C.gates ⟨i, hi⟩ <;> rfl
  -- Synthesize all `evalFun i` for `i ∈ R` with `i.1 < t` by induction on `t`.
  have hListAdd : ∀ (S : Set ((Fin n → M) → M)) (l : List (((Fin n → M) → M) × F)),
      (∀ p ∈ l, p.1 ∈ S) →
      Cslib.Circuits.Synthesis I S
        {fun z => (l.map fun p => MvPolynomial.C p.2 * p.1 z).sum} (1 + 3 * l.length) := by
    intro S l hl
    induction l with
    | nil =>
      simpa using Cslib.Circuits.Synthesis.arith_const (K := F) (n := n) (R := M)
        (constant := MvPolynomial.C) (s := S) (0 : F)
    | cons p ps ih =>
      have hps := ih fun q hq => hl q (List.mem_cons_of_mem p hq)
      have hp1 : Cslib.Circuits.Synthesis I S {fun z => MvPolynomial.C p.2 * p.1 z} 2 := by
        simpa using Cslib.Circuits.Synthesis.combine
          (Cslib.Circuits.Synthesis.arith_const (K := F) (n := n) (R := M)
            (constant := MvPolynomial.C) (s := S) p.2)
          (Cslib.Circuits.Synthesis.of_mem (I := I) (hl p List.mem_cons_self))
          (Cslib.Circuits.Synthesis.arith_mul (Set.mem_insert _ _)
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hcomb := Cslib.Circuits.Synthesis.combine hp1 hps
        (Cslib.Circuits.Synthesis.arith_add (Set.mem_insert _ _)
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      simp only [List.map_cons, List.sum_cons]
      refine hcomb.mono Set.Subset.rfl Set.Subset.rfl ?_
      simp [List.length_cons]
      omega
  have hListMul : ∀ (S : Set ((Fin n → M) → M)) (l : List (((Fin n → M) → M) × F)),
      (∀ p ∈ l, p.1 ∈ S) →
      Cslib.Circuits.Synthesis I S
        {fun z => (l.map fun p => MvPolynomial.C p.2 * p.1 z).prod} (1 + 3 * l.length) := by
    intro S l hl
    induction l with
    | nil =>
      simpa using Cslib.Circuits.Synthesis.arith_const (K := F) (n := n) (R := M)
        (constant := MvPolynomial.C) (s := S) (1 : F)
    | cons p ps ih =>
      have hps := ih fun q hq => hl q (List.mem_cons_of_mem p hq)
      have hp1 : Cslib.Circuits.Synthesis I S {fun z => MvPolynomial.C p.2 * p.1 z} 2 := by
        simpa using Cslib.Circuits.Synthesis.combine
          (Cslib.Circuits.Synthesis.arith_const (K := F) (n := n) (R := M)
            (constant := MvPolynomial.C) (s := S) p.2)
          (Cslib.Circuits.Synthesis.of_mem (I := I) (hl p List.mem_cons_self))
          (Cslib.Circuits.Synthesis.arith_mul (Set.mem_insert _ _)
            (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      have hcomb := Cslib.Circuits.Synthesis.combine hp1 hps
        (Cslib.Circuits.Synthesis.arith_mul (Set.mem_insert _ _)
          (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      simp only [List.map_cons, List.prod_cons]
      refine hcomb.mono Set.Subset.rfl Set.Subset.rfl ?_
      simp [List.length_cons]
      omega
  have hStage : ∀ t ≤ C.numGates,
      Cslib.Circuits.Synthesis I (Cslib.Circuits.inputs n)
        (evalFun '' {i : Fin C.numGates | i ∈ R ∧ i.1 < t})
        (∑ i ∈ R.filter (fun j => j.1 < t), (1 + 3 * (C.gates i).wireCount)) := by
    intro t ht
    induction t with
    | zero =>
      have hemp : (evalFun '' {i : Fin C.numGates | i ∈ R ∧ i.1 < 0}) = ∅ := by
        ext f; simp
      rw [hemp]
      exact (Cslib.Circuits.Synthesis.of_subset (I := I) (Set.empty_subset _)).mono
        Set.Subset.rfl Set.Subset.rfl (Nat.zero_le _)
    | succ t ih =>
      have ih' := ih (Nat.le_of_succ_le ht)
      let cur : Fin C.numGates := ⟨t, ht⟩
      let S_prev : Set ((Fin n → M) → M) :=
        Cslib.Circuits.inputs n ∪ evalFun '' {i : Fin C.numGates | i ∈ R ∧ i.1 < t}
      by_cases hcur : cur ∈ R
      · have hfilt : R.filter (fun j => j.1 < t + 1) =
            insert cur (R.filter (fun j => j.1 < t)) := by
          ext j; simp only [Finset.mem_filter, Finset.mem_insert, cur]
          constructor
          · rintro ⟨hjR, hjlt⟩
            by_cases hje : j.1 = t
            · exact Or.inl (Fin.ext hje)
            · exact Or.inr ⟨hjR, by omega⟩
          · rintro (rfl | ⟨hjR, hjlt⟩)
            · exact ⟨hcur, Nat.lt_succ_self t⟩
            · exact ⟨hjR, by omega⟩
        have hnotmem : cur ∉ R.filter (fun j => j.1 < t) := by
          simp [cur]
        rw [hfilt, Finset.sum_insert hnotmem, add_comm]
        have hStep : Cslib.Circuits.Synthesis I S_prev {evalFun cur}
            (1 + 3 * (C.gates cur).wireCount) := by
          cases hgc : C.gates cur with
          | input x =>
            have hmemIn : cur ∈ inGates := Finset.mem_filter.mpr ⟨hcur, x, hgc⟩
            have heqF : evalFun cur = fun z => z (eIn ⟨cur, hmemIn⟩) := by
              funext z; rw [hevalFun_eq, hgc]; simp [hmemIn]
            rw [heqF]
            exact (Cslib.Circuits.Synthesis.of_mem (I := I)
              (Set.mem_union_left _
                (Set.mem_range.mpr ⟨eIn ⟨cur, hmemIn⟩, rfl⟩))).mono
              Set.Subset.rfl Set.Subset.rfl (by simp)
          | const c =>
            have heqF : evalFun cur = fun _ => MvPolynomial.C c := by
              funext z; rw [hevalFun_eq, hgc]
            rw [heqF]
            exact (Cslib.Circuits.Synthesis.arith_const c).mono Set.Subset.rfl Set.Subset.rfl
              (by simp)
          | add ws =>
            have heqF : evalFun cur = fun z =>
                ((ws.map fun p => (evalFun ⟨p.1.1, Nat.lt_trans p.1.2 cur.2⟩, p.2)).map
                  fun q => MvPolynomial.C q.2 * q.1 z).sum := by
              funext z; rw [hevalFun_eq, hgc, List.map_map]; rfl
            rw [heqF]
            have hlenW : (ws.map fun p =>
                (evalFun ⟨p.1.1, Nat.lt_trans p.1.2 cur.2⟩, p.2)).length = ws.length :=
              List.length_map _
            simpa [hlenW] using hListAdd S_prev
              (ws.map fun p => (evalFun ⟨p.1.1, Nat.lt_trans p.1.2 cur.2⟩, p.2))
              (fun q hq => by
                rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
                refine Set.mem_union_right _ ⟨⟨p.1.1, Nat.lt_trans p.1.2 cur.2⟩, ⟨?_, p.1.2⟩, rfl⟩
                exact hR_closed cur hcur _ (by
                  dsimp only [preds]; rw [hgc]; exact List.mem_map.mpr ⟨p, hp, rfl⟩))
          | mul ws =>
            have heqF : evalFun cur = fun z =>
                ((ws.map fun p => (evalFun ⟨p.1.1, Nat.lt_trans p.1.2 cur.2⟩, p.2)).map
                  fun q => MvPolynomial.C q.2 * q.1 z).prod := by
              funext z; rw [hevalFun_eq, hgc, List.map_map]; rfl
            rw [heqF]
            have hlenW : (ws.map fun p =>
                (evalFun ⟨p.1.1, Nat.lt_trans p.1.2 cur.2⟩, p.2)).length = ws.length :=
              List.length_map _
            simpa [hlenW] using hListMul S_prev
              (ws.map fun p => (evalFun ⟨p.1.1, Nat.lt_trans p.1.2 cur.2⟩, p.2))
              (fun q hq => by
                rcases List.mem_map.mp hq with ⟨p, hp, rfl⟩
                refine Set.mem_union_right _ ⟨⟨p.1.1, Nat.lt_trans p.1.2 cur.2⟩, ⟨?_, p.1.2⟩, rfl⟩
                exact hR_closed cur hcur _ (by
                  dsimp only [preds]; rw [hgc]; exact List.mem_map.mpr ⟨p, hp, rfl⟩))
        have hKeep : Cslib.Circuits.Synthesis I S_prev
            (evalFun '' {i : Fin C.numGates | i ∈ R ∧ i.1 < t}) 0 :=
          Cslib.Circuits.Synthesis.of_subset Set.subset_union_right
        have hUnion := Cslib.Circuits.Synthesis.union hKeep hStep
        rw [zero_add] at hUnion
        refine (ih'.trans hUnion).mono Set.Subset.rfl ?_ (by omega)
        rintro f ⟨j, ⟨hjR, hjlt⟩, rfl⟩
        by_cases hje : j.1 = t
        · exact Set.mem_union_right _ (by rw [(Fin.ext hje : j = cur)]; rfl)
        · exact Set.mem_union_left _ ⟨j, ⟨hjR, by omega⟩, rfl⟩
      · have hfilt : R.filter (fun j => j.1 < t + 1) = R.filter (fun j => j.1 < t) := by
          ext j; simp only [Finset.mem_filter]
          constructor
          · rintro ⟨hjR, hjlt⟩
            refine ⟨hjR, ?_⟩
            by_contra hge
            have hjc : j = cur := Fin.ext (by dsimp [cur]; omega)
            exact hcur (hjc ▸ hjR)
          · rintro ⟨hjR, hjlt⟩; exact ⟨hjR, by omega⟩
        rw [hfilt]
        refine ih'.mono Set.Subset.rfl ?_ le_rfl
        rintro f ⟨j, ⟨hjR, hjlt⟩, rfl⟩
        refine ⟨j, ⟨hjR, ?_⟩, rfl⟩
        by_contra hge
        have hjc : j = cur := Fin.ext (by dsimp [cur]; omega)
        exact hcur (hjc ▸ hjR)
  have hOutSynth : Cslib.Circuits.Synthesis I (Cslib.Circuits.inputs n) {evalFun C.output}
      (R.card + 3 * C.size) := by
    have hAll := hStage C.numGates le_rfl
    have hmemOut : evalFun C.output ∈
        evalFun '' {i : Fin C.numGates | i ∈ R ∧ i.1 < C.numGates} :=
      ⟨C.output, ⟨hOut_R, C.output.2⟩, rfl⟩
    refine hAll.mono Set.Subset.rfl (Set.singleton_subset_iff.mpr hmemOut) ?_
    have hfilt : R.filter (fun j => j.1 < C.numGates) = R := by
      ext j; simp
    rw [hfilt, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one, ← Finset.mul_sum]
    refine Nat.add_le_add_left (Nat.mul_le_mul_left 3 ?_) _
    exact Finset.sum_le_univ_sum_of_nonneg fun _ => Nat.zero_le _
  obtain ⟨c, hcComp, hcSize⟩ := hOutSynth.exists_circuit
  have hcPoly : c.polynomial 0 = evalFun C.output MvPolynomial.X := by
    exact congrFun (hcComp MvPolynomial.X) 0
  have hRename : ∀ (i : ℕ) (hi : i < C.numGates), (⟨i, hi⟩ : Fin C.numGates) ∈ R →
      MvPolynomial.rename xIn (evalFun ⟨i, hi⟩ MvPolynomial.X) = C.evalGate ⟨i, hi⟩ := by
    intro i
    induction i using Nat.strongRecOn with
    | ind i ih =>
      intro hi hiR
      rw [hevalFun_eq]
      cases hgi : C.gates ⟨i, hi⟩ with
      | input x =>
        have hmemIn : (⟨i, hi⟩ : Fin C.numGates) ∈ inGates :=
          Finset.mem_filter.mpr ⟨hiR, x, hgi⟩
        simp only [hmemIn, ↓reduceDIte, MvPolynomial.rename_X]
        rw [ArithCircuit.evalGate_input C _ hgi]
        have hxEq := hxIn (eIn ⟨⟨i, hi⟩, hmemIn⟩)
        rw [Equiv.symm_apply_apply] at hxEq
        rw [hgi] at hxEq
        exact congrArg MvPolynomial.X (ArithGate.input.inj hxEq).symm
      | const a =>
        rw [ArithCircuit.evalGate_const C _ hgi]
        simp
      | add ws =>
        rw [ArithCircuit.evalGate_add C _ hgi, map_list_sum, List.map_map]
        congr 1
        refine List.map_congr_left fun p hp => ?_
        simp only [Function.comp_apply, map_mul, MvPolynomial.rename_C]
        have hpR : ⟨p.1.1, Nat.lt_trans p.1.2 hi⟩ ∈ R :=
          hR_closed ⟨i, hi⟩ hiR _
            (by dsimp only [preds]; rw [hgi]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
        rw [ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hi) hpR]
      | mul ws =>
        rw [ArithCircuit.evalGate_mul C _ hgi, map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun p hp => ?_
        simp only [Function.comp_apply, map_mul, MvPolynomial.rename_C]
        have hpR : ⟨p.1.1, Nat.lt_trans p.1.2 hi⟩ ∈ R :=
          hR_closed ⟨i, hi⟩ hiR _
            (by dsimp only [preds]; rw [hgi]; exact List.mem_map.mpr ⟨p, hp, rfl⟩)
        rw [ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hi) hpR]
  refine ⟨n, xIn, c, ?_, ?_⟩
  · have hn_le : n ≤ R.card := Finset.card_filter_le _ _
    omega
  · rw [hcPoly]
    exact hRename C.output.1 C.output.2 hOut_R

/-! ### Generalized Yates's algorithm (`eq:yates-bound`, `thm:yates`) -/

/-- Yates's linear-layer DAG: given linear maps `L : Y → X → F`, constructs a multi-output DAG
of size `≤ k * |X| * (max |X| |Y|)^k` on input variables `Fin k → X` computing all `|Y|^k`
tensor-product linear forms `y ↦ ∑ x : Fin k → X, (∏ t, L (y t) (x t)) * X x`. -/
theorem exists_yates_linear_dag {F X Y : Type*} [CommSemiring F]
    [Fintype X] [Fintype Y]
    (L : Y → X → F) (k : ℕ) :
    ∃ (D : ArithDAG F (Fin k → X)) (out : (Fin k → Y) → Fin D.numGates),
      D.size ≤ k * Fintype.card X * (max (Fintype.card X) (Fintype.card Y)) ^ k ∧
      ∀ y : Fin k → Y,
        D.evalGate (out y) =
          ∑ x : Fin k → X, MvPolynomial.C (∏ t : Fin k, L (y t) (x t)) * MvPolynomial.X x := by
  classical
  have hstage : ∀ (q : ℕ) (hq : q ≤ k),
      ∃ (D : ArithDAG F (Fin k → X))
        (gate : (Fin q → Y) → (Fin (k - q) → X) → Fin D.numGates),
        D.size ≤ q * Fintype.card X * (max (Fintype.card X) (Fintype.card Y)) ^ k ∧
        ∀ (i : Fin q → Y) (h : Fin (k - q) → X),
          D.evalGate (gate i h) =
            ∑ p : Fin q → X,
              MvPolynomial.C (∏ t : Fin q, L (i t) (p t)) *
                MvPolynomial.X (fun s : Fin k =>
                  if hs : s.1 < q then p ⟨s.1, hs⟩ else h ⟨s.1 - q, by omega⟩) := by
    intro q
    induction q with
    | zero =>
      intro _
      let eX := Fintype.equivFin (Fin k → X)
      let D₀ : ArithDAG F (Fin k → X) :=
        { numGates := Fintype.card (Fin k → X)
          gates := fun idx => .input (eX.symm idx) }
      refine ⟨D₀, fun _ h => eX (fun s => h ⟨s.1, by omega⟩), ?_, ?_⟩
      · have hsz : D₀.size = 0 := by simp [ArithDAG.size_eq_sum, D₀]
        omega
      · intro i h
        have huniq : (Finset.univ : Finset (Fin 0 → X)) = {Fin.elim0} := by
          ext f; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
          funext s; exact Fin.elim0 s
        rw [huniq, Finset.sum_singleton]
        have hev : D₀.evalGate (eX (fun s => h ⟨s.1, by omega⟩)) =
            MvPolynomial.X (fun s => h ⟨s.1, by omega⟩) := by
          simpa [D₀] using ArithDAG.evalGate_input D₀ (eX (fun s => h ⟨s.1, by omega⟩)) rfl
        rw [hev]
        simp only [Finset.univ_eq_empty, Finset.prod_empty, map_one, one_mul]
        congr 1
    | succ q ih =>
      intro hq
      obtain ⟨D_prev, gate_prev, hsz_prev, hev_prev⟩ := ih (Nat.le_of_succ_le hq)
      let pairs := (Fin (q + 1) → Y) × (Fin (k - (q + 1)) → X)
      let eP := Fintype.equivFin pairs
      let m := Fintype.card pairs
      let D_new : ArithDAG F (Fin k → X) :=
        { numGates := D_prev.numGates + m
          gates := fun idx =>
            if hlt : idx.1 < D_prev.numGates then
              D_prev.gates ⟨idx.1, hlt⟩
            else
              let p_idx : Fin m := ⟨idx.1 - D_prev.numGates, by omega⟩
              let ih_pair := eP.symm p_idx
              let i_cur : Fin (q + 1) → Y := ih_pair.1
              let h_cur : Fin (k - (q + 1)) → X := ih_pair.2
              let i_prev : Fin q → Y := fun t => i_cur t.castSucc
              let mkH : X → (Fin (k - q) → X) := fun x s =>
                if hs : s.1 = 0 then x else h_cur ⟨s.1 - 1, by omega⟩
              .add ((Finset.univ : Finset X).toList.map fun x =>
                (⟨(gate_prev i_prev (mkH x)).1,
                  Nat.lt_of_lt_of_le (gate_prev i_prev (mkH x)).2 (by omega)⟩,
                 L (i_cur (Fin.last q)) x)) }
      refine ⟨D_new,
        fun i h => ⟨D_prev.numGates + (eP (i, h)).1,
          Nat.add_lt_add_left (eP (i, h)).2 D_prev.numGates⟩, ?_, ?_⟩
      · have hsz : D_new.size = D_prev.size + m * Fintype.card X := by
          change (∑ idx : Fin (D_prev.numGates + m), (D_new.gates idx).wireCount) = _
          rw [Fin.sum_univ_add]
          congr 1
          · refine Finset.sum_congr rfl fun j _ => ?_
            simp [D_new, j.2]
          · have hterm : ∀ j : Fin m,
                (D_new.gates (Fin.natAdd D_prev.numGates j)).wireCount = Fintype.card X := by
              intro j
              have hnot : ¬ D_prev.numGates + j.1 < D_prev.numGates := by omega
              simp [D_new, hnot]
            calc ∑ j : Fin m, (D_new.gates (Fin.natAdd D_prev.numGates j)).wireCount
                = ∑ _j : Fin m, Fintype.card X := Finset.sum_congr rfl fun j _ => hterm j
              _ = m * Fintype.card X := by simp
        have hm_le : m ≤ (max (Fintype.card X) (Fintype.card Y)) ^ k := by
          have hm : m = Fintype.card Y ^ (q + 1) * Fintype.card X ^ (k - (q + 1)) := by
            simp [m, pairs, Fintype.card_prod, Fintype.card_fin]
          rw [hm]
          calc Fintype.card Y ^ (q + 1) * Fintype.card X ^ (k - (q + 1))
              ≤ (max (Fintype.card X) (Fintype.card Y)) ^ (q + 1) *
                  (max (Fintype.card X) (Fintype.card Y)) ^ (k - (q + 1)) :=
                Nat.mul_le_mul (Nat.pow_le_pow_left (le_max_right _ _) _)
                  (Nat.pow_le_pow_left (le_max_left _ _) _)
            _ = (max (Fintype.card X) (Fintype.card Y)) ^ ((q + 1) + (k - (q + 1))) :=
                (pow_add _ _ _).symm
            _ = (max (Fintype.card X) (Fintype.card Y)) ^ k := by rw [Nat.add_sub_of_le hq]
        rw [hsz]
        calc D_prev.size + m * Fintype.card X
            ≤ q * Fintype.card X * (max (Fintype.card X) (Fintype.card Y)) ^ k +
                (max (Fintype.card X) (Fintype.card Y)) ^ k * Fintype.card X :=
              Nat.add_le_add hsz_prev (Nat.mul_le_mul_right _ hm_le)
          _ = (q + 1) * Fintype.card X * (max (Fintype.card X) (Fintype.card Y)) ^ k := by ring
      · have hprev_eq : ∀ (j : ℕ) (hj : j < D_prev.numGates),
            D_new.evalGate ⟨j, Nat.lt_add_right m hj⟩ = D_prev.evalGate ⟨j, hj⟩ := by
          intro j
          induction j using Nat.strongRecOn with
          | ind j ihj =>
            intro hj
            have hgate : D_new.gates ⟨j, Nat.lt_add_right m hj⟩ = D_prev.gates ⟨j, hj⟩ := by
              simp [D_new, hj]
            cases hg : D_prev.gates ⟨j, hj⟩ with
            | input x =>
              rw [ArithDAG.evalGate_input _ _ (hgate.trans hg), ArithDAG.evalGate_input _ _ hg]
            | const c =>
              rw [ArithDAG.evalGate_const _ _ (hgate.trans hg), ArithDAG.evalGate_const _ _ hg]
            | add ws =>
              rw [ArithDAG.evalGate_add _ _ (hgate.trans hg), ArithDAG.evalGate_add _ _ hg]
              congr 1
              refine List.map_congr_left fun p _ =>
                congrArg (MvPolynomial.C p.2 * ·) (ihj p.1.1 p.1.2 (Nat.lt_trans p.1.2 hj))
            | mul ws =>
              rw [ArithDAG.evalGate_mul _ _ (hgate.trans hg), ArithDAG.evalGate_mul _ _ hg]
              congr 1
              refine List.map_congr_left fun p _ =>
                congrArg (MvPolynomial.C p.2 * ·) (ihj p.1.1 p.1.2 (Nat.lt_trans p.1.2 hj))
        intro i h
        let curIdx : Fin D_new.numGates :=
          ⟨D_prev.numGates + (eP (i, h)).1, Nat.add_lt_add_left (eP (i, h)).2 D_prev.numGates⟩
        have hnot : ¬ D_prev.numGates + (eP (i, h)).1 < D_prev.numGates := by omega
        have hpair : eP.symm ⟨D_prev.numGates + (eP (i, h)).1 - D_prev.numGates, by omega⟩ =
            (i, h) := by
          have : (⟨D_prev.numGates + (eP (i, h)).1 - D_prev.numGates, by omega⟩ : Fin m) =
              eP (i, h) := Fin.ext (Nat.add_sub_cancel_left _ _)
          rw [this, Equiv.symm_apply_apply]
        have hgateCur : D_new.gates curIdx =
            .add ((Finset.univ : Finset X).toList.map fun x =>
              (⟨(gate_prev (fun t => i t.castSucc)
                  (fun s => if hs : s.1 = 0 then x else h ⟨s.1 - 1, by omega⟩)).1,
                Nat.lt_of_lt_of_le (gate_prev _ _).2 (Nat.le_add_right _ _)⟩,
               L (i (Fin.last q)) x)) := by
          simp only [D_new, curIdx, hnot, ↓reduceDIte, hpair]
        rw [ArithDAG.evalGate_add D_new curIdx hgateCur, List.map_map]
        have hsumToList : ∀ f : X → MvPolynomial (Fin k → X) F,
            ((Finset.univ : Finset X).toList.map f).sum = ∑ x : X, f x := fun f => by
          rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
        dsimp only [Function.comp_def]
        rw [hsumToList]
        have hprev_apply : ∀ x : X,
            D_new.evalGate ⟨(gate_prev (fun t => i t.castSucc)
              (fun s => if hs : s.1 = 0 then x else h ⟨s.1 - 1, by omega⟩)).1,
              Nat.lt_trans (Nat.lt_of_lt_of_le (gate_prev _ _).2 (Nat.le_add_right _ _))
                curIdx.2⟩ =
            D_prev.evalGate (gate_prev (fun t => i t.castSucc)
              (fun s => if hs : s.1 = 0 then x else h ⟨s.1 - 1, by omega⟩)) := fun x =>
          hprev_eq _ (gate_prev _ _).2
        simp_rw [hprev_apply, hev_prev, Finset.mul_sum]
        let eFin : (X × (Fin q → X)) ≃ (Fin (q + 1) → X) :=
          { toFun := fun xp t => if ht : t.1 < q then xp.2 ⟨t.1, ht⟩ else xp.1
            invFun := fun p' => (p' (Fin.last q), fun t => p' t.castSucc)
            left_inv := fun ⟨x, p⟩ => by
              refine Prod.ext (by simp) ?_
              funext t
              simp [t.2]
            right_inv := fun p' => by
              funext t
              by_cases ht : t.1 < q
              · simp [ht]
              · have htl : t = Fin.last q :=
                  Fin.ext (by have := t.2; simp only [Fin.val_last]; omega)
                subst htl; simp }
        rw [← Fintype.sum_prod_type']
        refine Fintype.sum_equiv eFin _ _ fun ⟨x, p⟩ => ?_
        rw [← mul_assoc, ← map_mul, Fin.prod_univ_castSucc, mul_comm (L (i (Fin.last q)) x)]
        congr 2
        · congr 1
          · refine Finset.prod_congr rfl fun t _ => ?_
            simp [eFin, t.2]
          · simp [eFin]
        · funext s
          by_cases hsq : s.1 < q
          · have hsq1 : s.1 < q + 1 := by omega
            simp [hsq, hsq1, eFin]
          · by_cases hse : s.1 = q
            · have hsq1 : s.1 < q + 1 := by omega
              have h0 : s.1 - q = 0 := by omega
              simp [hsq, hsq1, h0, eFin]
            · have hnot1 : ¬ s.1 < q + 1 := by omega
              have hne0 : s.1 - q ≠ 0 := by omega
              have hsub1 : s.1 - q - 1 = s.1 - (q + 1) := by omega
              simp [hsq, hnot1, hne0, hsub1]
  obtain ⟨D, gate, hsz, hev⟩ := hstage k le_rfl
  refine ⟨D, fun y => gate y (fun s => False.elim (by have := s.2; omega)), hsz, fun y => ?_⟩
  rw [hev]
  refine Finset.sum_congr rfl fun x _ => ?_
  congr 2
  funext s
  simp [s.2]

/-! ### DAG variable renaming and multi-mode Yates DAG -/

/-- Rename the input variables of a gate along `f : σ → τ`. -/
@[expose] def ArithGate.mapVars {F σ τ : Type*} {i : ℕ} (f : σ → τ) :
    ArithGate F σ i → ArithGate F τ i
  | .input x => .input (f x)
  | .const c => .const c
  | .add ws => .add ws
  | .mul ws => .mul ws

theorem ArithGate.wireCount_mapVars {F σ τ : Type*} {i : ℕ} (f : σ → τ) (g : ArithGate F σ i) :
    (g.mapVars f).wireCount = g.wireCount := by
  cases g <;> rfl

/-- Rename the input variables of a DAG along `f : σ → τ`, preserving `size` identically. -/
@[expose] def ArithDAG.mapVars {F σ τ : Type*} (f : σ → τ) (D : ArithDAG F σ) :
    ArithDAG F τ where
  numGates := D.numGates
  gates i := (D.gates i).mapVars f

theorem ArithDAG.size_mapVars {F σ τ : Type*} (f : σ → τ) (D : ArithDAG F σ) :
    (D.mapVars f).size = D.size := by
  simp only [ArithDAG.size_eq_sum]
  refine Finset.sum_congr rfl fun i _ => ArithGate.wireCount_mapVars f (D.gates i)

theorem ArithDAG.evalGate_mapVars {F σ τ : Type*} [CommSemiring F] (f : σ → τ)
    (D : ArithDAG F σ) (i : Fin D.numGates) :
    (D.mapVars f).evalGate i = MvPolynomial.rename f (D.evalGate i) := by
  have h : ∀ (k : ℕ) (hk : k < D.numGates),
      (D.mapVars f).evalGate ⟨k, hk⟩ = MvPolynomial.rename f (D.evalGate ⟨k, hk⟩) := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      cases hg : D.gates ⟨k, hk⟩ with
      | input x =>
        have hg' : (D.mapVars f).gates ⟨k, hk⟩ = .input (f x) := by
          simp [ArithDAG.mapVars, hg, ArithGate.mapVars]
        rw [ArithDAG.evalGate_input _ _ hg', ArithDAG.evalGate_input _ _ hg, MvPolynomial.rename_X]
      | const c =>
        have hg' : (D.mapVars f).gates ⟨k, hk⟩ = .const c := by
          simp [ArithDAG.mapVars, hg, ArithGate.mapVars]
        rw [ArithDAG.evalGate_const _ _ hg', ArithDAG.evalGate_const _ _ hg, MvPolynomial.rename_C]
      | add ws =>
        have hg' : (D.mapVars f).gates ⟨k, hk⟩ = .add ws := by
          simp [ArithDAG.mapVars, hg, ArithGate.mapVars]
        rw [ArithDAG.evalGate_add _ _ hg', ArithDAG.evalGate_add _ _ hg, map_list_sum, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        simp only [Function.comp_apply, map_mul, MvPolynomial.rename_C]
        rw [ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hk)]
      | mul ws =>
        have hg' : (D.mapVars f).gates ⟨k, hk⟩ = .mul ws := by
          simp [ArithDAG.mapVars, hg, ArithGate.mapVars]
        rw [ArithDAG.evalGate_mul _ _ hg', ArithDAG.evalGate_mul _ _ hg,
          map_list_prod, List.map_map]
        congr 1
        refine List.map_congr_left fun p _ => ?_
        simp only [Function.comp_apply, map_mul, MvPolynomial.rename_C]
        rw [ih p.1.1 p.1.2 (Nat.lt_trans p.1.2 hk)]
  exact h i.1 i.2

/-- Multi-mode Yates linear-layer DAG: given linear maps `L i : Y i → X i → F` on each mode
`i : ι`, constructs a single multi-output DAG on variables `Σ i, Fin k → X i` of size
`≤ ∑ i, k * |X i| * (max |X i| |Y i|)^k` computing all tensor-product linear forms
simultaneously. -/
theorem exists_multi_mode_yates_dag {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    {X Y : ι → Type*} [∀ i, Fintype (X i)] [∀ i, Fintype (Y i)]
    (L : ∀ i, Y i → X i → F) (k : ℕ) :
    ∃ (D : ArithDAG F (Σ i, Fin k → X i)) (out : ∀ i, (Fin k → Y i) → Fin D.numGates),
      D.size ≤ ∑ i : ι, k * Fintype.card (X i) *
          (max (Fintype.card (X i)) (Fintype.card (Y i))) ^ k ∧
      ∀ (i : ι) (y : Fin k → Y i),
        D.evalGate (out i y) =
          ∑ x : Fin k → X i,
            MvPolynomial.C (∏ t : Fin k, L i (y t) (x t)) * MvPolynomial.X ⟨i, x⟩ := by
  classical
  have hfin : ∀ (S : Finset ι),
      ∃ (D : ArithDAG F (Σ i, Fin k → X i)) (out : ∀ i ∈ S, (Fin k → Y i) → Fin D.numGates),
        D.size ≤ ∑ i ∈ S, k * Fintype.card (X i) *
            (max (Fintype.card (X i)) (Fintype.card (Y i))) ^ k ∧
        ∀ (i : ι) (hi : i ∈ S) (y : Fin k → Y i),
          D.evalGate (out i hi y) =
            ∑ x : Fin k → X i,
              MvPolynomial.C (∏ t : Fin k, L i (y t) (x t)) * MvPolynomial.X ⟨i, x⟩ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨⟨0, fun i => Fin.elim0 i⟩, fun _ hi _ => False.elim (Finset.notMem_empty _ hi),
        by simp [ArithDAG.size_eq_sum], fun _ hi _ => False.elim (Finset.notMem_empty _ hi)⟩
    | @insert a s ha ih =>
      obtain ⟨D_s, out_s, hsz_s, hev_s⟩ := ih
      obtain ⟨D_a, out_a, hsz_a, hev_a⟩ := exists_yates_linear_dag (L a) k
      let D_a' : ArithDAG F (Σ i, Fin k → X i) := D_a.mapVars (fun x => ⟨a, x⟩)
      let D := D_s.append D_a'
      refine ⟨D, fun i hi y =>
        if hia : i = a then
          ⟨D_s.numGates + (out_a (hia ▸ y)).1, Nat.add_lt_add_left (out_a (hia ▸ y)).2 D_s.numGates⟩
        else
          have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
          ⟨(out_s i his y).1, Nat.lt_add_right D_a'.numGates (out_s i his y).2⟩, ?_, ?_⟩
      · rw [Finset.sum_insert ha, ArithDAG.size_append, ArithDAG.size_mapVars, add_comm]
        exact Nat.add_le_add hsz_a hsz_s
      · intro i hi y
        by_cases hia : i = a
        · subst hia
          simp only [↓reduceDIte]
          have happ : D.evalGate ⟨D_s.numGates + (out_a y).1,
              Nat.add_lt_add_left (out_a y).2 D_s.numGates⟩ = D_a'.evalGate (out_a y) :=
            ArithDAG.evalGate_append_right D_s D_a' (out_a y)
          rw [happ, ArithDAG.evalGate_mapVars, hev_a, map_sum]
          refine Finset.sum_congr rfl fun x _ => by simp
        · simp only [hia, ↓reduceDIte]
          have his : i ∈ s := (Finset.mem_insert.mp hi).resolve_left hia
          have happ : D.evalGate ⟨(out_s i his y).1,
              Nat.lt_add_right D_a'.numGates (out_s i his y).2⟩ =
              D_s.evalGate (out_s i his y) :=
            ArithDAG.evalGate_append_left D_s D_a' (out_s i his y)
          rw [happ, hev_s i his y]
  obtain ⟨D, out, hsz, hev⟩ := hfin Finset.univ
  exact ⟨D, fun i y => out i (Finset.mem_univ i) y, hsz, fun i y => hev i (Finset.mem_univ i) y⟩

/-- Generalized Yates circuit upper bound (`eq:yates-bound`): if `T` has rank `≤ r`, then
`T^{⊗ k}` has a weighted-wire arithmetic circuit of size
`≤ (∑ i, k * |X i| * (max |X i| r)^k) + (|ι| + 1) * r^k`. -/
theorem yates_circuit_bound {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] {T : Tensor F X} {r : ℕ}
    (hr : HasRankLe T r) (k : ℕ) :
    circuitComplexity (T.kronPow k) ≤
      (∑ i : ι, k * Fintype.card (X i) * (max (Fintype.card (X i)) r) ^ k) +
        (Fintype.card ι + 1) * r ^ k := by
  classical
  rcases hr with ⟨c, v, hT⟩
  obtain ⟨D, out, hDsz, hDev⟩ :=
    exists_multi_mode_yates_dag (F := F) (ι := ι) (X := X) (Y := fun _ => Fin r)
      (fun i t x => v t i x) k
  let idxType := Fin k → Fin r
  let eIdx : idxType ≃ Fin (r ^ k) :=
    (Fintype.equivFin idxType).trans (finCongr (by simp [idxType]))
  let n0 := D.numGates
  let m := r ^ k
  -- Append `m` product gates (one per `a : Fin k → Fin r`) and 1 top sum gate.
  let C : ArithCircuit F (Σ i, Fin k → X i) :=
    { numGates := n0 + m + 1
      gates := fun g =>
        if h1 : g.1 < n0 then
          D.gates ⟨g.1, h1⟩
        else if h2 : g.1 < n0 + m then
          let a : idxType := eIdx.symm ⟨g.1 - n0, by omega⟩
          .mul ((Finset.univ : Finset ι).toList.map fun i =>
            (⟨(out i a).1, Nat.lt_of_lt_of_le (out i a).2 (by omega)⟩, 1))
        else
          .add ((Finset.univ : Finset (Fin m)).toList.map fun j =>
            let a : idxType := eIdx.symm j
            (⟨n0 + j.1, by omega⟩, ∏ t : Fin k, c (a t)))
      output := ⟨n0 + m, Nat.lt_succ_self _⟩ }
  have hC_lt_n0 : ∀ (j : ℕ) (hj : j < n0),
      C.evalGate ⟨j, Nat.lt_succ_of_lt (Nat.lt_add_right m hj)⟩ = D.evalGate ⟨j, hj⟩ := by
    intro j
    induction j using Nat.strongRecOn with
    | ind j ihj =>
      intro hj
      have hgate : C.gates ⟨j, Nat.lt_succ_of_lt (Nat.lt_add_right m hj)⟩ = D.gates ⟨j, hj⟩ := by
        simp [C, hj]
      cases hg : D.gates ⟨j, hj⟩ with
      | input x =>
        rw [ArithCircuit.evalGate_input _ _ (hgate.trans hg), ArithDAG.evalGate_input _ _ hg]
      | const a =>
        rw [ArithCircuit.evalGate_const _ _ (hgate.trans hg), ArithDAG.evalGate_const _ _ hg]
      | add ws =>
        rw [ArithCircuit.evalGate_add _ _ (hgate.trans hg), ArithDAG.evalGate_add _ _ hg]
        congr 1
        refine List.map_congr_left fun p _ =>
          congrArg (MvPolynomial.C p.2 * ·) (ihj p.1.1 p.1.2 (Nat.lt_trans p.1.2 hj))
      | mul ws =>
        rw [ArithCircuit.evalGate_mul _ _ (hgate.trans hg), ArithDAG.evalGate_mul _ _ hg]
        congr 1
        refine List.map_congr_left fun p _ =>
          congrArg (MvPolynomial.C p.2 * ·) (ihj p.1.1 p.1.2 (Nat.lt_trans p.1.2 hj))
  have hC_prod : ∀ j : Fin m,
      C.evalGate ⟨n0 + j.1, Nat.lt_succ_of_lt (Nat.add_lt_add_left j.2 n0)⟩ =
        ∏ i : ι, D.evalGate (out i (eIdx.symm j)) := by
    intro j
    have h1 : ¬ n0 + j.1 < n0 := by omega
    have h2 : n0 + j.1 < n0 + m := by omega
    have hsub : (⟨n0 + j.1 - n0, by omega⟩ : Fin m) = j := Fin.ext (Nat.add_sub_cancel_left _ _)
    have hg : C.gates ⟨n0 + j.1, Nat.lt_succ_of_lt (Nat.add_lt_add_left j.2 n0)⟩ =
        .mul ((Finset.univ : Finset ι).toList.map fun i =>
          (⟨(out i (eIdx.symm j)).1,
            Nat.lt_of_lt_of_le (out i (eIdx.symm j)).2 (Nat.le_add_right n0 j.1)⟩,
            (1 : F))) := by
      simp only [C, h1, h2, ↓reduceDIte, hsub]
    rw [ArithCircuit.evalGate_mul _ _ hg, List.map_map]
    have hprodToList : ∀ f : ι → MvPolynomial (Σ i, Fin k → X i) F,
        ((Finset.univ : Finset ι).toList.map f).prod = ∏ i : ι, f i := fun f => by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    dsimp only [Function.comp_def]
    rw [hprodToList]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [map_one, one_mul, hC_lt_n0 _ (out i (eIdx.symm j)).2]
  have hC_eval : C.eval = (T.kronPow k).toMvPolynomial := by
    change C.evalGate ⟨n0 + m, Nat.lt_succ_self _⟩ = _
    have h1 : ¬ n0 + m < n0 := by omega
    have h2 : ¬ n0 + m < n0 + m := by omega
    have hg : C.gates ⟨n0 + m, Nat.lt_succ_self _⟩ =
        .add ((Finset.univ : Finset (Fin m)).toList.map fun j =>
          (⟨n0 + j.1, Nat.add_lt_add_left j.2 n0⟩, ∏ t : Fin k, c (eIdx.symm j t))) := by
      simp only [C, h1, h2, ↓reduceDIte]
    rw [ArithCircuit.evalGate_add _ _ hg, List.map_map]
    have hsumToList : ∀ f : Fin m → MvPolynomial (Σ i, Fin k → X i) F,
        ((Finset.univ : Finset (Fin m)).toList.map f).sum = ∑ j : Fin m, f j := fun f => by
      rw [← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]; rfl
    dsimp only [Function.comp_def]
    rw [hsumToList]
    simp_rw [hC_prod, hDev]
    -- Expand `∏ i, ∑ x, ...` and swap sums to recover `(T.kronPow k).toMvPolynomial`.
    have hexpand : ∀ j : Fin m,
        (∏ i : ι, ∑ x : Fin k → X i,
          MvPolynomial.C (∏ t : Fin k, v (eIdx.symm j t) i (x t)) *
            MvPolynomial.X (⟨i, x⟩ : Σ s, Fin k → X s)) =
        ∑ u : (∀ i : ι, Fin k → X i),
          MvPolynomial.C (∏ t : Fin k, ∏ i : ι, v (eIdx.symm j t) i (u i t)) *
            ∏ i : ι, MvPolynomial.X (⟨i, u i⟩ : Σ s, Fin k → X s) := by
      intro j
      rw [Fintype.prod_sum]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.prod_mul_distrib, ← map_prod, Finset.prod_comm]
    simp_rw [hexpand, Finset.mul_sum, ← mul_assoc, ← map_mul]
    rw [Finset.sum_comm]
    simp only [Tensor.toMvPolynomial_eq_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [← Finset.sum_mul, ← map_sum]
    congr 2
    rw [Tensor.kronPow_apply]
    have hTp : ∀ t : Fin k, T (fun i => u i t) = ∑ a : Fin r, c a * ∏ i : ι, v a i (u i t) := by
      intro t
      rw [hT]
      simp [Finset.sum_apply, Tensor.rankOne_apply]
    simp_rw [hTp, Fintype.prod_sum]
    refine (Fintype.sum_equiv eIdx _ _ fun a => ?_).symm
    rw [Equiv.symm_apply_apply, Finset.prod_mul_distrib]
  have hC_size : C.size = D.size + (Fintype.card ι + 1) * r ^ k := by
    change (∑ g : Fin ((n0 + m) + 1), (C.gates g).wireCount) = _
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_add]
    have hpart1 : (∑ i : Fin n0, (C.gates (Fin.castAdd m i).castSucc).wireCount) = D.size := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [C, Fin.val_castSucc, Fin.val_castAdd, i.2, ↓reduceDIte, Fin.eta]
    have hpart2 : (∑ j : Fin m, (C.gates (Fin.natAdd n0 j).castSucc).wireCount) =
        m * Fintype.card ι := by
      have ht : ∀ j : Fin m,
          (C.gates (Fin.natAdd n0 j).castSucc).wireCount = Fintype.card ι := by
        intro j
        have h1 : ¬ n0 + j.1 < n0 := by omega
        have h2 : n0 + j.1 < n0 + m := by omega
        simp [C, h1, h2]
      simp_rw [ht]
      simp
    have hpart3 : (C.gates (Fin.last (n0 + m))).wireCount = m := by
      have h1 : ¬ n0 + m < n0 := by omega
      simp [C, h1, m]
    rw [hpart1, hpart2, hpart3]
    dsimp only [m]
    ring
  simp only [Fintype.card_fin] at hDsz
  calc circuitComplexity (T.kronPow k)
      ≤ C.size := circuitComplexity_le_of_circuit C hC_eval
    _ = D.size + (Fintype.card ι + 1) * r ^ k := hC_size
    _ ≤ (∑ i : ι, k * Fintype.card (X i) * (max (Fintype.card (X i)) r) ^ k) +
          (Fintype.card ι + 1) * r ^ k := Nat.add_le_add_right hDsz _

/-- Concise uniform Yates bound (`eq:yates-bound`): for `d ≥ 1`, concise `T ∈ (F^n)^{⊗ d}`, and
`k ≥ 1`, `C(T^{⊗ k}) ≤ (d * k * R(T) + d + 1) * R(T)^k`. -/
theorem yates_circuit_bound_of_isConcise {F : Type*} [Field F] {d n : ℕ} (hd : 1 ≤ d)
    {T : UniformTensor F d n} (hT : T.IsConcise) (k : ℕ) :
    circuitComplexity (T.kronPow k) ≤
      (d * k * tensorRank T + d + 1) * (tensorRank T) ^ k := by
  have hle : n ≤ tensorRank T := by
    simpa [Fintype.card_fin] using card_le_tensorRank_of_isConcise hT ⟨0, hd⟩
  have hmax : max n (tensorRank T) = tensorRank T := max_eq_right hle
  have hy := yates_circuit_bound (hasRankLe_tensorRank T) k
  simp only [Fintype.card_fin, Finset.sum_const, Finset.card_univ, smul_eq_mul, hmax] at hy
  calc circuitComplexity (T.kronPow k)
      ≤ d * (k * n * tensorRank T ^ k) + (d + 1) * tensorRank T ^ k := hy
    _ ≤ d * (k * tensorRank T * tensorRank T ^ k) + (d + 1) * tensorRank T ^ k :=
        Nat.add_le_add_right (Nat.mul_le_mul_left d (Nat.mul_le_mul_right _
          (Nat.mul_le_mul_left k hle))) _
    _ = (d * k * tensorRank T + d + 1) * (tensorRank T) ^ k := by ring

/-! ### Elementary `limsup` bounds and Theorem 2.1 (`thm:yates`) -/

/-- If `0 ≤ f k ≤ (C * k + D) * M ^ k` for all `k ≥ 1` with `0 ≤ M`, then
`limsup_{k → ∞} (f k)^{1/k} ≤ M`. -/
theorem limsup_rpow_inv_le_of_linear_mul_pow {f : ℕ → ℝ} {C D M : ℝ}
    (hf0 : ∀ k, 0 ≤ f k) (hM0 : 0 ≤ M)
    (hbound : ∀ k : ℕ, 1 ≤ k → f k ≤ (C * (k : ℝ) + D) * M ^ k) :
    Filter.limsup (fun k : ℕ => (f k) ^ (k : ℝ)⁻¹) Filter.atTop ≤ M := by
  have hcob : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ => (f k) ^ (k : ℝ)⁻¹) :=
    ⟨0, fun b hb => by
      rw [Filter.eventually_map] at hb
      obtain ⟨k, hk⟩ := hb.exists
      exact le_trans (Real.rpow_nonneg (hf0 k) _) hk⟩
  refine le_of_forall_pos_le_add fun ε hε => ?_
  have hMε : 0 < M + ε := by linarith
  let δ : ℝ := ε / (M + 1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  have hM1 : M * (1 + δ) ≤ M + ε := by
    have : M * δ ≤ ε := by
      dsimp only [δ]
      rw [mul_div_assoc', div_le_iff₀ (by linarith : (0 : ℝ) < M + 1)]
      nlinarith
    linarith
  -- For large `k`, `C * k + D ≤ (1 + δ)^k` because `(1 + δ)^k ≥ (k.choose 2) * δ^2`.
  have hlin_le : ∀ᶠ k : ℕ in Filter.atTop,
      C * (k : ℝ) + D ≤ (1 + δ) ^ k := by
    have hK_ex : ∃ K : ℕ, 2 ≤ K ∧ ∀ k : ℕ, K ≤ k →
        max C 0 * (k : ℝ) + max D 0 ≤ ((k.choose 2 : ℕ) : ℝ) * δ ^ 2 := by
      let A : ℝ := max C 0
      let B : ℝ := max D 0
      have hA : 0 ≤ A := le_max_right _ _
      have hB : 0 ≤ B := le_max_right _ _
      obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * (A + B) / δ ^ 2 + 2)
      refine ⟨max K₀ 2, le_max_right _ _, fun k hk => ?_⟩
      have hk2 : 2 ≤ k := le_trans (le_max_right _ _) hk
      have hkK : K₀ ≤ k := le_trans (le_max_left _ _) hk
      have hkR : 2 * (A + B) / δ ^ 2 + 2 < (k : ℝ) :=
        lt_of_lt_of_le hK₀ (by exact_mod_cast hkK)
      have hch : ((k.choose 2 : ℕ) : ℝ) = (k : ℝ) * ((k : ℝ) - 1) / 2 := by
        rw [Nat.choose_two_right]
        have h1 : 1 ≤ k := by omega
        have hev : 2 ∣ k * (k - 1) := Nat.even_mul_pred_self k |>.two_dvd
        have hcast : ((k * (k - 1) / 2 : ℕ) : ℝ) * 2 = ((k * (k - 1) : ℕ) : ℝ) := by
          exact_mod_cast Nat.div_mul_cancel hev
        have hsub : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by simpa using Nat.cast_sub (R := ℝ) h1
        push_cast at hcast
        rw [hsub] at hcast
        linarith
      rw [hch]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
      have hstep : 2 * (A + B) < ((k : ℝ) - 1) * δ ^ 2 := by
        have h1 : 2 * (A + B) / δ ^ 2 < (k : ℝ) - 1 := by linarith
        exact (div_lt_iff₀ (sq_pos_of_pos hδ)).mp h1
      nlinarith
    rcases hK_ex with ⟨K, hK2, hK⟩
    rw [Filter.eventually_atTop]
    refine ⟨K, fun k hk => ?_⟩
    have hbinom : ((k.choose 2 : ℕ) : ℝ) * δ ^ 2 ≤ (1 + δ) ^ k := by
      have hsum : (1 + δ) ^ k = ∑ j ∈ Finset.range (k + 1),
          ((k.choose j : ℕ) : ℝ) * δ ^ j := by
        rw [add_comm, add_pow]
        refine Finset.sum_congr rfl fun j _ => by simp [mul_comm]
      rw [hsum]
      have hmem : 2 ∈ Finset.range (k + 1) := Finset.mem_range.mpr (by omega)
      exact Finset.single_le_sum (f := fun j => ((k.choose j : ℕ) : ℝ) * δ ^ j)
        (fun j _ => by positivity) hmem
    have hCD : C * (k : ℝ) + D ≤ max C 0 * (k : ℝ) + max D 0 :=
      add_le_add (mul_le_mul_of_nonneg_right (le_max_left C 0) (Nat.cast_nonneg k))
        (le_max_left D 0)
    exact (hCD.trans (hK k hk)).trans hbinom
  refine Filter.limsup_le_of_le hcob ?_
  filter_upwards [hlin_le, Filter.eventually_ge_atTop 1] with k hlin hk1
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
  have h1 : f k ≤ (M + ε) ^ k := by
    calc f k ≤ (C * (k : ℝ) + D) * M ^ k := hbound k hk1
      _ ≤ (1 + δ) ^ k * M ^ k := mul_le_mul_of_nonneg_right hlin (pow_nonneg hM0 k)
      _ = (M * (1 + δ)) ^ k := by rw [← mul_pow, mul_comm]
      _ ≤ (M + ε) ^ k := pow_le_pow_left₀ (by positivity) hM1 k
  calc (f k) ^ (k : ℝ)⁻¹
      ≤ ((M + ε) ^ k) ^ (k : ℝ)⁻¹ := Real.rpow_le_rpow (hf0 k) h1 (by positivity)
    _ = ((M + ε) ^ (k : ℝ)) ^ (k : ℝ)⁻¹ := by rw [Real.rpow_natCast]
    _ = M + ε := by rw [← Real.rpow_mul hMε.le, mul_inv_cancel₀ hkpos.ne', Real.rpow_one]

/-- Every tensor has a cobounded asymptotic circuit complexity sequence (bounded below by `0`). -/
theorem isCoboundedUnder_asympCircuit {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] (T : Tensor F X) :
    Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ => (circuitComplexity (T.kronPow k) : ℝ) ^ (k : ℝ)⁻¹) :=
  ⟨0, fun _ hb => by
    rw [Filter.eventually_map] at hb
    obtain ⟨k, hk⟩ := hb.exists
    exact le_trans (Real.rpow_nonneg (Nat.cast_nonneg _) _) hk⟩

/-- Every tensor has a bounded asymptotic circuit complexity sequence. -/
theorem isBoundedUnder_asympCircuit {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)] (T : Tensor F X) :
    Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun k : ℕ => (circuitComplexity (T.kronPow k) : ℝ) ^ (k : ℝ)⁻¹) := by
  let r : ℕ := Fintype.card (∀ i, X i)
  let M : ℕ := max (Finset.univ.sup (fun i => max (Fintype.card (X i)) r)) 1
  let B : ℝ := (∑ i : ι, (Fintype.card (X i) : ℝ)) + (Fintype.card ι : ℝ) + 1
  refine ⟨2 * B * (M : ℝ), ?_⟩
  rw [Filter.eventually_map, Filter.eventually_atTop]
  refine ⟨1, fun k hk => ?_⟩
  have hy := yates_circuit_bound (hasRankLe_card T) k
  have hle_M : ∀ i : ι, max (Fintype.card (X i)) r ≤ M := fun i =>
    le_trans (Finset.le_sup (f := fun j => max (Fintype.card (X j)) r) (Finset.mem_univ i))
      (le_max_left _ _)
  have hr_le_M : r ≤ M := by
    by_cases hι : Nonempty ι
    · obtain ⟨i₀⟩ := hι
      exact le_trans (le_max_right _ _) (hle_M i₀)
    · have : r = 1 := by
        dsimp only [r]
        have : IsEmpty ι := not_nonempty_iff.mp hι
        simp
      rw [this]
      exact le_max_right _ _
  have hnat : circuitComplexity (T.kronPow k) ≤
      ((∑ i : ι, Fintype.card (X i)) * k + (Fintype.card ι + 1)) * M ^ k := by
    calc circuitComplexity (T.kronPow k)
        ≤ (∑ i : ι, k * Fintype.card (X i) * (max (Fintype.card (X i)) r) ^ k) +
            (Fintype.card ι + 1) * r ^ k := hy
      _ ≤ (∑ i : ι, k * Fintype.card (X i) * M ^ k) + (Fintype.card ι + 1) * M ^ k :=
          Nat.add_le_add (Finset.sum_le_sum fun i _ =>
            Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hle_M i) k))
            (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr_le_M k))
      _ = ((∑ i : ι, Fintype.card (X i)) * k + (Fintype.card ι + 1)) * M ^ k := by
          rw [← Finset.sum_mul, ← Finset.mul_sum]; ring
  have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (le_max_right _ 1 : 1 ≤ M)
  have hB1 : (1 : ℝ) ≤ B := by
    dsimp only [B]
    have h1 : (0 : ℝ) ≤ ∑ i : ι, (Fintype.card (X i) : ℝ) := by positivity
    have h2 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    linarith
  have hreal : (circuitComplexity (T.kronPow k) : ℝ) ≤ (2 * B * (M : ℝ)) ^ k := by
    have h1 : (circuitComplexity (T.kronPow k) : ℝ) ≤
        ((∑ i : ι, (Fintype.card (X i) : ℝ)) * (k : ℝ) + ((Fintype.card ι : ℝ) + 1)) *
          (M : ℝ) ^ k := by exact_mod_cast hnat
    have h2 : (∑ i : ι, (Fintype.card (X i) : ℝ)) * (k : ℝ) + ((Fintype.card ι : ℝ) + 1) ≤
        B * (k : ℝ) := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      dsimp only [B]; nlinarith
    have h3 : (k : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast (Nat.lt_two_pow_self (n := k)).le
    have hBk : B ≤ B ^ k := le_self_pow₀ hB1 (by omega)
    calc (circuitComplexity (T.kronPow k) : ℝ)
        ≤ B * (k : ℝ) * (M : ℝ) ^ k := h1.trans (mul_le_mul_of_nonneg_right h2 (by positivity))
      _ ≤ B ^ k * (2 : ℝ) ^ k * (M : ℝ) ^ k :=
          mul_le_mul_of_nonneg_right (mul_le_mul hBk h3 (by positivity) (by positivity))
            (by positivity)
      _ = (2 * B * (M : ℝ)) ^ k := by rw [← mul_pow, ← mul_pow]; ring
  calc (circuitComplexity (T.kronPow k) : ℝ) ^ (k : ℝ)⁻¹
      ≤ ((2 * B * (M : ℝ)) ^ k) ^ (k : ℝ)⁻¹ :=
        Real.rpow_le_rpow (Nat.cast_nonneg _) hreal (by positivity)
    _ = ((2 * B * (M : ℝ)) ^ (k : ℝ)) ^ (k : ℝ)⁻¹ := by rw [Real.rpow_natCast]
    _ = 2 * B * (M : ℝ) := by
        rw [← Real.rpow_mul (by positivity), mul_inv_cancel₀ hkpos.ne', Real.rpow_one]

/-- Nonnegativity of `asympCircuit`. -/
theorem asympCircuit_nonneg {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι] [DecidableEq ι]
    {X : ι → Type*} [∀ i, Fintype (X i)] (T : Tensor F X) : 0 ≤ asympCircuit T := by
  refine Filter.le_limsup_of_le (isBoundedUnder_asympCircuit T) fun b hb => ?_
  obtain ⟨k, hk⟩ := hb.exists
  exact le_trans (Real.rpow_nonneg (Nat.cast_nonneg _) _) hk

/-- Any nonzero `d`-mode tensor with `d ≥ 2` has `1 ≤ C(T)`. -/
theorem one_le_circuitComplexity_of_ne_zero {F : Type*} [CommSemiring F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (h2 : 2 ≤ Fintype.card ι) {T : Tensor F X} (hT : T ≠ 0) :
    1 ≤ circuitComplexity T := by
  classical
  obtain ⟨C, hCe, hCs⟩ := exists_opt_arithCircuit T.toMvPolynomial
  simp only [circuitComplexity_eq]
  rw [← hCs]
  by_contra hlt
  have hsz0 : C.size = 0 := by omega
  have hdeg : ∀ (k : ℕ) (hk : k < C.numGates), (C.evalGate ⟨k, hk⟩).totalDegree ≤ 1 := by
    intro k hk
    have hw0 : (C.gates ⟨k, hk⟩).wireCount = 0 := by
      have hle : (C.gates ⟨k, hk⟩).wireCount ≤ C.size :=
        Finset.single_le_sum (f := fun i : Fin C.numGates => (C.gates i).wireCount)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨k, hk⟩ : Fin C.numGates))
      omega
    cases hgk : C.gates ⟨k, hk⟩ with
    | input x =>
      rw [ArithCircuit.evalGate_input C _ hgk]
      simpa [MvPolynomial.X] using MvPolynomial.totalDegree_monomial_le (Finsupp.single x 1) (1 : F)
    | const c =>
      rw [ArithCircuit.evalGate_const C _ hgk, MvPolynomial.totalDegree_C]
      exact Nat.zero_le 1
    | add ws =>
      rw [hgk] at hw0
      have hnil : ws = [] := List.eq_nil_of_length_eq_zero hw0
      rw [ArithCircuit.evalGate_add C _ hgk, hnil, List.map_nil, List.sum_nil,
        MvPolynomial.totalDegree_zero]
      exact Nat.zero_le 1
    | mul ws =>
      rw [hgk] at hw0
      have hnil : ws = [] := List.eq_nil_of_length_eq_zero hw0
      rw [ArithCircuit.evalGate_mul C _ hgk, hnil, List.map_nil, List.prod_nil]
      simp
  have hex : ∃ idx : (∀ i, X i), T idx ≠ 0 := by
    by_contra hall; push Not at hall; exact hT (funext hall)
  rcases hex with ⟨idx, hidx⟩
  have hmem : setMultilinearMonomial idx ∈ T.toMvPolynomial.support :=
    MvPolynomial.mem_support_iff.mpr (by rw [Tensor.coeff_toMvPolynomial]; exact hidx)
  have hle_deg : (setMultilinearMonomial idx).sum (fun _ n => n) ≤ T.toMvPolynomial.totalDegree :=
    Finset.le_sup (f := fun s : (Σ i, X i) →₀ ℕ => s.sum fun _ n => n) hmem
  have hsum_card : (setMultilinearMonomial idx).sum (fun _ n => n) = Fintype.card ι := by
    have h : ∀ s : Finset ι,
        (∑ i ∈ s, Finsupp.single (⟨i, idx i⟩ : Σ k, X k) (1 : ℕ)).sum (fun _ n => n) = s.card := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finset.card_insert_of_notMem ha, ih]
        simp [add_comm]
    exact h Finset.univ
  have hdeg1 := hdeg C.output.1 C.output.2
  rw [← ArithCircuit.eval_eq_evalGate, hCe] at hdeg1
  omega

/-- For any concise `d`-mode tensor with `d ≥ 2`, every mode dimension satisfies
`|X i| ≤ C̃(T)`. -/
theorem card_le_asympCircuit_of_isConcise {F : Type*} [Field F] {ι : Type*} [Fintype ι]
    [DecidableEq ι] {X : ι → Type*} [∀ i, Fintype (X i)]
    (h2 : 2 ≤ Fintype.card ι) {T : Tensor F X} (hT : T.IsConcise) (i : ι) :
    (Fintype.card (X i) : ℝ) ≤ asympCircuit T := by
  by_cases hc0 : Fintype.card (X i) = 0
  · rw [hc0, Nat.cast_zero]; exact asympCircuit_nonneg T
  by_cases hc1 : Fintype.card (X i) = 1
  · rw [hc1, Nat.cast_one]
    have hTne : T ≠ 0 := by
      intro h0
      have hneX : Nonempty (X i) := Fintype.card_pos_iff.mp (by omega)
      obtain ⟨x₀⟩ := hneX
      have hlin := hT i
      rw [h0] at hlin
      have hcol0 : Tensor.flattening (0 : Tensor F X) i x₀ = 0 := by
        funext _; rfl
      exact hlin.ne_zero x₀ hcol0
    refine Filter.le_limsup_of_le (isBoundedUnder_asympCircuit T) fun b hb => ?_
    rw [Filter.eventually_atTop] at hb
    rcases hb with ⟨K, hK⟩
    let k := max K 1
    have hk1 : 1 ≤ k := le_max_right K 1
    have hkK : K ≤ k := le_max_left K 1
    have hTk_ne : T.kronPow k ≠ 0 := by
      have hex : ∃ idx, T idx ≠ 0 := by
        by_contra hall; push Not at hall; exact hTne (funext hall)
      rcases hex with ⟨idx, hidx⟩
      intro h0
      have hval := congrFun h0 (fun j _ => idx j)
      simp only [Tensor.kronPow_apply, Pi.zero_apply, Finset.prod_const, Finset.card_univ,
        Fintype.card_fin] at hval
      exact pow_ne_zero k hidx hval
    have h1le : 1 ≤ circuitComplexity (T.kronPow k) :=
      one_le_circuitComplexity_of_ne_zero h2 hTk_ne
    have hr1 : (1 : ℝ) ≤ (circuitComplexity (T.kronPow k) : ℝ) ^ (k : ℝ)⁻¹ :=
      Real.one_le_rpow (by exact_mod_cast h1le) (by positivity)
    exact hr1.trans (hK k hkK)
  · have hc2 : 2 ≤ Fintype.card (X i) := by omega
    refine Filter.le_limsup_of_le (isBoundedUnder_asympCircuit T) fun b hb => ?_
    rw [Filter.eventually_atTop] at hb
    rcases hb with ⟨K, hK⟩
    let k := max K 1
    have hk1 : 1 ≤ k := le_max_right K 1
    have hkK : K ≤ k := le_max_left K 1
    have hcard_pow : Fintype.card (Fin k → X i) = Fintype.card (X i) ^ k := by simp
    have h2k : 2 ≤ Fintype.card (Fin k → X i) := by
      rw [hcard_pow]
      exact hc2.trans (Nat.le_self_pow (by omega) _)
    have hck := card_le_circuitComplexity_of_isConcise (hT.kronPow k) i h2k
    rw [hcard_pow] at hck
    have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
    have hle : (Fintype.card (X i) : ℝ) ≤ (circuitComplexity (T.kronPow k) : ℝ) ^ (k : ℝ)⁻¹ := by
      calc (Fintype.card (X i) : ℝ)
          = ((Fintype.card (X i) : ℝ) ^ (k : ℝ)) ^ (k : ℝ)⁻¹ := by
            rw [← Real.rpow_mul (Nat.cast_nonneg _), mul_inv_cancel₀ hkpos.ne', Real.rpow_one]
        _ = ((Fintype.card (X i) : ℝ) ^ k) ^ (k : ℝ)⁻¹ := by rw [Real.rpow_natCast]
        _ ≤ (circuitComplexity (T.kronPow k) : ℝ) ^ (k : ℝ)⁻¹ :=
            Real.rpow_le_rpow (by positivity) (by exact_mod_cast hck) (by positivity)
    exact hle.trans (hK k hkK)

/-- For any uniform tensor `T ∈ (F^n)^{⊗ d}` with `n ≥ 2` and `1 ≤ C̃(T)`, we have
`C̃(T) = n ^ η(T)`. -/
theorem asympCircuit_eq_rpow_circuitExponent {F : Type*} [CommSemiring F] {d n : ℕ}
    (hn : 2 ≤ n) (T : UniformTensor F d n) (h1 : 1 ≤ asympCircuit T) :
    asympCircuit T = (n : ℝ) ^ (circuitExponent T) := by
  have hn1 : (1 : ℝ) < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hn0 : (0 : ℝ) < (n : ℝ) := by linarith
  have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos hn1
  let β₀ := Real.log (asympCircuit T) / Real.log (n : ℝ)
  have hβ₀_nonneg : 0 ≤ β₀ := div_nonneg (Real.log_nonneg h1) hlog_pos.le
  have hpowβ₀ : (n : ℝ) ^ β₀ = asympCircuit T := by
    rw [Real.rpow_def_of_pos hn0, mul_div_cancel₀ _ hlog_pos.ne',
      Real.exp_log (lt_of_lt_of_le zero_lt_one h1)]
  suffices hEq : circuitExponent T = β₀ by rw [hEq, hpowβ₀]
  let S := {β : ℝ | 0 ≤ β ∧ ∃ C : ℝ, ∀ k : ℕ, 1 ≤ k →
    (circuitComplexity (T.kronPow k) : ℝ) ≤ C * (n : ℝ) ^ (β * (k : ℝ))}
  have hBdd : BddBelow S := ⟨0, fun _ h => h.1⟩
  have hNonempty : S.Nonempty := by
    obtain ⟨B, hB⟩ := isBoundedUnder_asympCircuit T
    rw [Filter.eventually_map, Filter.eventually_atTop] at hB
    rcases hB with ⟨K, hK⟩
    let β_big : ℝ := max (Real.log (max B 1) / Real.log (n : ℝ)) 0
    have hpow_big : max B 1 ≤ (n : ℝ) ^ β_big := by
      have h1' : max B 1 = (n : ℝ) ^ (Real.log (max B 1) / Real.log (n : ℝ)) := by
        rw [Real.rpow_def_of_pos hn0, mul_div_cancel₀ _ hlog_pos.ne',
          Real.exp_log (by positivity)]
      rw [h1']
      exact Real.rpow_le_rpow_of_exponent_le hn1.le (le_max_left _ _)
    let M : ℝ := (Finset.range (K + 1)).sup' ⟨0, by simp⟩
      (fun k => (circuitComplexity (T.kronPow k) : ℝ)) + 1
    refine ⟨β_big, le_max_right _ _, max M 1, fun k hk => ?_⟩
    by_cases hkK : K ≤ k
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      have hkn : (circuitComplexity (T.kronPow k) : ℝ) ^ (k : ℝ)⁻¹ ≤ (n : ℝ) ^ β_big :=
        (hK k hkK).trans ((le_max_left B 1).trans hpow_big)
      have hstep : (circuitComplexity (T.kronPow k) : ℝ) ≤ (n : ℝ) ^ (β_big * (k : ℝ)) := by
        have := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hkn hkpos.le
        rw [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hkpos.ne', Real.rpow_one,
          ← Real.rpow_mul hn0.le] at this
        exact this
      calc (circuitComplexity (T.kronPow k) : ℝ)
          ≤ 1 * (n : ℝ) ^ (β_big * (k : ℝ)) := by simpa using hstep
        _ ≤ max M 1 * (n : ℝ) ^ (β_big * (k : ℝ)) :=
            mul_le_mul_of_nonneg_right (le_max_right M 1) (Real.rpow_nonneg hn0.le _)
    · have hklt : k < K + 1 := by omega
      have hleM : (circuitComplexity (T.kronPow k) : ℝ) ≤ M := by
        have h1' := Finset.le_sup' (fun j => (circuitComplexity (T.kronPow j) : ℝ))
          (Finset.mem_range.mpr hklt)
        linarith
      have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ (β_big * (k : ℝ)) :=
        Real.one_le_rpow hn1.le (mul_nonneg (le_max_right _ _) (Nat.cast_nonneg k))
      calc (circuitComplexity (T.kronPow k) : ℝ)
          ≤ max M 1 := hleM.trans (le_max_left M 1)
        _ = max M 1 * 1 := (mul_one _).symm
        _ ≤ max M 1 * (n : ℝ) ^ (β_big * (k : ℝ)) :=
            mul_le_mul_of_nonneg_left hpow1 (by positivity)
  apply le_antisymm
  · refine le_of_forall_pos_le_add fun ε hε => ?_
    have hmem : β₀ + ε ∈ S := by
      refine ⟨by linarith, ?_⟩
      have hlt : asympCircuit T < (n : ℝ) ^ (β₀ + ε) := by
        rw [← hpowβ₀]
        exact Real.rpow_lt_rpow_of_exponent_lt hn1 (by linarith)
      have hev := Filter.eventually_lt_of_limsup_lt hlt (isBoundedUnder_asympCircuit T)
      rw [Filter.eventually_atTop] at hev
      rcases hev with ⟨K, hK⟩
      let M : ℝ := (Finset.range (K + 1)).sup' ⟨0, by simp⟩
        (fun k => (circuitComplexity (T.kronPow k) : ℝ)) + 1
      refine ⟨max M 1, fun k hk => ?_⟩
      by_cases hkK : K ≤ k
      · have hkn := hK k hkK
        have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hstep : (circuitComplexity (T.kronPow k) : ℝ) ≤ (n : ℝ) ^ ((β₀ + ε) * (k : ℝ)) := by
          have := Real.rpow_le_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _) hkn.le hkpos.le
          rw [← Real.rpow_mul (Nat.cast_nonneg _), inv_mul_cancel₀ hkpos.ne', Real.rpow_one,
            ← Real.rpow_mul hn0.le] at this
          exact this
        calc (circuitComplexity (T.kronPow k) : ℝ)
            ≤ 1 * (n : ℝ) ^ ((β₀ + ε) * (k : ℝ)) := by simpa using hstep
          _ ≤ max M 1 * (n : ℝ) ^ ((β₀ + ε) * (k : ℝ)) :=
              mul_le_mul_of_nonneg_right (le_max_right M 1) (Real.rpow_nonneg hn0.le _)
      · have hklt : k < K + 1 := by omega
        have hleM : (circuitComplexity (T.kronPow k) : ℝ) ≤ M := by
          have h1' := Finset.le_sup' (fun j => (circuitComplexity (T.kronPow j) : ℝ))
            (Finset.mem_range.mpr hklt)
          linarith
        have hpow1 : (1 : ℝ) ≤ (n : ℝ) ^ ((β₀ + ε) * (k : ℝ)) :=
          Real.one_le_rpow hn1.le (by positivity)
        calc (circuitComplexity (T.kronPow k) : ℝ)
            ≤ max M 1 := hleM.trans (le_max_left M 1)
          _ = max M 1 * 1 := (mul_one _).symm
          _ ≤ max M 1 * (n : ℝ) ^ ((β₀ + ε) * (k : ℝ)) :=
              mul_le_mul_of_nonneg_left hpow1 (by positivity)
    exact csInf_le hBdd hmem
  · refine le_csInf hNonempty fun β hβ => ?_
    rcases hβ with ⟨hβ0, C, hC⟩
    have hle : asympCircuit T ≤ (n : ℝ) ^ β := by
      refine limsup_rpow_inv_le_of_linear_mul_pow (C := 0) (D := max C 1)
        (fun _ => Nat.cast_nonneg _) (Real.rpow_nonneg hn0.le β) fun k hk => ?_
      rw [zero_mul, zero_add, ← Real.rpow_natCast, ← Real.rpow_mul hn0.le]
      exact (hC k hk).trans (mul_le_mul_of_nonneg_right (le_max_left C 1)
        (Real.rpow_nonneg hn0.le _))
    rw [← hpowβ₀] at hle
    exact (Real.rpow_le_rpow_left_iff hn1).mp hle

end Papers.arxiv_2602_11975
