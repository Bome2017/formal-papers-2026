module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lukas Grätz, "A Denotational Semantics for
   Synchronized Regular Expressions (extended version)", arXiv:2608.18007,
   https://arxiv.org/abs/2608.18007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2608_18007.ComplexityVerifier

import Papers.arxiv_2608_18007.PartialConcretizations
import CslibFrontier.Computability.Complexity.NatCodec
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import Mathlib.Data.Nat.Size

/-!
# Soundness and Trace-Deduplication Lemmas for the Sregex NP Verifier (Section 5, `lem:inNP`)

This module proves soundness of the certificate verifier `checkFullCert`
(`Papers.arxiv_2608_18007.checkFullCert_sound`), together with trace-step monotonicity,
key-deduplication invariants (`dedupSteps`), and encoding-length helper lemmas used by
`Papers.arxiv_2608_18007.Complexity`.

## Main definitions

* `Papers.arxiv_2608_18007.dedupStepsAux`, `Papers.arxiv_2608_18007.dedupSteps`:
  order-preserving first-occurrence key deduplication for bottom-up evaluation traces.

## Main results

* `Papers.arxiv_2608_18007.checkFullCert_sound`: any certificate accepted by `checkFullCert`
  witnesses `w ∈ s.lang` via an injective finite partial concretization.
* `Papers.arxiv_2608_18007.dedupStepsAux_foldl`: deduplicating a functionally consistent trace
  preserves step-by-step verifier acceptance.

## References

* Lukas Grätz, *A Denotational Semantics for Synchronized Regular Expressions (extended version)*,
  arXiv:2608.18007, Section 5 (Lemma `lem:inNP`).
-/

public section

namespace Papers.arxiv_2608_18007

open Cslib.Complexity Turing.MultiTapeTM

section Soundness

/-- Soundness of `checkFullCert`: any accepted certificate witnesses `p ∈ fullWordProblem`. -/
theorem checkFullCert_sound (p : FullSRegex Bool ℕ × List Bool) (cert : FullCert)
    (h : checkFullCert (p, cert) = true) : p ∈ fullWordProblem := by
  rcases p with ⟨s, w⟩
  rcases cert with ⟨init, alts, stars, pars, steps⟩
  simp only [checkFullCert_eq] at h
  obtain ⟨hlenNodes, hmatchNodes⟩ := buildRPNNodes_spec s
  set nodes := buildRPNNodes (fullToRPN s)
  have hpos : 0 < nodes.length := by
    by_contra h0
    simp [h0] at h
  simp only [hpos, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  have hparC : checkParentConsistency stars pars = true := by
    by_contra hpc
    have hpc' : checkParentConsistency stars pars = false := Bool.eq_false_iff.mpr hpc
    simp [hpc'] at h
  simp only [hparC, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
  rw [Bool.and_eq_true] at h
  rcases h with ⟨hres1, hfinal⟩
  let worldNums : List ℕ :=
    init ::
      (alts.map fun e => e.1.2) ++
      (stars.flatMap fun e => e.1.2 :: e.2) ++
      (pars.flatMap fun e => [e.1, e.2]) ++
      (steps.map fun e => e.1.2)
  let m : ℕ := 1 + worldNums.foldr max 0
  have hlt_m : ∀ x ∈ worldNums, x < m := by
    intro x hx
    suffices ∀ xs : List ℕ, x ∈ xs → x ≤ xs.foldr max 0 by
      have := this worldNums hx; omega
    intro xs hxs
    induction xs with
    | nil => cases hxs
    | cons y ys ih =>
      simp only [List.foldr_cons]
      rcases List.mem_cons.mp hxs with rfl | hmem
      · exact le_max_left _ _
      · exact (ih hmem).trans (le_max_right _ _)
  have hinit_lt : init < m := hlt_m init List.mem_cons_self
  have hstar_child_lt : ∀ {e : StarEntry}, e ∈ stars → ∀ j ∈ e.2, j < m := by
    intro e he j hj
    apply hlt_m j
    simp only [worldNums, List.mem_cons, List.mem_append, List.mem_flatMap]
    exact Or.inl (Or.inl (Or.inr ⟨e, he, Or.inr hj⟩))
  have hpar_lt : ∀ {pe : ParEntry}, pe ∈ pars → pe.1 < m ∧ pe.2 < m := by
    intro pe hpe
    constructor <;> apply hlt_m _ <;>
      simp only [worldNums, List.mem_cons, List.mem_append, List.mem_flatMap]
    · exact Or.inl (Or.inr ⟨pe, hpe, by simp⟩)
    · exact Or.inl (Or.inr ⟨pe, hpe, by simp⟩)
  have hstep_lt : ∀ {st : StepEntry}, st ∈ steps → st.1.2 < m := by
    intro st hst
    apply hlt_m st.1.2
    simp only [worldNums, List.mem_cons, List.mem_append, List.mem_map]
    exact Or.inr ⟨st, hst, rfl⟩
  let P : PartialConcretization ℕ :=
    { size := m
      init := ⟨init, hinit_lt⟩
      alt := fun l i =>
        (findAlt alts l i.val).map fun b => if b then Choice.right else Choice.left
      star := fun l i =>
        match hfs : stars.find? (fun e => e.1.1 == l && e.1.2 == i.val) with
        | none => none
        | some e =>
            some (e.2.attach.map fun ⟨j, hj⟩ =>
              ⟨j, hstar_child_lt (List.mem_of_find?_eq_some hfs) j hj⟩) }
  simp only [checkParentConsistency_eq] at hparC
  simp only [Bool.and_eq_true, List.all_eq_true] at hparC
  rcases hparC with ⟨hpar1, hpar2⟩
  have hedge_par : ∀ {i j : Fin m}, P.Edge i j → findParent pars j.val = some i.val := by
    intro i j hE
    rw [PartialConcretization.edge_iff] at hE
    rcases hE with ⟨l, js, hjs, hj⟩
    simp only [P] at hjs
    split at hjs <;> rename_i hfs
    · cases hjs
    · cases hjs
      rw [List.mem_map] at hj
      rcases hj with ⟨⟨j', hj'⟩, _, hjeq⟩
      have hjv : j' = j.val := congrArg Fin.val hjeq
      subst hjv
      have he_mem : _ ∈ stars := List.mem_of_find?_eq_some hfs
      have he_eq : _ := List.find?_some hfs
      simp only [Bool.and_eq_true, beq_iff_eq] at he_eq
      have hchk := hpar1 _ he_mem j.val hj'
      cases hfp : findParent pars j.val with
      | none => simp [hfp] at hchk
      | some p =>
        simp only [hfp, Option.elim_some, beq_iff_eq] at hchk
        rw [hchk, he_eq.2]
  have hinjP : P.IsInjective := by
    rw [PartialConcretization.isInjective_iff]
    intro i₁ i₂ j h₁ h₂
    have h1 := hedge_par h₁
    have h2 := hedge_par h₂
    exact Fin.ext (Option.some.inj (h1.symm.trans h2))
  have hfindPar_parent : ∀ {j p : ℕ}, findParent pars j = some p →
      ∃ (hj : j < m) (hp : p < m), P.parent? ⟨j, hj⟩ = some ⟨p, hp⟩ := by
    intro j p hfp
    simp only [findParent_eq_find] at hfp
    cases hfind : pars.find? (fun e => e.1 == j) with
    | none => simp [hfind] at hfp
    | some pe =>
      rw [hfind, Option.map_some, Option.some.injEq] at hfp
      have hpe_mem : pe ∈ pars := List.mem_of_find?_eq_some hfind
      have hpe1 : pe.1 = j := by simpa [beq_iff_eq] using List.find?_some hfind
      have ⟨hj, hp⟩ := hpar_lt hpe_mem
      rw [hpe1] at hj
      rw [hfp] at hp
      refine ⟨hj, hp, P.parent?_eq_some_of_edge hinjP ?_⟩
      have hany := hpar2 pe hpe_mem
      rw [List.any_eq_true] at hany
      rcases hany with ⟨e, he_mem, he_ok⟩
      simp only [Bool.and_eq_true, beq_iff_eq, List.any_eq_true] at he_ok
      rcases he_ok with ⟨⟨he12, ⟨j', hj', hj'eq⟩⟩, hfs_ok⟩
      rw [hpe1] at hj'eq; subst hj'eq
      rw [hfp] at he12
      cases hfs : stars.find? (fun e' => e'.1.1 == e.1.1 && e'.1.2 == e.1.2) with
      | none => simp [findStar_eq_find, hfs] at hfs_ok
      | some e' =>
        simp only [findStar_eq_find, hfs, Option.map_some, Option.elim_some, beq_iff_eq] at hfs_ok
        rw [PartialConcretization.edge_iff]
        refine ⟨e.1.1,
          e'.2.attach.map fun ⟨j', hj'⟩ =>
            ⟨j', hstar_child_lt (List.mem_of_find?_eq_some hfs) j' hj'⟩, ?_, ?_⟩
        · dsimp only [P]
          split
          · rename_i hnone; rw [← he12, hfs] at hnone; cases hnone
          · rename_i e'' hsome; rw [← he12, hfs] at hsome; cases hsome; rfl
        · rw [List.mem_map]
          have hj_e' : j' ∈ e'.2 := by rwa [hfs_ok]
          exact ⟨⟨j', hj_e'⟩, List.mem_attach _ _, rfl⟩
  set stepFn : Bool × List StepEntry → StepEntry → Bool × List StepEntry :=
    fun acc st =>
      if acc.1 && checkOneStep nodes alts stars pars acc.2 st then (true, st :: acc.2)
      else (false, acc.2)
  have hfold_sound : ∀ (todo : List StepEntry) (acc : Bool × List StepEntry),
      (∀ st ∈ todo, st.1.2 < m) →
      (∀ st ∈ acc.2, ∃ (hk : st.1.1 < s.size) (hi : st.1.2 < m),
        P.evalFull ((rpnSubexprs s)[st.1.1]'(by rw [length_rpnSubexprs]; exact hk)) ⟨st.1.2, hi⟩ =
          some st.2) →
      (todo.foldl stepFn acc).1 = true →
      ∀ st ∈ (todo.foldl stepFn acc).2,
        ∃ (hk : st.1.1 < s.size) (hi : st.1.2 < m),
          P.evalFull ((rpnSubexprs s)[st.1.1]'(by rw [length_rpnSubexprs]; exact hk))
            ⟨st.1.2, hi⟩ = some st.2 := by
    intro todo
    induction todo with
    | nil => intro acc _ hacc _; exact hacc
    | cons st rest ih =>
      intro acc htodo hacc hres
      have hst_m : st.1.2 < m := htodo st List.mem_cons_self
      have hrest_m : ∀ x ∈ rest, x.1.2 < m := fun x hx => htodo x (List.mem_cons_of_mem _ hx)
      have hfalse_stay : ∀ (ls : List StepEntry) (v : List StepEntry),
          (ls.foldl stepFn (false, v)).1 = false := by
        intro ls
        induction ls with
        | nil => intro _; rfl
        | cons st0 ls ihls =>
          intro v
          simp only [List.foldl_cons]
          have hs0 : stepFn (false, v) st0 = (false, v) := rfl
          rw [hs0]; exact ihls v
      simp only [List.foldl_cons] at hres ⊢
      by_cases hcond : (acc.1 && checkOneStep nodes alts stars pars acc.2 st) = true
      · have hstep_eq : stepFn acc st = (true, st :: acc.2) := by
          simp only [stepFn, hcond, ↓reduceIte]
        rw [hstep_eq] at hres ⊢
        refine ih (true, st :: acc.2) hrest_m (fun e he => ?_) hres
        rcases List.mem_cons.mp he with he_eq | he'
        · subst e
          have hchk : checkOneStep nodes alts stars pars acc.2 st = true :=
            (Bool.and_eq_true _ _).mp hcond |>.2
          simp only [checkOneStep_eq] at hchk
          have hk_lt : st.1.1 < nodes.length := by
            by_contra hge
            have hdec_f : decide (st.1.1 < nodes.length) = false := decide_eq_false hge
            simp [hdec_f] at hchk
          have hdec_lt : decide (st.1.1 < nodes.length) = true := decide_eq_true hk_lt
          simp only [hdec_lt, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hchk
          have hk_s : st.1.1 < s.size := by omega
          refine ⟨hk_s, hst_m, ?_⟩
          have hnm := hmatchNodes st.1.1 hk_s
          set nd := nodes.getD st.1.1 (0, (0, 0))
          have hget_sub : (rpnSubexprs s)[st.1.1]? =
              some ((rpnSubexprs s)[st.1.1]'(by rw [length_rpnSubexprs]; exact hk_s)) :=
            List.getElem?_eq_getElem (by rw [length_rpnSubexprs]; exact hk_s)
          have hfind_sound : ∀ {k' i' : ℕ} {u' : List Bool},
              findStep acc.2 k' i' = some u' →
              ∀ (e' : FullSRegex Bool ℕ), (rpnSubexprs s)[k']? = some e' →
              ∀ (hi' : i' < m), P.evalFull e' ⟨i', hi'⟩ = some u' := by
            intro k' i' u' hf e' he' hi'
            simp only [findStep_eq_find] at hf
            cases hfd : acc.2.find? (fun e => e.1.1 == k' && e.1.2 == i') with
            | none => simp [hfd] at hf
            | some ent =>
              rw [hfd, Option.map_some, Option.some.injEq] at hf
              have hent_mem := List.mem_of_find?_eq_some hfd
              have hent_eq := List.find?_some hfd
              simp only [Bool.and_eq_true, beq_iff_eq] at hent_eq
              obtain ⟨hk', hi'', heval'⟩ := hacc ent hent_mem
              have hsub_eq :
                  ((rpnSubexprs s)[ent.1.1]'(by rw [length_rpnSubexprs]; exact hk')) = e' := by
                have h1 := List.getElem?_eq_getElem (l := rpnSubexprs s)
                  (i := ent.1.1) (by rw [length_rpnSubexprs]; exact hk')
                have h2 : (rpnSubexprs s)[ent.1.1]? = some e' := by rw [hent_eq.1, he']
                exact Option.some.inj (h1.symm.trans h2)
              rw [← hsub_eq, ← hf]
              have hfin : (⟨i', hi'⟩ : Fin m) = ⟨ent.1.2, hi''⟩ := Fin.ext hent_eq.2.symm
              rw [hfin]; exact heval'
          simp only [nodeMatches_iff] at hnm
          rw [hget_sub] at hnm
          generalize he_def :
              (rpnSubexprs s)[st.1.1]'(by rw [length_rpnSubexprs]; exact hk_s) = cur at hnm ⊢
          cases cur with
          | empty => simp [hnm] at hchk
          | epsilon =>
            simp only [hnm, show (1 == 0) = false by decide, beq_self_eq_true,
              Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hchk
            rw [PartialConcretization.evalFull_epsilon, hchk]
          | char a =>
            cases a
            · simp only [hnm, show (2 == 0) = false by decide, show (2 == 1) = false by decide,
                beq_self_eq_true, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at hchk
              rw [PartialConcretization.evalFull_char, hchk]
            · simp only [hnm, show (3 == 0) = false by decide, show (3 == 1) = false by decide,
                show (3 == 2) = false by decide, beq_self_eq_true, Bool.false_eq_true,
                ↓reduceIte, beq_iff_eq] at hchk
              rw [PartialConcretization.evalFull_char, hchk]
          | concat r t =>
            rcases hnm with ⟨htok4, _, _, hc1, hc2⟩
            simp only [Nat.sub_zero] at hc1 hc2
            simp only [htok4, show (4 == 0) = false by decide, show (4 == 1) = false by decide,
              show (4 == 2) = false by decide, show (4 == 3) = false by decide,
              beq_self_eq_true, Bool.false_eq_true, ↓reduceIte] at hchk
            cases hf1 : findStep acc.2 nd.2.1 st.1.2 with
            | none => simp [hf1] at hchk
            | some u₁ =>
              cases hf2 : findStep acc.2 nd.2.2 st.1.2 with
              | none => simp [hf1, hf2] at hchk
              | some u₂ =>
                simp only [hf1, hf2, Option.elim_some, beq_iff_eq] at hchk
                rw [PartialConcretization.evalFull_concat,
                  hfind_sound hf1 r hc1 hst_m, hfind_sound hf2 t hc2 hst_m, hchk]
          | up r =>
            rcases hnm with ⟨htok5, _, hc1⟩
            simp only [Nat.sub_zero] at hc1
            simp only [htok5, show (5 == 0) = false by decide, show (5 == 1) = false by decide,
              show (5 == 2) = false by decide, show (5 == 3) = false by decide,
              show (5 == 4) = false by decide, beq_self_eq_true, Bool.false_eq_true,
              ↓reduceIte] at hchk
            cases hfp : findParent pars st.1.2 with
            | none => simp [hfp] at hchk
            | some p =>
              cases hf1 : findStep acc.2 nd.2.1 p with
              | none => simp [hfp, hf1] at hchk
              | some u₁ =>
                simp only [hfp, hf1, Option.elim_some, beq_iff_eq] at hchk
                obtain ⟨_, hp, hpar⟩ := hfindPar_parent hfp
                rw [PartialConcretization.evalFull_up, hpar]
                dsimp only
                rw [hfind_sound hf1 r hc1 hp, hchk]
          | alt l r t =>
            rcases hnm with ⟨htokA, _, _, hc1, hc2⟩
            simp only [Nat.sub_zero] at hc1 hc2
            have hne0 : (2 * l + 6 == 0) = false := beq_false_of_ne (by omega)
            have hne1 : (2 * l + 6 == 1) = false := beq_false_of_ne (by omega)
            have hne2 : (2 * l + 6 == 2) = false := beq_false_of_ne (by omega)
            have hne3 : (2 * l + 6 == 3) = false := beq_false_of_ne (by omega)
            have hne4 : (2 * l + 6 == 4) = false := beq_false_of_ne (by omega)
            have hne5 : (2 * l + 6 == 5) = false := beq_false_of_ne (by omega)
            have hev : ((2 * l + 6) % 2 == 0) = true := beq_iff_eq.mpr (by omega)
            have hdiv : (2 * l + 6 - 6) / 2 = l := by omega
            simp only [htokA, hne0, hne1, hne2, hne3, hne4, hne5, hev, hdiv,
              Bool.false_eq_true, ↓reduceIte] at hchk
            cases hfa : findAlt alts l st.1.2 with
            | none => simp [hfa] at hchk
            | some b =>
              simp only [hfa, Option.elim_some] at hchk
              rw [PartialConcretization.evalFull_alt]
              have haltP : P.alt l ⟨st.1.2, hst_m⟩ = some (if b then .right else .left) := by
                simp [P, hfa]
              rw [haltP]
              cases b
              · simp only [Bool.false_eq_true, ↓reduceIte] at hchk ⊢
                cases hf1 : findStep acc.2 nd.2.1 st.1.2 with
                | none => simp [hf1] at hchk
                | some u₁ =>
                  simp only [hf1, Option.elim_some, beq_iff_eq] at hchk
                  rw [hfind_sound hf1 r hc1 hst_m, hchk]
              · simp only [↓reduceIte] at hchk ⊢
                cases hf2 : findStep acc.2 nd.2.2 st.1.2 with
                | none => simp [hf2] at hchk
                | some u₂ =>
                  simp only [hf2, Option.elim_some, beq_iff_eq] at hchk
                  rw [hfind_sound hf2 t hc2 hst_m, hchk]
          | star l r =>
            rcases hnm with ⟨htokS, _, hc1⟩
            simp only [Nat.sub_zero] at hc1
            have hne0 : (2 * l + 7 == 0) = false := beq_false_of_ne (by omega)
            have hne1 : (2 * l + 7 == 1) = false := beq_false_of_ne (by omega)
            have hne2 : (2 * l + 7 == 2) = false := beq_false_of_ne (by omega)
            have hne3 : (2 * l + 7 == 3) = false := beq_false_of_ne (by omega)
            have hne4 : (2 * l + 7 == 4) = false := beq_false_of_ne (by omega)
            have hne5 : (2 * l + 7 == 5) = false := beq_false_of_ne (by omega)
            have hodd : ((2 * l + 7) % 2 == 0) = false := beq_false_of_ne (by omega)
            have hdiv : (2 * l + 7 - 7) / 2 = l := by omega
            simp only [htokS, hne0, hne1, hne2, hne3, hne4, hne5, hodd, hdiv,
              Bool.false_eq_true, ↓reduceIte] at hchk
            cases hfs : stars.find? (fun e => e.1.1 == l && e.1.2 == st.1.2) with
            | none => simp [findStar_eq_find, hfs] at hchk
            | some se =>
              simp only [findStar_eq_find, hfs, Option.map_some, Option.elim_some, Bool.and_eq_true,
                List.all_eq_true, beq_iff_eq] at hchk
              rcases hchk with ⟨hall, hflat⟩
              rw [PartialConcretization.evalFull_star]
              have hstarP : P.star l ⟨st.1.2, hst_m⟩ =
                  some (se.2.attach.map fun ⟨j, hj⟩ =>
                    ⟨j, hstar_child_lt (List.mem_of_find?_eq_some hfs) j hj⟩) := by
                dsimp only [P]
                split
                · rename_i hnone; rw [hfs] at hnone; cases hnone
                · rename_i se' hsome; rw [hfs] at hsome; cases hsome; rfl
              rw [hstarP]
              have hmap : ∀ (js : List ℕ) (hjm : ∀ j ∈ js, j < m)
                  (hjs_ok : ∀ j ∈ js, (findStep acc.2 nd.2.1 j).isSome),
                  ∃ us : List (List Bool),
                    (js.attach.map fun ⟨j, hj⟩ => (⟨j, hjm j hj⟩ : Fin m)).mapM (P.evalFull r) =
                      some us ∧
                    us.flatten = starConcatWords acc.2 nd.2.1 js := by
                intro js
                induction js with
                | nil => intro _ _; exact ⟨[], rfl, rfl⟩
                | cons j js ihjs =>
                  intro hjm hjs_ok
                  have hso : (findStep acc.2 nd.2.1 j).isSome := hjs_ok j List.mem_cons_self
                  cases hf : findStep acc.2 nd.2.1 j with
                  | none => simp [hf] at hso
                  | some u₀ =>
                    obtain ⟨us', hus', hfl'⟩ := ihjs
                      (fun j' hj' => hjm j' (List.mem_cons_of_mem _ hj'))
                      (fun j' hj' => hjs_ok j' (List.mem_cons_of_mem _ hj'))
                    refine ⟨u₀ :: us', ?_, ?_⟩
                    · have hcons_att :
                          ((j :: js).attach.map fun ⟨x, hx⟩ => (⟨x, hjm x hx⟩ : Fin m)) =
                          ⟨j, hjm j List.mem_cons_self⟩ ::
                            (js.attach.map fun ⟨x, hx⟩ =>
                              (⟨x, hjm x (List.mem_cons_of_mem _ hx)⟩ : Fin m)) := by
                        simp [List.attach_cons]
                      rw [hcons_att, List.mapM_cons,
                        hfind_sound hf r hc1 (hjm j List.mem_cons_self), hus']
                      rfl
                    · have hfold_app : ∀ (ls : List ℕ) (buf : List Bool),
                          ls.foldl (fun b x => b ++ (findStep acc.2 nd.2.1 x).getD []) buf =
                          buf ++ starConcatWords acc.2 nd.2.1 ls := by
                        intro ls
                        induction ls with
                        | nil => intro buf; simp [starConcatWords_eq_foldl]
                        | cons x ls ihls =>
                          intro buf
                          simp only [starConcatWords_eq_foldl, List.foldl_cons, List.nil_append]
                          rw [ihls, ihls, List.append_assoc]
                      simp only [starConcatWords_eq_foldl, List.foldl_cons, hf, Option.getD_some,
                        List.nil_append, List.flatten_cons, hfl']
                      exact (hfold_app js u₀).symm
              obtain ⟨us, hus, hfl⟩ := hmap se.2
                (hstar_child_lt (List.mem_of_find?_eq_some hfs)) hall
              dsimp only
              rw [hus, Option.map_some, hfl, ← hflat]
        · exact hacc e he'
      · have hstep_eq : stepFn acc st = (false, acc.2) := by
          have hcf : (acc.1 && checkOneStep nodes alts stars pars acc.2 st) = false :=
            Bool.eq_false_iff.mpr hcond
          change (if acc.1 && checkOneStep nodes alts stars pars acc.2 st then
            (true, st :: acc.2) else (false, acc.2)) = _
          simp [hcf]
        rw [hstep_eq, hfalse_stay] at hres
        cases hres
  have hres_sound := hfold_sound steps (true, []) (fun _ h => hstep_lt h)
    (fun _ h => by cases h) hres1
  simp only [findStep_eq_find] at hfinal
  cases hf : (steps.foldl stepFn (true, [])).2.find?
      (fun e => e.1.1 == nodes.length - 1 && e.1.2 == init) with
  | none => simp [hf] at hfinal
  | some ent =>
    simp only [hf, Option.map_some, Option.elim_some, beq_iff_eq] at hfinal
    have hent_mem := List.mem_of_find?_eq_some hf
    have hent_eq := List.find?_some hf
    simp only [Bool.and_eq_true, beq_iff_eq] at hent_eq
    obtain ⟨hk, hi, heval⟩ := hres_sound ent hent_mem
    have hsub_s : ((rpnSubexprs s)[ent.1.1]'(by rw [length_rpnSubexprs]; exact hk)) = s := by
      have h1 := List.getElem?_eq_getElem (l := rpnSubexprs s) (i := ent.1.1)
        (by rw [length_rpnSubexprs]; exact hk)
      have h2 : (rpnSubexprs s)[ent.1.1]? = some s := by
        rw [hent_eq.1, hlenNodes, rpnSubexprs_last s]
      exact Option.some.inj (h1.symm.trans h2)
    have hinit_eq : (⟨ent.1.2, hi⟩ : Fin m) = P.init := Fin.ext hent_eq.2
    rw [hsub_s, hinit_eq, hfinal] at heval
    exact P.evalFull_mem_lang hinjP s heval

end Soundness

section TraceDedup

/-- `starConcatWords` agrees across any extension `ver₂` agreeing with `ver₁` on `js`. -/
theorem starConcatWords_congr {ver₁ ver₂ : List StepEntry} {c₁ : ℕ} {js : List ℕ}
    (hagree : ∀ k i u, findStep ver₁ k i = some u → findStep ver₂ k i = some u)
    (hall : ∀ j ∈ js, (findStep ver₁ c₁ j).isSome) :
    starConcatWords ver₁ c₁ js = starConcatWords ver₂ c₁ js := by
  suffices ∀ (ls : List ℕ) (buf : List Bool),
      (∀ j ∈ ls, (findStep ver₁ c₁ j).isSome) →
      ls.foldl (fun b j => b ++ (findStep ver₁ c₁ j).getD []) buf =
      ls.foldl (fun b j => b ++ (findStep ver₂ c₁ j).getD []) buf from
    this js [] hall
  intro ls
  induction ls with
  | nil => intro _ _; rfl
  | cons j ls ih =>
    intro buf hls
    have hj := hls j List.mem_cons_self
    rcases Option.isSome_iff_exists.mp hj with ⟨u, hu⟩
    have hu₂ := hagree c₁ j u hu
    simp only [List.foldl_cons, hu, hu₂, Option.getD_some]
    exact ih _ fun j' hj' => hls j' (List.mem_cons_of_mem _ hj')

/-- `checkOneStep` is monotone with respect to extending verified step lookups. -/
theorem checkOneStep_of_findStep_eq {nodes : List RPNNode} {alts : List AltEntry}
    {stars : List StarEntry} {pars : List ParEntry} {ver₁ ver₂ : List StepEntry} {st : StepEntry}
    (hagree : ∀ k i u, findStep ver₁ k i = some u → findStep ver₂ k i = some u)
    (h : checkOneStep nodes alts stars pars ver₁ st = true) :
    checkOneStep nodes alts stars pars ver₂ st = true := by
  simp only [checkOneStep_eq] at h ⊢
  set nd := nodes.getD st.1.1 (0, (0, 0))
  split_ifs at h ⊢ with h0 h1 h2 h3 h4 h5 h6 h7
  · exact h
  · exact h
  · exact h
  · cases hf1 : findStep ver₁ nd.2.1 st.1.2 with
    | none => simp [hf1] at h
    | some u₁ =>
      cases hf2 : findStep ver₁ nd.2.2 st.1.2 with
      | none => simp [hf1, hf2] at h
      | some u₂ =>
        simp only [hf1, hf2, Option.elim_some] at h
        simp [hagree _ _ _ hf1, hagree _ _ _ hf2, h]
  · cases hfp : findParent pars st.1.2 with
    | none => simp [hfp] at h
    | some p =>
      cases hf1 : findStep ver₁ nd.2.1 p with
      | none => simp [hfp, hf1] at h
      | some u₁ =>
        simp only [hfp, hf1, Option.elim_some] at h
        simp [hagree _ _ _ hf1, h]
  · cases hfa : findAlt alts ((nd.1 - 6) / 2) st.1.2 with
    | none => simp [hfa] at h
    | some b =>
      simp only [hfa, Option.elim_some] at h ⊢
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
        cases hf1 : findStep ver₁ nd.2.1 st.1.2 with
        | none => simp [hf1] at h
        | some u₁ =>
          simp only [hf1, Option.elim_some] at h
          simp [hagree _ _ _ hf1, h]
      · simp only [↓reduceIte] at h ⊢
        cases hf2 : findStep ver₁ nd.2.2 st.1.2 with
        | none => simp [hf2] at h
        | some u₂ =>
          simp only [hf2, Option.elim_some] at h
          simp [hagree _ _ _ hf2, h]
  · cases hfs : findStar stars ((nd.1 - 7) / 2) st.1.2 with
    | none => simp [hfs] at h
    | some js =>
      simp only [hfs, Option.elim_some, Bool.and_eq_true, List.all_eq_true] at h ⊢
      refine ⟨fun j hj => ?_, ?_⟩
      · rcases Option.isSome_iff_exists.mp (h.1 j hj) with ⟨u, hu⟩
        simp [hagree _ _ _ hu]
      · rw [← starConcatWords_congr hagree h.1]
        exact h.2

/-- Auxiliary order-preserving key deduplication tracking previously kept keys `seen`. -/
@[expose] def dedupStepsAux (seen : List (ℕ × ℕ)) : List StepEntry → List StepEntry
  | [] => []
  | st :: rest =>
      if st.1 ∈ seen then dedupStepsAux seen rest
      else st :: dedupStepsAux (st.1 :: seen) rest

/-- Deduplicate a raw trace by keeping the first occurrence of each `(nodeIdx, world)` key. -/
@[expose] def dedupSteps (xs : List StepEntry) : List StepEntry :=
  dedupStepsAux [] xs

/-- `dedupSteps` starts `dedupStepsAux` with an empty seen-key list. -/
theorem dedupSteps_eq_aux (xs : List StepEntry) : dedupSteps xs = dedupStepsAux [] xs := rfl

/-- Every entry retained by `dedupStepsAux` belongs to the input trace. -/
theorem mem_of_mem_dedupStepsAux {seen : List (ℕ × ℕ)} {xs : List StepEntry}
    {st : StepEntry} (h : st ∈ dedupStepsAux seen xs) : st ∈ xs := by
  induction xs generalizing seen with
  | nil => cases h
  | cons x rest ih =>
    unfold dedupStepsAux at h
    split_ifs at h
    · exact List.mem_cons_of_mem _ (ih h)
    · rcases List.mem_cons.mp h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih hr)

/-- `dedupStepsAux` emits pairwise distinct keys disjoint from `seen`. -/
theorem dedupStepsAux_nodup_and_disjoint (seen : List (ℕ × ℕ)) (xs : List StepEntry) :
    ((dedupStepsAux seen xs).map Prod.fst).Nodup ∧
      ∀ st ∈ dedupStepsAux seen xs, st.1 ∉ seen := by
  induction xs generalizing seen with
  | nil => exact ⟨List.nodup_nil, fun _ h => by cases h⟩
  | cons x rest ih =>
    unfold dedupStepsAux
    split_ifs with hmem
    · exact ih seen
    · obtain ⟨hnd, hdis⟩ := ih (x.1 :: seen)
      refine ⟨?_, ?_⟩
      · rw [List.map_cons, List.nodup_cons]
        refine ⟨fun h => ?_, hnd⟩
        rw [List.mem_map] at h
        rcases h with ⟨st, hst, heq⟩
        exact hdis st hst (by rw [heq]; exact List.mem_cons_self)
      · intro st hst
        rcases List.mem_cons.mp hst with rfl | hr
        · exact hmem
        · intro hs; exact hdis st hr (List.mem_cons_of_mem _ hs)

/-- Every key in `xs` is either already in `seen` or present in `dedupStepsAux seen xs`. -/
theorem dedupStepsAux_keys_mem {seen : List (ℕ × ℕ)} {xs : List StepEntry}
    {st : StepEntry} (h : st ∈ xs) :
    st.1 ∈ seen ∨ ∃ u, (st.1, u) ∈ dedupStepsAux seen xs := by
  induction xs generalizing seen with
  | nil => cases h
  | cons x rest ih =>
    unfold dedupStepsAux
    rcases List.mem_cons.mp h with rfl | hr
    · split_ifs with hmem
      · exact Or.inl hmem
      · exact Or.inr ⟨st.2, List.mem_cons_self⟩
    · split_ifs with hmem
      · exact ih hr
      · rcases ih (seen := x.1 :: seen) hr with hseen | ⟨u, hu⟩
        · rcases List.mem_cons.mp hseen with heq | hs
          · exact Or.inr ⟨x.2, by rw [heq]; exact List.mem_cons_self⟩
          · exact Or.inl hs
        · exact Or.inr ⟨u, List.mem_cons_of_mem _ hu⟩

/-- Deduplicating a functionally consistent, step-valid trace preserves verifier fold acceptance. -/
theorem dedupStepsAux_foldl {nodes : List RPNNode} {alts : List AltEntry}
    {stars : List StarEntry} {pars : List ParEntry}
    {seen : List (ℕ × ℕ)} {xs rawAcc ver : List StepEntry}
    (hfn : ∀ e₁ e₂, (e₁ ∈ xs ∨ e₁ ∈ rawAcc ∨ e₁ ∈ ver) →
      (e₂ ∈ xs ∨ e₂ ∈ rawAcc ∨ e₂ ∈ ver) → e₁.1 = e₂.1 → e₁.2 = e₂.2)
    (hseen : ∀ k ∈ seen, ∃ u, (k, u) ∈ ver)
    (hraw_keys : ∀ st ∈ rawAcc, st.1 ∈ seen)
    (hraw : ∀ idx (hidx : idx < xs.length),
      checkOneStep nodes alts stars pars ((xs.take idx).reverse ++ rawAcc) (xs[idx]'hidx) = true) :
    (dedupStepsAux seen xs).foldl
      (fun acc st =>
        if acc.1 && checkOneStep nodes alts stars pars acc.2 st then (true, st :: acc.2)
        else (false, acc.2))
      (true, ver) = (true, (dedupStepsAux seen xs).reverse ++ ver) := by
  induction xs generalizing seen rawAcc ver with
  | nil => rfl
  | cons st rest ih =>
    have hraw_rest : ∀ idx (hidx : idx < rest.length),
        checkOneStep nodes alts stars pars ((rest.take idx).reverse ++ (st :: rawAcc))
          (rest[idx]'hidx) = true := by
      intro idx hidx
      have h := hraw (idx + 1) (by simp; omega)
      simpa [List.take_succ_cons, List.reverse_cons, List.append_assoc] using h
    unfold dedupStepsAux
    split_ifs with hmem
    · refine ih (rawAcc := st :: rawAcc) (ver := ver) ?_ hseen ?_ hraw_rest
      · intro e₁ e₂ h₁ h₂
        refine hfn e₁ e₂ ?_ ?_
        · rcases h₁ with a | b | c
          · exact Or.inl (List.mem_cons_of_mem _ a)
          · rcases List.mem_cons.mp b with rfl | b'
            · exact Or.inl List.mem_cons_self
            · exact Or.inr (Or.inl b')
          · exact Or.inr (Or.inr c)
        · rcases h₂ with a | b | c
          · exact Or.inl (List.mem_cons_of_mem _ a)
          · rcases List.mem_cons.mp b with rfl | b'
            · exact Or.inl List.mem_cons_self
            · exact Or.inr (Or.inl b')
          · exact Or.inr (Or.inr c)
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact hmem
        · exact hraw_keys e he'
    · have hchk_raw : checkOneStep nodes alts stars pars rawAcc st = true := by
        have h0 := hraw 0 (by simp)
        simpa using h0
      have hchk_ver : checkOneStep nodes alts stars pars ver st = true := by
        refine checkOneStep_of_findStep_eq ?_ hchk_raw
        intro k i u hf
        simp only [findStep_eq_find] at hf ⊢
        cases hfd : rawAcc.find? (fun e => e.1.1 == k && e.1.2 == i) with
        | none => simp [hfd] at hf
        | some e₁ =>
          rw [hfd, Option.map_some, Option.some.injEq] at hf
          have he₁_mem := List.mem_of_find?_eq_some hfd
          have he₁_eq := List.find?_some hfd
          simp only [Bool.and_eq_true, beq_iff_eq] at he₁_eq
          have hk_seen : (k, i) ∈ seen := by
            have := hraw_keys e₁ he₁_mem
            rwa [show e₁.1 = (k, i) from Prod.ext he₁_eq.1 he₁_eq.2] at this
          obtain ⟨u', hu'⟩ := hseen (k, i) hk_seen
          have hsome : (ver.find? fun e => e.1.1 == k && e.1.2 == i).isSome :=
            List.find?_isSome.mpr ⟨((k, i), u'), hu', by simp⟩
          rcases Option.isSome_iff_exists.mp hsome with ⟨e₂, he₂⟩
          have he₂_mem := List.mem_of_find?_eq_some he₂
          have he₂_eq := List.find?_some he₂
          simp only [Bool.and_eq_true, beq_iff_eq] at he₂_eq
          have heq2 : e₂.2 = e₁.2 :=
            hfn e₂ e₁ (Or.inr (Or.inr he₂_mem)) (Or.inr (Or.inl he₁_mem))
              (Prod.ext (he₂_eq.1.trans he₁_eq.1.symm) (he₂_eq.2.trans he₁_eq.2.symm))
          simp [he₂, heq2, hf]
      simp only [List.foldl_cons, Bool.true_and, hchk_ver, ↓reduceIte, List.reverse_cons,
        List.append_assoc, List.singleton_append]
      refine ih (seen := st.1 :: seen) (rawAcc := st :: rawAcc) (ver := st :: ver) ?_ ?_ ?_
        hraw_rest
      · intro e₁ e₂ h₁ h₂
        refine hfn e₁ e₂ ?_ ?_
        · rcases h₁ with a | b | c
          · exact Or.inl (List.mem_cons_of_mem _ a)
          · rcases List.mem_cons.mp b with rfl | b'
            · exact Or.inl List.mem_cons_self
            · exact Or.inr (Or.inl b')
          · rcases List.mem_cons.mp c with rfl | c'
            · exact Or.inl List.mem_cons_self
            · exact Or.inr (Or.inr c')
        · rcases h₂ with a | b | c
          · exact Or.inl (List.mem_cons_of_mem _ a)
          · rcases List.mem_cons.mp b with rfl | b'
            · exact Or.inl List.mem_cons_self
            · exact Or.inr (Or.inl b')
          · rcases List.mem_cons.mp c with rfl | c'
            · exact Or.inl List.mem_cons_self
            · exact Or.inr (Or.inr c')
      · intro k hk
        rcases List.mem_cons.mp hk with rfl | hk'
        · exact ⟨st.2, List.mem_cons_self⟩
        · obtain ⟨u, hu⟩ := hseen k hk'
          exact ⟨u, List.mem_cons_of_mem _ hu⟩
      · intro e he
        rcases List.mem_cons.mp he with rfl | he'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hraw_keys e he')

end TraceDedup

section EncodingHelpers

/-- `(encNat n).length = n.size`. -/
theorem length_encNat_eq_size' (n : ℕ) : (encNat n).length = n.size := by
  simpa [NatCodec.nat_apply] using NatCodec.length_encNat NatCodec.nat n

/-- Binary encoding length is monotone in `n`. -/
theorem length_encNat_mono {a b : ℕ} (h : a ≤ b) :
    (encNat a).length ≤ (encNat b).length := by
  rw [length_encNat_eq_size', length_encNat_eq_size']
  exact Nat.size_le_size h

/-- Incrementing `n` increases `(encNat n).length` by at most `1`. -/
theorem length_encNat_succ_le (n : ℕ) :
    (encNat (n + 1)).length ≤ (encNat n).length + 1 := by
  rw [length_encNat_eq_size', length_encNat_eq_size']
  have h1 : n < 2 ^ n.size := Nat.lt_size_self n
  have h2 : 1 ≤ 2 ^ n.size := Nat.one_le_two_pow
  exact Nat.size_le.mpr (by rw [Nat.pow_succ]; omega)

/-- `(encNat n).length ≤ n`. -/
theorem length_encNat_le_self' (n : ℕ) : (encNat n).length ≤ n := by
  rw [length_encNat_eq_size']
  exact Nat.size_le.mpr Nat.lt_two_pow_self

/-- Every label in `s.labelsList` occurs as an alternation or star token in `fullToRPN s`. -/
theorem mem_fullToRPN_of_mem_labelsList (s : FullSRegex Bool ℕ) :
    ∀ l ∈ s.labelsList, (2 * l + 6) ∈ fullToRPN s ∨ (2 * l + 7) ∈ fullToRPN s := by
  induction s with
  | empty | epsilon | char => intro _ h; cases h
  | concat r t ihr iht =>
    intro l hl
    simp only [FullSRegex.labelsList_concat, List.mem_append] at hl
    simp only [fullToRPN_concat, List.mem_append]
    rcases hl with hr | ht
    · rcases ihr l hr with h | h <;> [exact Or.inl (Or.inl (Or.inl h));
        exact Or.inr (Or.inl (Or.inl h))]
    · rcases iht l ht with h | h <;> [exact Or.inl (Or.inl (Or.inr h));
        exact Or.inr (Or.inl (Or.inr h))]
  | up r ihr =>
    intro l hl
    simp only [FullSRegex.labelsList_up] at hl
    simp only [fullToRPN_up, List.mem_append]
    rcases ihr l hl with h | h <;> [exact Or.inl (Or.inl h); exact Or.inr (Or.inl h)]
  | alt l₀ r t ihr iht =>
    intro l hl
    simp only [FullSRegex.labelsList_alt, List.mem_cons, List.mem_append] at hl
    simp only [fullToRPN_alt, List.mem_append, List.mem_singleton]
    rcases hl with rfl | hr | ht
    · exact Or.inl (Or.inr rfl)
    · rcases ihr l hr with h | h <;> [exact Or.inl (Or.inl (Or.inl h));
        exact Or.inr (Or.inl (Or.inl h))]
    · rcases iht l ht with h | h <;> [exact Or.inl (Or.inl (Or.inr h));
        exact Or.inr (Or.inl (Or.inr h))]
  | star l₀ r ihr =>
    intro l hl
    simp only [FullSRegex.labelsList_star, List.mem_cons] at hl
    simp only [fullToRPN_star, List.mem_append, List.mem_singleton]
    rcases hl with rfl | hr
    · exact Or.inr (Or.inr rfl)
    · rcases ihr l hr with h | h <;> [exact Or.inl (Or.inl h); exact Or.inr (Or.inl h)]

/-- Last node of `rpnNodesExpected base (.concat r t)`. -/
theorem rpnNodesExpected_last_concat (base : ℕ) (r t : FullSRegex Bool ℕ) :
    (rpnNodesExpected base (.concat r t))[r.size + t.size]? =
      some (4, (base + r.size - 1, base + r.size + t.size - 1)) := by
  simp only [rpnNodesExpected_concat]
  rw [List.getElem?_append_right (by simp [length_rpnNodesExpected])]
  simp [length_rpnNodesExpected]

/-- Last node of `rpnNodesExpected base (.up r)`. -/
theorem rpnNodesExpected_last_up (base : ℕ) (r : FullSRegex Bool ℕ) :
    (rpnNodesExpected base (.up r))[r.size]? = some (5, (base + r.size - 1, 0)) := by
  simp only [rpnNodesExpected_up]
  rw [List.getElem?_append_right (by rw [length_rpnNodesExpected])]
  simp [length_rpnNodesExpected]

/-- Last node of `rpnNodesExpected base (.alt l r t)`. -/
theorem rpnNodesExpected_last_alt (base l : ℕ) (r t : FullSRegex Bool ℕ) :
    (rpnNodesExpected base (.alt l r t))[r.size + t.size]? =
      some (2 * l + 6, (base + r.size - 1, base + r.size + t.size - 1)) := by
  simp only [rpnNodesExpected_alt]
  rw [List.getElem?_append_right (by simp [length_rpnNodesExpected])]
  simp [length_rpnNodesExpected]

/-- Last node of `rpnNodesExpected base (.star l r)`. -/
theorem rpnNodesExpected_last_star (base l : ℕ) (r : FullSRegex Bool ℕ) :
    (rpnNodesExpected base (.star l r))[r.size]? = some (2 * l + 7, (base + r.size - 1, 0)) := by
  simp only [rpnNodesExpected_star]
  rw [List.getElem?_append_right (by rw [length_rpnNodesExpected])]
  simp [length_rpnNodesExpected]

end EncodingHelpers

end Papers.arxiv_2608_18007

end
