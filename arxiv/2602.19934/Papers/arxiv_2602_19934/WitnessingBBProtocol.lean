module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ondřej Ježil, Dimitrios Tsintsilidas,
   "Parallelism and Adaptivity in Student-Teacher Witnessing", arXiv:2602.19934,
   https://arxiv.org/abs/2602.19934. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_19934.WitnessingBBModel
public import Papers.arxiv_2602_19934.BoundedArithmeticQE
import CslibFrontier.Computability.Complexity.Classes.Oracle.Closure
import CslibFrontier.Computability.Complexity.Classes.Oracle.PolyTime
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import Mathlib.Tactic.FinCases

/-!
# Student--Teacher Protocol Compilation for Bounded Replacement (`thm:bbwitness`)

This module proves soundness, cache provenance, and query-width bounds for the memoized Student
evaluator from `WitnessingBBModel`, completing Section 3.2 (`witnessing.tex:124-135`):

* `evalParTerm_prefix_and_sound`: evaluation agrees with `pvParNatStructure` for any total oracle
  defined by first-occurrence lookup in a cache extending the final run cache.
* `pvParTerm_student_witness`: compiles any witnessing `PVParLang i`-term into a
  `ST^{Σ^p_i}[O(1), poly(b)]` Student strategy.
* `thm_bb_witness` (`witnessing.tex:124-135`) and `thm_bb_witness_full`: full Student--Teacher
  witnessing theorems for `TPV i + BB(bΣ^b_{i+1}, b)` and `TPV i + BB(Σ^b_{i+1})`.
* `pvParTerm_round_decomposition`: explicit `PV_1` round functions for Section 5.1.
* `thm_tpv_kpt_witness` and `thm_t2_kpt_witness`: classical KPT witnessing into
  `ST^{Σ^p_i}[O(1), 1]` for `TPV i` and `T^i_2`.
-/

public section

namespace Papers.arxiv_2602_19934

open Cslib Cslib.Complexity Turing.MultiTapeTM FirstOrder FirstOrder.Language

/-! ### Soundness, cache provenance, and query-width invariants -/

/-- Cache provenance invariant: every `(v, r)` in `cache` came from some internal round `t < bound`
and index `j < Q` where the Student queried `codeToBits0 v` and Teacher replied `z` with
`r = bitsToCode0 z`. -/
private def CacheProvenance (zs : ℕ → List (List Bool))
    (queryAt : ℕ → List (List Bool)) (Q : ℕ) (bound : ℕ) (cache : List (ℕ × ℕ)) : Prop :=
  ∀ p ∈ cache, ∃ t < bound, ∃ j < Q,
    j < (queryAt t).length ∧ (queryAt t).getD j [] = codeToBits0 p.1 ∧
    p.2 = bitsToCode0 ((zs t).getD j [])

private theorem evalVecAux_prefix_and_sound {i k : ℕ} {b : PVFunc 0 1} {hb : IsValidBound b}
    {ts : Fin k → (PVParLang i).Term (Fin 1)}
    (ih : ∀ (j : Fin k) (t₀ x₀ : ℕ) (cache : List (ℕ × ℕ))
        (hist : List (List (List Bool))) (αFn : ℕ → ℕ → ℕ),
      (∃ suf, (evalParTerm b hb (ts j) t₀ x₀ cache hist).2 = cache ++ suf) ∧
      (∀ fullCache, (∃ suf, fullCache = (evalParTerm b hb (ts j) t₀ x₀ cache hist).2 ++ suf) →
        (∀ u v, αFn u v = if u = x₀ then (cacheLookup fullCache v).getD 0 else 0) →
        (evalParTerm b hb (ts j) t₀ x₀ cache hist).1 =
          @Term.realize (PVParLang i) ℕ (pvParNatStructure i b αFn) (Fin 1) ![x₀] (ts j))) :
    ∀ (t₀ x₀ : ℕ) (cache : List (ℕ × ℕ)) (hist : List (List (List Bool))) (αFn : ℕ → ℕ → ℕ),
      (∃ suf, (evalVecAux (fun j => parRounds (ts j)) (fun j => evalParTerm b hb (ts j))
          t₀ x₀ cache hist).2 = cache ++ suf) ∧
      (∀ fullCache,
        (∃ suf, fullCache = (evalVecAux (fun j => parRounds (ts j))
          (fun j => evalParTerm b hb (ts j)) t₀ x₀ cache hist).2 ++ suf) →
        (∀ u v, αFn u v = if u = x₀ then (cacheLookup fullCache v).getD 0 else 0) →
        (evalVecAux (fun j => parRounds (ts j)) (fun j => evalParTerm b hb (ts j))
          t₀ x₀ cache hist).1 =
          fun j => @Term.realize (PVParLang i) ℕ (pvParNatStructure i b αFn) (Fin 1)
            ![x₀] (ts j)) := by
  induction k with
  | zero =>
    intro _ _ cache _ _
    refine ⟨⟨[], by simp [evalVecAux_zero]⟩, fun _ _ _ => ?_⟩
    funext j; exact j.elim0
  | succ k ihK =>
    intro t₀ x₀ cache hist αFn
    simp only [evalVecAux_succ]
    obtain ⟨⟨s0, hs0⟩, h0sound⟩ := ih 0 t₀ x₀ cache hist αFn
    obtain ⟨⟨sr, hsr⟩, hrsound⟩ := ihK (ts := fun j => ts j.succ) (fun j => ih j.succ)
      (t₀ + parRounds (ts 0)) x₀ (evalParTerm b hb (ts 0) t₀ x₀ cache hist).2 hist αFn
    refine ⟨⟨s0 ++ sr, by rw [hsr, hs0, List.append_assoc]⟩, fun fullCache ⟨sf, hsf⟩ hα => ?_⟩
    have h0val := h0sound fullCache ⟨sr ++ sf, by rw [hsf, hsr, List.append_assoc]⟩ hα
    have hrval := hrsound fullCache ⟨sf, hsf⟩ hα
    funext j
    cases j using Fin.cases with
    | zero => exact h0val
    | succ j => exact congrFun hrval j

theorem evalParTerm_prefix_and_sound {i : ℕ} (b : PVFunc 0 1) (hb : IsValidBound b)
    (s : (PVParLang i).Term (Fin 1)) :
    ∀ (t₀ x₀ : ℕ) (cache : List (ℕ × ℕ)) (hist : List (List (List Bool))) (αFn : ℕ → ℕ → ℕ),
      (∃ suf, (evalParTerm b hb s t₀ x₀ cache hist).2 = cache ++ suf) ∧
      (∀ fullCache, (∃ suf, fullCache = (evalParTerm b hb s t₀ x₀ cache hist).2 ++ suf) →
        (∀ u v, αFn u v = if u = x₀ then (cacheLookup fullCache v).getD 0 else 0) →
        (evalParTerm b hb s t₀ x₀ cache hist).1 =
          @Term.realize (PVParLang i) ℕ (pvParNatStructure i b αFn) (Fin 1) ![x₀] s) := by
  induction s with
  | var a =>
    intro _ x₀ cache _ _
    refine ⟨⟨[], by simp [evalParTerm_var]⟩, fun _ _ _ => ?_⟩
    fin_cases a; rfl
  | func f ts ih =>
    cases f with
    | pv g =>
      intro t₀ x₀ cache hist αFn
      simp only [evalParTerm_pv]
      obtain ⟨hpref, hsound⟩ := evalVecAux_prefix_and_sound ih t₀ x₀ cache hist αFn
      refine ⟨hpref, fun fullCache hfc hα => ?_⟩
      change g.fn _ = g.fn _
      rw [hsound fullCache hfc hα]
    | alpha =>
      intro t₀ x₀ cache hist αFn
      simp only [evalParTerm_alpha]
      obtain ⟨⟨su, hsu⟩, husound⟩ := ih 0 t₀ x₀ cache hist αFn
      obtain ⟨⟨sv, hsv⟩, hvsound⟩ := ih 1 (t₀ + parRounds (ts 0)) x₀
        (evalParTerm b hb (ts 0) t₀ x₀ cache hist).2 hist αFn
      set uRes := evalParTerm b hb (ts 0) t₀ x₀ cache hist
      set vRes := evalParTerm b hb (ts 1) (t₀ + parRounds (ts 0)) x₀ uRes.2 hist
      set row := hist.getD (t₀ + parRounds (ts 0) + parRounds (ts 1)) []
      by_cases hu : uRes.1 = x₀
      · simp only [hu, ↓reduceIte]
        set c3 := vRes.2 ++ [(vRes.1, bitsToCode0 (row.getD 0 []))]
        refine ⟨⟨su ++ sv ++ [(vRes.1, bitsToCode0 (row.getD 0 []))], by
          simp only [c3, hsv, hsu, List.append_assoc]⟩, fun fullCache ⟨sf, hsf⟩ hα => ?_⟩
        have huEq := husound fullCache
          ⟨sv ++ [(vRes.1, bitsToCode0 (row.getD 0 []))] ++ sf, by
            simp only [hsf, c3, hsv, List.append_assoc]⟩ hα
        have hvEq := hvsound fullCache
          ⟨[(vRes.1, bitsToCode0 (row.getD 0 []))] ++ sf, by
            simp only [hsf, c3, List.append_assoc]⟩ hα
        change (cacheLookup c3 vRes.1).getD 0 = αFn _ _
        dsimp only
        rw [← huEq, ← hvEq, hα]
        simp only [hu, ↓reduceIte]
        obtain ⟨r', hr'⟩ := cacheLookup_isSome_of_mem (c := c3) (v := vRes.1)
          (r := bitsToCode0 (row.getD 0 [])) (by simp [c3])
        rw [hr', hsf, cacheLookup_append_of_some hr']
      · simp only [hu, ↓reduceIte]
        refine ⟨⟨su ++ sv, by simp only [hsv, hsu, List.append_assoc]⟩,
          fun fullCache ⟨sf, hsf⟩ hα => ?_⟩
        have huEq := husound fullCache ⟨sv ++ sf, by simp only [hsf, hsv, List.append_assoc]⟩ hα
        have hvEq := hvsound fullCache ⟨sf, hsf⟩ hα
        change 0 = αFn _ _
        dsimp only
        rw [← huEq, ← hvEq, hα]
        simp only [hu, ↓reduceIte]
    | read c =>
      intro t₀ x₀ cache hist αFn
      simp only [evalParTerm_read]
      obtain ⟨⟨sl, hsl⟩, hlsound⟩ := ih 0 t₀ x₀ cache hist αFn
      obtain ⟨⟨sa, hsa⟩, hasound⟩ := ih 1 (t₀ + parRounds (ts 0)) x₀
        (evalParTerm b hb (ts 0) t₀ x₀ cache hist).2 hist αFn
      set lRes := evalParTerm b hb (ts 0) t₀ x₀ cache hist
      set aRes := evalParTerm b hb (ts 1) (t₀ + parRounds (ts 0)) x₀ lRes.2 hist
      set row := hist.getD (t₀ + parRounds (ts 0) + parRounds (ts 1)) []
      by_cases hcond : pvSeqIsFn lRes.1 = 1 ∧ pvSeqLenFn lRes.1 ≤ pvBoundPowFn b c aRes.1
      · simp only [hcond, and_self, ↓reduceIte]
        set entries := pvSeqDecode lRes.1
        set defZ := row.getD 0 []
        set newPairs : List (ℕ × ℕ) := (List.range entries.length).flatMap fun j =>
          let e := entries.getD j 0
          if pvFstFn e = x₀ then [(pvSndFn e, bitsToCode0 (row.getD j defZ))] else []
        set c3 := aRes.2 ++ newPairs
        refine ⟨⟨sl ++ sa ++ newPairs, by simp only [c3, hsa, hsl, List.append_assoc]⟩,
          fun fullCache ⟨sf, hsf⟩ hα => ?_⟩
        have hlEq := hlsound fullCache
          ⟨sa ++ newPairs ++ sf, by simp only [hsf, c3, hsa, List.append_assoc]⟩ hα
        have haEq := hasound fullCache
          ⟨newPairs ++ sf, by simp only [hsf, c3, List.append_assoc]⟩ hα
        change pvSeqEncode _ = pvParReadFn b αFn c _ _
        dsimp only
        rw [← hlEq, ← haEq, pvParReadFn_of_valid _ _ _ _ _ hcond]
        congr 1
        refine List.map_congr_left fun e he => ?_
        by_cases hfe : pvFstFn e = x₀
        · simp only [hfe, ↓reduceIte, hα]
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem he
          have hmemNP : (pvSndFn e, bitsToCode0 (row.getD j defZ)) ∈ newPairs := by
            refine List.mem_flatMap.mpr ⟨j, List.mem_range.mpr hj, ?_⟩
            have hgd : entries.getD j 0 = e := by rw [List.getD_eq_getElem _ _ hj, hget]
            change (pvSndFn e, bitsToCode0 (row.getD j defZ)) ∈
              if pvFstFn (entries.getD j 0) = x₀ then
                [(pvSndFn (entries.getD j 0), bitsToCode0 (row.getD j defZ))]
              else []
            rw [hgd]
            simp only [hfe, ↓reduceIte, List.mem_singleton]
          obtain ⟨r', hr'⟩ := cacheLookup_isSome_of_mem (c := c3)
            (List.mem_append_right _ hmemNP)
          rw [hr', hsf, cacheLookup_append_of_some hr']
        · simp only [hfe, ↓reduceIte, hα]
      · simp only [hcond, ↓reduceIte]
        refine ⟨⟨sl ++ sa, by simp only [hsa, hsl, List.append_assoc]⟩,
          fun fullCache ⟨sf, hsf⟩ hα => ?_⟩
        have hlEq := hlsound fullCache ⟨sa ++ sf, by simp only [hsf, hsa, List.append_assoc]⟩ hα
        have haEq := hasound fullCache ⟨sf, hsf⟩ hα
        change 0 = pvParReadFn b αFn c _ _
        dsimp only
        rw [← hlEq, ← haEq, pvParReadFn_of_not_valid _ _ _ _ _ hcond]

/-- Simultaneous provenance preservation for `evalParTerm`. -/
private theorem evalVecAux_provenance {i k : ℕ} {b : PVFunc 0 1} {hb : IsValidBound b}
    {ts : Fin k → (PVParLang i).Term (Fin 1)}
    {zs : ℕ → List (List Bool)} {Q : ℕ} {x₀ : ℕ} {hist : List (List (List Bool))}
    (ih : ∀ (j : Fin k) (t₀ : ℕ) (cache : List (ℕ × ℕ)) (qWrap : ℕ → List (List Bool)),
      t₀ + parRounds (ts j) ≤ hist.length →
      (∀ r, t₀ ≤ r → r < t₀ + parRounds (ts j) →
        qWrap r = queryParTermAt b hb (ts j) t₀ r x₀ cache hist) →
      CacheProvenance zs qWrap Q t₀ cache →
      (∀ r, t₀ ≤ r → r < t₀ + parRounds (ts j) →
        (queryParTermAt b hb (ts j) t₀ r x₀ cache hist).length ≤ Q) →
      CacheProvenance zs qWrap Q (t₀ + parRounds (ts j))
        (evalParTerm b hb (ts j) t₀ x₀ cache hist).2) :
    ∀ (t₀ : ℕ) (cache : List (ℕ × ℕ)) (qWrap : ℕ → List (List Bool)),
      t₀ + roundsVecAux (fun j => parRounds (ts j)) ≤ hist.length →
      (∀ r, t₀ ≤ r → r < t₀ + roundsVecAux (fun j => parRounds (ts j)) →
        qWrap r = queryVecAux (fun j => parRounds (ts j)) (fun j => evalParTerm b hb (ts j))
          (fun j => queryParTermAt b hb (ts j)) t₀ r x₀ cache hist) →
      CacheProvenance zs qWrap Q t₀ cache →
      (∀ r, t₀ ≤ r → r < t₀ + roundsVecAux (fun j => parRounds (ts j)) →
        (queryVecAux (fun j => parRounds (ts j)) (fun j => evalParTerm b hb (ts j))
          (fun j => queryParTermAt b hb (ts j)) t₀ r x₀ cache hist).length ≤ Q) →
      CacheProvenance zs qWrap Q (t₀ + roundsVecAux (fun j => parRounds (ts j)))
        (evalVecAux (fun j => parRounds (ts j)) (fun j => evalParTerm b hb (ts j))
          t₀ x₀ cache hist).2 := by
  induction k with
  | zero =>
    intro t₀ cache _ _ _ hprov _
    simpa [roundsVecAux_zero, evalVecAux_zero] using hprov
  | succ k ihK =>
    intro t₀ cache qWrap hlen hqw hprov hqlen
    simp only [roundsVecAux_succ, evalVecAux_succ] at hlen hqw hqlen ⊢
    have hprov0 : CacheProvenance zs qWrap Q (t₀ + parRounds (ts 0))
        (evalParTerm b hb (ts 0) t₀ x₀ cache hist).2 := by
      refine ih 0 t₀ cache qWrap (by omega) (fun r hr1 hr2 => ?_) hprov (fun r hr1 hr2 => ?_)
      · rw [hqw r hr1 (by omega)]; simp [queryVecAux_succ, hr2]
      · have := hqlen r hr1 (by omega); simpa [queryVecAux_succ, hr2] using this
    have hprovR := ihK (ts := fun j => ts j.succ) (fun j => ih j.succ)
      (t₀ + parRounds (ts 0)) (evalParTerm b hb (ts 0) t₀ x₀ cache hist).2 qWrap (by omega)
      (fun r hr1 hr2 => by
        rw [hqw r (by omega) (by omega)]
        simp [queryVecAux_succ, show ¬r < t₀ + parRounds (ts 0) by omega])
      hprov0
      (fun r hr1 hr2 => by
        have := hqlen r (by omega) (by omega)
        simpa [queryVecAux_succ, show ¬r < t₀ + parRounds (ts 0) by omega] using this)
    simpa [Nat.add_assoc] using hprovR

private theorem evalParTerm_provenance {i : ℕ} {b : PVFunc 0 1} {hb : IsValidBound b}
    (s : (PVParLang i).Term (Fin 1))
    {zs : ℕ → List (List Bool)} {Q : ℕ} {x₀ : ℕ} {hist : List (List (List Bool))}
    (hQ1 : 1 ≤ Q) (hhist : ∀ t < hist.length, hist.getD t [] = zs t)
    (hzsLen : ∀ t < hist.length, (zs t).length = Q) :
    ∀ (t₀ : ℕ) (cache : List (ℕ × ℕ)) (qWrap : ℕ → List (List Bool)),
      t₀ + parRounds s ≤ hist.length →
      (∀ r, t₀ ≤ r → r < t₀ + parRounds s →
        qWrap r = queryParTermAt b hb s t₀ r x₀ cache hist) →
      CacheProvenance zs qWrap Q t₀ cache →
      (∀ r, t₀ ≤ r → r < t₀ + parRounds s →
        (queryParTermAt b hb s t₀ r x₀ cache hist).length ≤ Q) →
      CacheProvenance zs qWrap Q (t₀ + parRounds s)
        (evalParTerm b hb s t₀ x₀ cache hist).2 := by
  induction s with
  | var _ =>
    intro t₀ cache _ _ _ hprov _
    simpa [parRounds_var, evalParTerm_var] using hprov
  | func f ts ih =>
    cases f with
    | pv g =>
      intro t₀ cache qWrap hlen hqw hprov hqlen
      exact evalVecAux_provenance ih t₀ cache qWrap hlen hqw hprov hqlen
    | alpha =>
      intro t₀ cache qWrap hlen hqw hprov hqlen
      simp only [parRounds_alpha, evalParTerm_alpha] at hlen hqw hqlen ⊢
      have hprovU := ih 0 t₀ cache qWrap (by omega)
        (fun r hr1 hr2 => by rw [hqw r hr1 (by omega)]; simp [queryParTermAt_alpha, hr2])
        hprov
        (fun r hr1 hr2 => by
          have := hqlen r hr1 (by omega); simpa [queryParTermAt_alpha, hr2] using this)
      set uRes := evalParTerm b hb (ts 0) t₀ x₀ cache hist
      have hprovV := ih 1 (t₀ + parRounds (ts 0)) uRes.2 qWrap (by omega)
        (fun r hr1 hr2 => by
          rw [hqw r (by omega) (by omega)]
          simp [queryParTermAt_alpha, show ¬r < t₀ + parRounds (ts 0) by omega, hr2, uRes])
        hprovU
        (fun r hr1 hr2 => by
          have := hqlen r (by omega) (by omega)
          simpa [queryParTermAt_alpha, show ¬r < t₀ +
            parRounds (ts 0) by omega, hr2, uRes] using this)
      set vRes := evalParTerm b hb (ts 1) (t₀ + parRounds (ts 0)) x₀ uRes.2 hist
      by_cases hu : uRes.1 = x₀
      · simp only [hu, ↓reduceIte]
        intro p hp
        rcases List.mem_append.mp hp with hpV | hpNew
        · obtain ⟨t, ht, j, hj, hjlen, hqj, hrz⟩ := hprovV p hpV
          exact ⟨t, by omega, j, hj, hjlen, hqj, hrz⟩
        · simp only [List.mem_singleton] at hpNew
          subst hpNew
          let rSelf := t₀ + parRounds (ts 0) + parRounds (ts 1)
          have hqSelf : qWrap rSelf = [codeToBits0 vRes.1] := by
            rw [hqw rSelf (by omega) (by omega)]
            simp [queryParTermAt_alpha, rSelf, uRes, vRes, hu]
          refine ⟨rSelf, by omega, 0, by omega, by simp [hqSelf], by simp [hqSelf], ?_⟩
          rw [hhist rSelf (by omega)]
      · simp only [hu, ↓reduceIte]
        intro p hp
        obtain ⟨t, ht, j, hj, hjlen, hqj, hrz⟩ := hprovV p hp
        exact ⟨t, by omega, j, hj, hjlen, hqj, hrz⟩
    | read c =>
      intro t₀ cache qWrap hlen hqw hprov hqlen
      simp only [parRounds_read, evalParTerm_read] at hlen hqw hqlen ⊢
      have hprovL := ih 0 t₀ cache qWrap (by omega)
        (fun r hr1 hr2 => by rw [hqw r hr1 (by omega)]; simp [queryParTermAt_read, hr2])
        hprov
        (fun r hr1 hr2 => by
          have := hqlen r hr1 (by omega); simpa [queryParTermAt_read, hr2] using this)
      set lRes := evalParTerm b hb (ts 0) t₀ x₀ cache hist
      have hprovA := ih 1 (t₀ + parRounds (ts 0)) lRes.2 qWrap (by omega)
        (fun r hr1 hr2 => by
          rw [hqw r (by omega) (by omega)]
          simp [queryParTermAt_read, show ¬r < t₀ + parRounds (ts 0) by omega, hr2, lRes])
        hprovL
        (fun r hr1 hr2 => by
          have := hqlen r (by omega) (by omega)
          simpa [queryParTermAt_read, show ¬r < t₀ +
            parRounds (ts 0) by omega, hr2, lRes] using this)
      set aRes := evalParTerm b hb (ts 1) (t₀ + parRounds (ts 0)) x₀ lRes.2 hist
      by_cases hcond : pvSeqIsFn lRes.1 = 1 ∧ pvSeqLenFn lRes.1 ≤ pvBoundPowFn b c aRes.1
      · simp only [hcond, and_self, ↓reduceIte]
        intro p hp
        rcases List.mem_append.mp hp with hpA | hpNew
        · obtain ⟨t, ht, j, hj, hjlen, hqj, hrz⟩ := hprovA p hpA
          exact ⟨t, by omega, j, hj, hjlen, hqj, hrz⟩
        · rcases List.mem_flatMap.mp hpNew with ⟨j, hjR, hpJ⟩
          have hjLt : j < (pvSeqDecode lRes.1).length := List.mem_range.mp hjR
          set e := (pvSeqDecode lRes.1).getD j 0
          by_cases hfe : pvFstFn e = x₀
          · simp only [e, hfe, ↓reduceIte, List.mem_singleton] at hpJ
            subst hpJ
            let rSelf := t₀ + parRounds (ts 0) + parRounds (ts 1)
            have hqSelf : qWrap rSelf = (pvSeqDecode lRes.1).map (fun e' =>
                if pvFstFn e' = x₀ then codeToBits0 (pvSndFn e') else []) := by
              rw [hqw rSelf (by omega) (by omega)]
              simp [queryParTermAt_read, rSelf, lRes, aRes, hcond]
            have hlenQ : (pvSeqDecode lRes.1).length ≤ Q := by
              have hq1 := hqlen rSelf (by omega) (by omega)
              rw [← hqw rSelf (by omega) (by omega), hqSelf, List.length_map] at hq1
              exact hq1
            refine ⟨rSelf, by omega, j, by omega,
              by rw [hqSelf, List.length_map]; exact hjLt, ?_, ?_⟩
            · rw [hqSelf, List.getD_eq_getElem _ _ (by rw [List.length_map]; exact hjLt),
                List.getElem_map]
              have hgd : (pvSeqDecode lRes.1)[j] = e := (List.getD_eq_getElem _ _ hjLt).symm
              rw [hgd]
              simp only [hfe, ↓reduceIte]
              rfl
            · change bitsToCode0 ((hist.getD rSelf []).getD j ((hist.getD rSelf []).getD 0 [])) =
                bitsToCode0 ((zs rSelf).getD j [])
              rw [hhist rSelf (by omega)]
              have hjZ : j < (zs rSelf).length := by rw [hzsLen rSelf (by omega)]; omega
              rw [List.getD_eq_getElem _ _ hjZ, List.getD_eq_getElem _ _ hjZ]
          · simp only [e, hfe, ↓reduceIte, List.not_mem_nil] at hpJ
      · simp only [hcond, ↓reduceIte]
        intro p hp
        obtain ⟨t, ht, j, hj, hjlen, hqj, hrz⟩ := hprovA p hp
        exact ⟨t, by omega, j, hj, hjlen, hqj, hrz⟩

/-- Uniform polynomial-in-`b(m)` upper bound on the query-list length at every internal round of
`s`, for any `tBound`-bounded oracle model `αFn`. -/
private theorem queryVecAux_length_bound {i k : ℕ} {b : PVFunc 0 1} {hb : IsValidBound b}
    (tBound : PVFunc i 2)
    (ts : Fin k → (PVParLang i).Term (Fin 1))
    (ih : ∀ j : Fin k, ∃ M E : ℕ, ∀ (t₀ : ℕ) (X : List Bool) (cache fullCache : List (ℕ × ℕ))
        (hist : List (List (List Bool))) (αFn : ℕ → ℕ → ℕ),
      (∀ u v, αFn u v ≤ tBound.fn ![u, v]) →
      (∃ suf, fullCache = (evalParTerm b hb (ts j) t₀ (bitsToCode0 X) cache hist).2 ++ suf) →
      (∀ u v, αFn u v = if u = bitsToCode0 X then (cacheLookup fullCache v).getD 0 else 0) →
      ∀ r, t₀ ≤ r → r < t₀ + parRounds (ts j) →
        (queryParTermAt b hb (ts j) t₀ r (bitsToCode0 X) cache hist).length ≤
          M * (b.fn ![X.length] + 1) ^ E + 1) :
    ∃ M E : ℕ, ∀ (t₀ : ℕ) (X : List Bool) (cache fullCache : List (ℕ × ℕ))
        (hist : List (List (List Bool))) (αFn : ℕ → ℕ → ℕ),
      (∀ u v, αFn u v ≤ tBound.fn ![u, v]) →
      (∃ suf, fullCache = (evalVecAux (fun j => parRounds (ts j))
        (fun j => evalParTerm b hb (ts j)) t₀ (bitsToCode0 X) cache hist).2 ++ suf) →
      (∀ u v, αFn u v = if u = bitsToCode0 X then (cacheLookup fullCache v).getD 0 else 0) →
      ∀ r, t₀ ≤ r → r < t₀ + roundsVecAux (fun j => parRounds (ts j)) →
        (queryVecAux (fun j => parRounds (ts j)) (fun j => evalParTerm b hb (ts j))
          (fun j => queryParTermAt b hb (ts j)) t₀ r (bitsToCode0 X) cache hist).length ≤
          M * (b.fn ![X.length] + 1) ^ E + 1 := by
  induction k with
  | zero =>
    refine ⟨0, 0, fun _ _ _ _ _ _ _ _ _ _ _ hr => ?_⟩
    simp [roundsVecAux_zero] at hr; omega
  | succ k ihK =>
    obtain ⟨M0, E0, h0⟩ := ih 0
    obtain ⟨Mr, Er, hr⟩ := ihK (fun j => ts j.succ) (fun j => ih j.succ)
    refine ⟨max M0 Mr, max E0 Er,
      fun t₀ X cache fullCache hist αFn hα ⟨sf, hsf⟩ hαDef r hr1 hr2 => ?_⟩
    simp only [queryVecAux_succ, roundsVecAux_succ, evalVecAux_succ] at hsf hr2 ⊢
    obtain ⟨⟨sr, hsr⟩, _⟩ := evalVecAux_prefix_and_sound (b := b) (hb := hb)
      (ts := fun j => ts j.succ) (fun j => evalParTerm_prefix_and_sound b hb (ts j.succ))
      (t₀ + parRounds (ts 0)) (bitsToCode0 X)
      (evalParTerm b hb (ts 0) t₀ (bitsToCode0 X) cache hist).2 hist αFn
    by_cases hlt : r < t₀ + parRounds (ts 0)
    · simp only [hlt, ↓reduceIte]
      have hb0 := h0 t₀ X cache fullCache hist αFn hα
        ⟨sr ++ sf, by rw [hsf, hsr, List.append_assoc]⟩ hαDef r hr1 hlt
      exact hb0.trans (Nat.add_le_add_right
        (Nat.mul_le_mul (le_max_left _ _)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))) 1)
    · simp only [hlt, ↓reduceIte]
      have hbr := hr (t₀ + parRounds (ts 0)) X
        (evalParTerm b hb (ts 0) t₀ (bitsToCode0 X) cache hist).2 fullCache hist αFn hα
        ⟨sf, hsf⟩ hαDef r (by omega) (by omega)
      exact hbr.trans (Nat.add_le_add_right
        (Nat.mul_le_mul (le_max_right _ _)
          (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))) 1)

private theorem queryParTermAt_length_bound {i : ℕ} {b : PVFunc 0 1} {hb : IsValidBound b}
    (tBound : PVFunc i 2) (hsq : HasSquarePolyDoubling (fun n => b.fn ![n]))
    (s : (PVParLang i).Term (Fin 1)) :
    ∃ M E : ℕ, ∀ (t₀ : ℕ) (X : List Bool) (cache fullCache : List (ℕ × ℕ))
        (hist : List (List (List Bool))) (αFn : ℕ → ℕ → ℕ),
      (∀ u v, αFn u v ≤ tBound.fn ![u, v]) →
      (∃ suf, fullCache = (evalParTerm b hb s t₀ (bitsToCode0 X) cache hist).2 ++ suf) →
      (∀ u v, αFn u v = if u = bitsToCode0 X then (cacheLookup fullCache v).getD 0 else 0) →
      ∀ r, t₀ ≤ r → r < t₀ + parRounds s →
        (queryParTermAt b hb s t₀ r (bitsToCode0 X) cache hist).length ≤
          M * (b.fn ![X.length] + 1) ^ E + 1 := by
  induction s with
  | var _ =>
    refine ⟨0, 0, fun _ _ _ _ _ _ _ _ _ _ _ hr => ?_⟩
    simp [parRounds_var] at hr; omega
  | func f ts ih =>
    cases f with
    | pv g =>
      exact queryVecAux_length_bound tBound ts ih
    | alpha =>
      obtain ⟨M0, E0, h0⟩ := ih 0
      obtain ⟨M1, E1, h1⟩ := ih 1
      refine ⟨max M0 M1, max E0 E1,
        fun t₀ X cache fullCache hist αFn hα ⟨sf, hsf⟩ hαDef r hr1 hr2 => ?_⟩
      simp only [queryParTermAt_alpha, parRounds_alpha, evalParTerm_alpha] at hsf hr2 ⊢
      set uRes := evalParTerm b hb (ts 0) t₀ (bitsToCode0 X) cache hist
      set vRes := evalParTerm b hb (ts 1) (t₀ + parRounds (ts 0)) (bitsToCode0 X) uRes.2 hist
      obtain ⟨⟨sv, hsv⟩, _⟩ := evalParTerm_prefix_and_sound b hb (ts 1)
        (t₀ + parRounds (ts 0)) (bitsToCode0 X) uRes.2 hist αFn
      have hfcV : ∃ suf, fullCache = vRes.2 ++ suf := by
        by_cases hu : uRes.1 = bitsToCode0 X
        · simp only [hu, ↓reduceIte] at hsf
          exact ⟨[(vRes.1, bitsToCode0
            ((hist.getD (t₀ + parRounds (ts 0) + parRounds (ts 1)) []).getD 0 []))] ++ sf, by
            simpa [List.append_assoc] using hsf⟩
        · simp only [hu, ↓reduceIte] at hsf
          exact ⟨sf, hsf⟩
      obtain ⟨sfV, hsfV⟩ := hfcV
      by_cases hlt1 : r < t₀ + parRounds (ts 0)
      · simp only [hlt1, ↓reduceIte]
        have hb0 := h0 t₀ X cache fullCache hist αFn hα
          ⟨sv ++ sfV, by rw [hsfV, hsv, List.append_assoc]⟩ hαDef r hr1 hlt1
        exact hb0.trans (Nat.add_le_add_right
          (Nat.mul_le_mul (le_max_left _ _)
            (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_left _ _))) 1)
      · simp only [hlt1, ↓reduceIte]
        by_cases hlt2 : r < t₀ + parRounds (ts 0) + parRounds (ts 1)
        · simp only [hlt2, ↓reduceIte]
          have hb1 := h1 (t₀ + parRounds (ts 0)) X uRes.2 fullCache hist αFn hα
            ⟨sfV, hsfV⟩ hαDef r (by omega) hlt2
          exact hb1.trans (Nat.add_le_add_right
            (Nat.mul_le_mul (le_max_right _ _)
              (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _))) 1)
        · simp only [hlt2, ↓reduceIte, List.length_singleton]
          omega
    | read c =>
      obtain ⟨M0, E0, h0⟩ := ih 0
      obtain ⟨M1, E1, h1⟩ := ih 1
      obtain ⟨Ca, Da, haSz⟩ := pvParTerm_size_poly_bound hb tBound (ts 1)
      obtain ⟨Mb, Eb, hbComp⟩ := hasSquarePolyDoubling_comp_poly
        (fun u v huv => hb.mono u v huv) hsq (Ca * 2 ^ Da) Da
      let Mtop := max (max M0 M1) (Mb ^ c)
      let Etop := max (max E0 E1) (Eb * c)
      refine ⟨Mtop, Etop,
        fun t₀ X cache fullCache hist αFn hα ⟨sf, hsf⟩ hαDef r hr1 hr2 => ?_⟩
      simp only [queryParTermAt_read, parRounds_read, evalParTerm_read] at hsf hr2 ⊢
      set lRes := evalParTerm b hb (ts 0) t₀ (bitsToCode0 X) cache hist
      set aRes := evalParTerm b hb (ts 1) (t₀ + parRounds (ts 0)) (bitsToCode0 X) lRes.2 hist
      obtain ⟨⟨sa, hsa⟩, haSound⟩ := evalParTerm_prefix_and_sound b hb (ts 1)
        (t₀ + parRounds (ts 0)) (bitsToCode0 X) lRes.2 hist αFn
      have hfcA : ∃ suf, fullCache = aRes.2 ++ suf := by
        by_cases hc : pvSeqIsFn lRes.1 = 1 ∧ pvSeqLenFn lRes.1 ≤ pvBoundPowFn b c aRes.1
        · simp only [hc, and_self, ↓reduceIte] at hsf
          exact ⟨_ ++ sf, by simpa [List.append_assoc] using hsf⟩
        · simp only [hc, ↓reduceIte] at hsf
          exact ⟨sf, hsf⟩
      obtain ⟨sfA, hsfA⟩ := hfcA
      by_cases hlt1 : r < t₀ + parRounds (ts 0)
      · simp only [hlt1, ↓reduceIte]
        have hb0 := h0 t₀ X cache fullCache hist αFn hα
          ⟨sa ++ sfA, by rw [hsfA, hsa, List.append_assoc]⟩ hαDef r hr1 hlt1
        exact hb0.trans (Nat.add_le_add_right
          (Nat.mul_le_mul ((le_max_left _ _).trans (le_max_left _ _))
            (Nat.pow_le_pow_right (Nat.succ_pos _) ((le_max_left _ _).trans (le_max_left _ _)))) 1)
      · simp only [hlt1, ↓reduceIte]
        by_cases hlt2 : r < t₀ + parRounds (ts 0) + parRounds (ts 1)
        · simp only [hlt2, ↓reduceIte]
          have hb1 := h1 (t₀ + parRounds (ts 0)) X lRes.2 fullCache hist αFn hα
            ⟨sfA, hsfA⟩ hαDef r (by omega) hlt2
          exact hb1.trans (Nat.add_le_add_right
            (Nat.mul_le_mul ((le_max_right _ _).trans (le_max_left _ _))
              (Nat.pow_le_pow_right (Nat.succ_pos _)
                ((le_max_right _ _).trans (le_max_left _ _)))) 1)
        · simp only [hlt2, ↓reduceIte]
          split_ifs with hcond
          · rw [List.length_map]
            have haEq : aRes.1 =
                @Term.realize (PVParLang i) ℕ (pvParNatStructure i b αFn) (Fin 1)
                  ![bitsToCode0 X] (ts 1) :=
              haSound fullCache ⟨sfA, hsfA⟩ hαDef
            have haSize : aRes.1.size ≤ Ca * 2 ^ Da * (X.length + 1) ^ Da := by
              rw [haEq]
              have h1' := haSz αFn hα (bitsToCode0 X)
              have h2' : (bitsToCode0 X).size + 1 ≤ 2 * (X.length + 1) := by
                have := bitsToCode0_size_le X; omega
              calc (@Term.realize (PVParLang i) ℕ (pvParNatStructure i b αFn) (Fin 1)
                      ![bitsToCode0 X] (ts 1)).size
                  ≤ Ca * ((bitsToCode0 X).size + 1) ^ Da := h1'
                _ ≤ Ca * (2 * (X.length + 1)) ^ Da :=
                    Nat.mul_le_mul_left Ca (Nat.pow_le_pow_left h2' Da)
                _ = Ca * 2 ^ Da * (X.length + 1) ^ Da := by rw [mul_pow, mul_assoc]
            have hbp : pvBoundPowFn b c aRes.1 ≤
                Mb ^ c * (b.fn ![X.length] + 1) ^ (Eb * c) := by
              rw [pvBoundPowFn_eq]
              have hmonoB := hb.mono _ _ haSize
              have hcb := hbComp X.length
              calc (b.fn ![aRes.1.size] + 1) ^ c
                  ≤ (b.fn ![Ca * 2 ^ Da * (X.length + 1) ^ Da] + 1) ^ c :=
                    Nat.pow_le_pow_left (Nat.add_le_add_right hmonoB 1) c
                _ ≤ (Mb * (b.fn ![X.length] + 1) ^ Eb) ^ c := Nat.pow_le_pow_left hcb c
                _ = Mb ^ c * (b.fn ![X.length] + 1) ^ (Eb * c) := by rw [mul_pow, ← pow_mul]
            have hlen0 : (pvSeqDecode lRes.1).length ≤ pvBoundPowFn b c aRes.1 := by
              simpa [pvSeqLenFn_eq] using hcond.2
            exact (hlen0.trans hbp).trans (Nat.le_trans
              (Nat.mul_le_mul (le_max_right _ _)
                (Nat.pow_le_pow_right (Nat.succ_pos _) (le_max_right _ _)))
              (Nat.le_succ _))
          · simp

/-! ### Master Student--Teacher compilation and `thm_bb_witness` (`witnessing.tex:124-135`) -/

/-- Master compilation theorem: any `PVParLang i`-term `s(x)` that `PVParTheory`-provably
witnesses an open formula `ψ(x, s(x), α(x, s(x)))` compiles into a Student
`parStudent b hb s` running in `parRounds s + 1 = O(1)` rounds and `M * (b(m) + 1)^E + 1` queries
per round against every `tBound`-valid Teacher stream `zs`. -/
theorem pvParTerm_student_witness {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    (hsq : HasSquarePolyDoubling (fun n => b.fn ![n]))
    (tBound : PVFunc i 2) (ψ : (PVLang i).BoundedFormula (Fin 2) 1)
    (s : (PVParLang i).Term (Fin 1))
    (hs : ∀ (M : Type) [(PVParLang i).Structure M] [M ⊨ PVParTheory i b hb tBound] [Nonempty M]
      (x : M),
      ((pvToParHom i).onBoundedFormula ψ).Realize ![x, s.realize ![x] ]
        ![Structure.funMap (L := PVParLang i) PVParFunc.alpha ![x, s.realize ![x] ] ]) :
    ∃ M E : ℕ,
      ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) (parStudent b hb s)
        studentInputEnc (encList encBits) ∧
      ∀ (X : List Bool) (zs : ℕ → List (List Bool)),
        (∀ t < parRounds s + 1,
          (zs t).length = M * (b.fn ![X.length] + 1) ^ E + 1 ∧
          ∀ z ∈ zs t, ∀ v : ℕ, bitsToCode0 z ≤ tBound.fn ![bitsToCode0 X, v]) →
        ∃ t < parRounds s + 1, ∃ j < M * (b.fn ![X.length] + 1) ^ E + 1,
          @BoundedFormula.Realize (PVLang i) ℕ (pvNatStructure i) (Fin 2) 1 ψ
            ![bitsToCode0 X,
              bitsToCode0 ((parStudent b hb s (X, t, (List.range t).map zs)).getD j [])]
            ![bitsToCode0 ((zs t).getD j [])] := by
  obtain ⟨M, E, hqBound⟩ := queryParTermAt_length_bound (b := b) (hb := hb) tBound hsq s
  refine ⟨M, E, parStudent_computable b hb s, fun X zs hzs => ?_⟩
  let x₀ := bitsToCode0 X
  let R := parRounds s
  let Q := M * (b.fn ![X.length] + 1) ^ E + 1
  let fullHist : List (List (List Bool)) := (List.range R).map zs
  have hfullHist : ∀ t < fullHist.length, fullHist.getD t [] = zs t := by
    intro t ht
    rw [List.length_map, List.length_range] at ht
    rw [List.getD_eq_getElem _ _ (by simp [fullHist, ht]), List.getElem_map, List.getElem_range]
  let res := evalParTerm b hb s 0 x₀ [] fullHist
  let zFinal := (zs R).getD 0 []
  let finalCache := res.2 ++ [(res.1, bitsToCode0 zFinal)]
  let αFn : ℕ → ℕ → ℕ := fun u v =>
    if u = x₀ then (cacheLookup finalCache v).getD 0 else 0
  have hmem_z : ∀ t < R + 1, ∀ j < Q, (zs t).getD j [] ∈ zs t := by
    intro t ht j hj
    have hlen : j < (zs t).length := by rw [(hzs t ht).1]; exact hj
    rw [List.getD_eq_getElem _ _ hlen]
    exact List.getElem_mem hlen
  have hα_le : ∀ u v : ℕ, αFn u v ≤ tBound.fn ![u, v] := by
    intro u v
    by_cases hu : u = x₀
    · subst hu
      simp only [αFn, ↓reduceIte]
      cases hlook : cacheLookup finalCache v with
      | none => simp
      | some r =>
        simp only [Option.getD_some]
        have hmem := cacheLookup_some_mem hlook
        rcases List.mem_append.mp hmem with hmemRes | hmemFin
        · have hmem_in_hist : ∀ (s' : (PVParLang i).Term (Fin 1)) (t₀ : ℕ) (c0 : List (ℕ × ℕ)),
              t₀ + parRounds s' ≤ R →
              (∀ p ∈ c0, ∃ t < R, ∃ z ∈ zs t, p.2 = bitsToCode0 z) →
              ∀ p ∈ (evalParTerm b hb s' t₀ x₀ c0 fullHist).2,
                ∃ t < R, ∃ z ∈ zs t, p.2 = bitsToCode0 z := by
            intro s'
            induction s' with
            | var _ => intro _ _ _ hc0 p hp; exact hc0 p hp
            | func f ts ih' =>
              cases f with
              | pv g =>
                intro t₀ c0 hle hc0
                have hvec : ∀ {k} (ts' : Fin k → (PVParLang i).Term (Fin 1)),
                    (∀ j t₀' c0', t₀' + parRounds (ts' j) ≤ R →
                      (∀ p ∈ c0', ∃ t < R, ∃ z ∈ zs t, p.2 = bitsToCode0 z) →
                      ∀ p ∈ (evalParTerm b hb (ts' j) t₀' x₀ c0' fullHist).2,
                        ∃ t < R, ∃ z ∈ zs t, p.2 = bitsToCode0 z) →
                    ∀ t₀' c0', t₀' + roundsVecAux (fun j => parRounds (ts' j)) ≤ R →
                      (∀ p ∈ c0', ∃ t < R, ∃ z ∈ zs t, p.2 = bitsToCode0 z) →
                      ∀ p ∈ (evalVecAux (fun j => parRounds (ts' j))
                        (fun j => evalParTerm b hb (ts' j)) t₀' x₀ c0' fullHist).2,
                        ∃ t < R, ∃ z ∈ zs t, p.2 = bitsToCode0 z := by
                  intro k ts' ihk
                  induction k with
                  | zero => intro _ _ _ hc p hp; exact hc p hp
                  | succ k ihK' =>
                    intro t₀' c0' hle' hc'
                    simp only [roundsVecAux_succ, evalVecAux_succ] at hle' ⊢
                    exact ihK' (fun j => ts' j.succ) (fun j => ihk j.succ)
                      (t₀' + parRounds (ts' 0))
                      (evalParTerm b hb (ts' 0) t₀' x₀ c0' fullHist).2 (by omega)
                      (ihk 0 t₀' c0' (by omega) hc')
                exact hvec ts ih' t₀ c0 hle hc0
              | alpha =>
                intro t₀ c0 hle hc0 p hp
                simp only [parRounds_alpha, evalParTerm_alpha] at hle hp
                have hU := ih' 0 t₀ c0 (by omega) hc0
                have hV := ih' 1 (t₀ + parRounds (ts 0)) _ (by omega) hU
                split_ifs at hp with hu'
                · rcases List.mem_append.mp hp with hpV | hpN
                  · exact hV p hpV
                  · simp only [List.mem_singleton] at hpN; subst hpN
                    let t1 := t₀ + parRounds (ts 0) + parRounds (ts 1)
                    refine ⟨t1, by omega, (fullHist.getD t1 []).getD 0 [], ?_, rfl⟩
                    rw [hfullHist t1 (by simp [fullHist]; omega)]
                    exact hmem_z t1 (by omega) 0 (by omega)
                · exact hV p hp
              | read c =>
                intro t₀ c0 hle hc0 p hp
                simp only [parRounds_read, evalParTerm_read] at hle hp
                have hL := ih' 0 t₀ c0 (by omega) hc0
                have hA := ih' 1 (t₀ + parRounds (ts 0)) _ (by omega) hL
                split_ifs at hp with hcond'
                · rcases List.mem_append.mp hp with hpA | hpN
                  · exact hA p hpA
                  · rcases List.mem_flatMap.mp hpN with ⟨j, _, hpJ⟩
                    split_ifs at hpJ with hfe
                    · simp only [List.mem_singleton] at hpJ; subst hpJ
                      let t1 := t₀ + parRounds (ts 0) + parRounds (ts 1)
                      refine ⟨t1, by omega,
                        (fullHist.getD t1 []).getD j ((fullHist.getD t1 []).getD 0 []), ?_, rfl⟩
                      rw [hfullHist t1 (by simp [fullHist]; omega)]
                      by_cases hj' : j < (zs t1).length
                      · rw [List.getD_eq_getElem _ _ hj']
                        exact List.getElem_mem hj'
                      · rw [List.getD_eq_default _ _ (Nat.le_of_not_lt hj')]
                        exact hmem_z t1 (by omega) 0 (by omega)
                    · simp at hpJ
                · exact hA p hp
          obtain ⟨t, ht, z, hzMem, hrEq⟩ :=
            hmem_in_hist s 0 [] (by omega) (fun _ h => by simp at h) (v, r) hmemRes
          dsimp only at hrEq
          rw [hrEq]; exact (hzs t (by omega)).2 z hzMem v
        · simp only [List.mem_singleton, Prod.mk.injEq] at hmemFin
          rw [hmemFin.2]
          exact (hzs R (by omega)).2 zFinal (hmem_z R (by omega) 0 (by omega)) v
    · simp only [αFn, hu, ↓reduceIte]; exact Nat.zero_le _
  have hMod : @Theory.Model (PVParLang i) ℕ (pvParNatStructure i b αFn)
      (PVParTheory i b hb tBound) := pvParNatStructure_models hb hα_le
  have hqLenFull : ∀ r, 0 ≤ r → r < 0 + R →
      (queryParTermAt b hb s 0 r x₀ [] fullHist).length ≤ Q :=
    hqBound 0 X [] finalCache fullHist αFn hα_le ⟨[(res.1, bitsToCode0 zFinal)], rfl⟩
      (fun _ _ => rfl)
  have hprovRes : CacheProvenance zs (fun r => queryParTermAt b hb s 0 r x₀ [] fullHist) Q R
      res.2 := by
    have hp := evalParTerm_provenance (b := b) (hb := hb) s (zs := zs) (Q := Q) (x₀ := x₀)
      (hist := fullHist) (by omega) hfullHist
      (fun t ht => (hzs t (by simp [fullHist] at ht; omega)).1) 0 []
      (fun r => queryParTermAt b hb s 0 r x₀ [] fullHist) (by simp [fullHist, R])
      (fun _ _ _ => rfl) (fun _ h => by simp at h) hqLenFull
    simpa [res, R] using hp
  have hvalEq : res.1 =
      @Term.realize (PVParLang i) ℕ (pvParNatStructure i b αFn) (Fin 1) ![x₀] s :=
    (evalParTerm_prefix_and_sound b hb s 0 x₀ [] fullHist αFn).2 finalCache
      ⟨[(res.1, bitsToCode0 zFinal)], rfl⟩ (fun _ _ => rfl)
  obtain ⟨rAns, hrAns⟩ := cacheLookup_isSome_of_mem (c := finalCache) (v := res.1)
    (r := bitsToCode0 zFinal) (by simp [finalCache])
  have hαRes : αFn x₀ res.1 = rAns := by simp [αFn, hrAns]
  have hReal : @BoundedFormula.Realize (PVLang i) ℕ (pvNatStructure i) (Fin 2) 1 ψ
      ![x₀, res.1] ![rAns] := by
    let _ : (PVParLang i).Structure ℕ := pvParNatStructure i b αFn
    let _ : (PVLang i).Structure ℕ := (pvToParHom i).reduct ℕ
    have hsat := hs ℕ x₀
    rw [(pvToParHom i).realize_onBoundedFormula] at hsat
    change @BoundedFormula.Realize (PVLang i) ℕ ((pvToParHom i).reduct ℕ) (Fin 2) 1 ψ
      ![x₀, s.realize ![x₀] ] ![αFn x₀ (s.realize ![x₀])] at hsat
    rw [pvParNatStructure_reduct_eq, ← hvalEq, hαRes] at hsat
    exact hsat
  have hmemAns := cacheLookup_some_mem hrAns
  rcases List.mem_append.mp hmemAns with hmemEarly | hmemLast
  · obtain ⟨t, ht, j, hj, _, hqj, hrz⟩ := hprovRes (res.1, rAns) hmemEarly
    refine ⟨t, by omega, j, hj, ?_⟩
    have hstEq : parStudent b hb s (X, t, (List.range t).map zs) =
        queryParTermAt b hb s 0 t x₀ [] fullHist := by
      rw [parStudent_apply b hb s (by omega)]
      have ht' : t < parRounds s := ht
      rw [parStudentRound_of_lt b hb s ht']
      refine queryParTermAt_hist_congr b hb s 0 t x₀ [] ((List.range t).map zs) fullHist
        (Nat.zero_le t) (by omega) fun k _ hk => ?_
      rw [hfullHist k (by simp [fullHist]; omega)]
      rw [List.getD_eq_getElem _ _ (by simp [hk]), List.getElem_map, List.getElem_range]
    rw [hstEq, hqj, bitsToCode0_codeToBits0, ← hrz]
    exact hReal
  · simp only [List.mem_singleton, Prod.mk.injEq] at hmemLast
    refine ⟨R, Nat.lt_succ_self R, 0, by omega, ?_⟩
    have hstEq : parStudent b hb s (X, R, (List.range R).map zs) = [codeToBits0 res.1] := by
      rw [parStudent_apply b hb s (Nat.lt_succ_self R)]
      have hnotlt : ¬ R < parRounds s := lt_irrefl _
      exact parStudentRound_of_not_lt b hb s hnotlt _
    rw [hstEq, List.getD_cons_zero, bitsToCode0_codeToBits0, ← hmemLast.2]
    exact hReal

/-- **Theorem (`thm:bbwitness`, `witnessing.tex:124-135`)**: If
`TPV i + BB(bΣ^b_{i+1}, b) ⊨ ∀ x, ∃ y, ∀ z ≤ tBound(x, y), ψ(x, y, z)` (`ψ` open in `PVLang i`)
and `ψ` soundly verifies a `TFSigmaPProblem i` problem `P` on `ℕ` (with `tBound` dominating
counterexample codes `bitsToCode0 Z` of length `P.pZ(|X|)`), and `b` satisfies
`HasSquarePolyDoubling`, then `P ∈ ST^{Σ^p_i}[O(1), poly(b)]`. -/
theorem thm_bb_witness {i : ℕ} {b : PVFunc 0 1} (hb : IsValidBound b)
    (hsq : HasSquarePolyDoubling (fun n => b.fn ![n]))
    (P : TFSigmaPProblem i) (tBound : PVFunc i 2)
    (htBound : ∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
      bitsToCode0 Z ≤ tBound.fn ![bitsToCode0 X, bitsToCode0 Y])
    (ψ : (PVLang i).BoundedFormula (Fin 2) 1) (hψ : ψ.IsQF)
    (hSound : ∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
      @BoundedFormula.Realize (PVLang i) ℕ (pvNatStructure i) (Fin 2) 1 ψ
        ![bitsToCode0 X, bitsToCode0 Y] ![bitsToCode0 Z] →
      P.φ (X, Y, Z) = true)
    (hProv : ∀ (M : Type) [(PVLang i).Structure M]
        [M ⊨ (TPV i ∪ (pvLangHom (Nat.zero_le i)).onTheory
          (bbBScheme pvId b (fun {_} χ => IsBSigmaB b (i + 1) χ)))]
        [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M,
        Structure.RelMap (L := PVLang i) PVRel.le
          ![z, Structure.funMap (L := PVLang i) tBound ![x, y] ] →
        ψ.Realize ![x, y] ![z]) :
    ∃ R M E : ℕ,
      P ∈ StudentTeacherClass i (fun _ => R + 1) (fun m => M * (b.fn ![m] + 1) ^ E + 1) := by
  obtain ⟨s, hs⟩ := thm_bb_term_witness hb tBound ψ hψ hProv
  obtain ⟨M, E, hcomp, hwin⟩ := pvParTerm_student_witness hb hsq tBound ψ s hs
  refine ⟨parRounds s, M, E, mem_StudentTeacherClass_iff.mpr
    ⟨parStudent b hb s, hcomp, fun X zs hzs => ?_⟩⟩
  obtain ⟨t, ht, j, hj, hψReal⟩ := hwin X zs (fun t ht =>
    ⟨(hzs t ht).1, fun z hz v => by
      have hlen := (hzs t ht).2 z hz
      simpa only [bitsToCode0_codeToBits0] using htBound X (codeToBits0 v) z hlen⟩)
  refine ⟨t, ht, j, hj, hSound X _ _ ?_ hψReal⟩
  have hlenj : j < (zs t).length := by rw [(hzs t ht).1]; exact hj
  rw [List.getD_eq_getElem _ _ hlenj]
  exact (hzs t ht).2 _ (List.getElem_mem hlenj)

/-- Full non-strict version of `thm_bb_witness` for `TPV i + BB(Σ^b_{i+1})` (`b = id`), yielding
`P ∈ ST^{Σ^p_i}[O(1), poly(m)]`. -/
theorem thm_bb_witness_full {i : ℕ} (P : TFSigmaPProblem i) (tBound : PVFunc i 2)
    (htBound : ∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
      bitsToCode0 Z ≤ tBound.fn ![bitsToCode0 X, bitsToCode0 Y])
    (ψ : (PVLang i).BoundedFormula (Fin 2) 1) (hψ : ψ.IsQF)
    (hSound : ∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
      @BoundedFormula.Realize (PVLang i) ℕ (pvNatStructure i) (Fin 2) 1 ψ
        ![bitsToCode0 X, bitsToCode0 Y] ![bitsToCode0 Z] →
      P.φ (X, Y, Z) = true)
    (hProv : ∀ (M : Type) [(PVLang i).Structure M]
        [M ⊨ (TPV i ∪ (pvLangHom (Nat.zero_le i)).onTheory
          (bbScheme pvId (fun {_} χ => IsSigmaB (i + 1) χ)))]
        [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M,
        Structure.RelMap (L := PVLang i) PVRel.le
          ![z, Structure.funMap (L := PVLang i) tBound ![x, y] ] →
        ψ.Realize ![x, y] ![z]) :
    ∃ R M E : ℕ,
      P ∈ StudentTeacherClass i (fun _ => R + 1) (fun m => M * (m + 1) ^ E + 1) := by
  obtain ⟨s, hs⟩ := thm_bb_term_witness_full tBound ψ hψ hProv
  have hsqId : HasSquarePolyDoubling (fun n => (pvIdFn 0).fn ![n]) := by
    convert standard_bounds_hasSquarePolyDoubling.1 using 1
    funext n; exact pvIdFn_fn 0 ![n]
  obtain ⟨M, E, hcomp, hwin⟩ := pvParTerm_student_witness isValidBound_pvIdFn hsqId tBound ψ s hs
  refine ⟨parRounds s, M, E, mem_StudentTeacherClass_iff.mpr
    ⟨parStudent (pvIdFn 0) isValidBound_pvIdFn s, hcomp, fun X zs hzs => ?_⟩⟩
  obtain ⟨t, ht, j, hj, hψReal⟩ := hwin X zs (fun t ht =>
    ⟨by simpa [pvIdFn_fn] using (hzs t ht).1, fun z hz v => by
      have hlen := (hzs t ht).2 z hz
      simpa only [bitsToCode0_codeToBits0] using htBound X (codeToBits0 v) z hlen⟩)
  refine ⟨t, ht, j, by simpa [pvIdFn_fn] using hj, hSound X _ _ ?_ hψReal⟩
  have hlenj : j < (zs t).length := by
    rw [(hzs t ht).1]; simpa [pvIdFn_fn] using hj
  rw [List.getD_eq_getElem _ _ hlenj]
  exact (hzs t ht).2 _ (List.getElem_mem hlenj)

/-- Explicit `PV_1` round decomposition for `i = 0` (`TPV 0 + BB(Σ^b_1)`), extracting `R + 1`
plain polynomial-time round functions `roundFn r` (for Section 5.1, `unprovability.tex:66-90`). -/
theorem pvParTerm_round_decomposition (tBound : PVFunc 0 2)
    (ψ : (PVLang 0).BoundedFormula (Fin 2) 1) (hψ : ψ.IsQF)
    (hProv : ∀ (M : Type) [(PVLang 0).Structure M]
        [M ⊨ (TPV 0 ∪ (pvLangHom (Nat.zero_le 0)).onTheory
          (bbScheme pvId (fun {_} χ => IsSigmaB 1 χ)))]
        [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M,
        Structure.RelMap (L := PVLang 0) PVRel.le
          ![z, Structure.funMap (L := PVLang 0) tBound ![x, y] ] →
        ψ.Realize ![x, y] ![z]) :
    ∃ (R M E : ℕ)
      (roundFn : Fin (R + 1) → List Bool × List (List (List Bool)) → List (List Bool)),
      (∀ r : Fin (R + 1), ComputableInPolyTime (roundFn r)
        (encPair encBits (encList (encList encBits))) (encList encBits)) ∧
      ∀ (X : List Bool) (zs : ℕ → List (List Bool)),
        (∀ t < R + 1,
          (zs t).length = M * (X.length + 1) ^ E + 1 ∧
          ∀ z ∈ zs t, ∀ v : ℕ, bitsToCode0 z ≤ tBound.fn ![bitsToCode0 X, v]) →
        ∃ r : Fin (R + 1), ∃ j < M * (X.length + 1) ^ E + 1,
          @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin 2) 1 ψ
            ![bitsToCode0 X, bitsToCode0 ((roundFn r (X, (List.range r.1).map zs)).getD j [])]
            ![bitsToCode0 ((zs r.1).getD j [])] := by
  obtain ⟨s, hs⟩ := thm_bb_term_witness_full tBound ψ hψ hProv
  have hsqId : HasSquarePolyDoubling (fun n => (pvIdFn 0).fn ![n]) := by
    convert standard_bounds_hasSquarePolyDoubling.1 using 1
    funext n; exact pvIdFn_fn 0 ![n]
  obtain ⟨M, E, _, hwin⟩ := pvParTerm_student_witness isValidBound_pvIdFn hsqId tBound ψ s hs
  refine ⟨parRounds s, M, E, fun r => parStudentRound (pvIdFn 0) isValidBound_pvIdFn s r.1, ?_,
    fun X zs hzs => ?_⟩
  · intro r
    exact (parStudentRound_computable (pvIdFn 0) isValidBound_pvIdFn s r.1).computableInPolyTime
      (by have h := canonicalSigmaPOracle_mem_SigmaP 0; rwa [SigmaP_zero] at h)
  · obtain ⟨t, ht, j, hj, hReal⟩ := hwin X zs (fun t ht =>
      ⟨by simpa [pvIdFn_fn] using (hzs t ht).1, (hzs t ht).2⟩)
    refine ⟨⟨t, ht⟩, j, by simpa [pvIdFn_fn] using hj, ?_⟩
    simpa [parStudent_apply (pvIdFn 0) isValidBound_pvIdFn s ht] using hReal

/-! ### Classical KPT witnessing for `TPV i` and `T^i_2` (`ST^{Σ^p_i}[O(1), 1]`) -/

/-- **KPT Witnessing for `TPV i`**: Every `∀ x, ∃ y, ∀ z ≤ tBound(x, y), ψ(x, y, z)` consequence
of `TPV i` (`PV_{i+1}`) yields a `ST^{Σ^p_i}[O(1), 1]` Student--Teacher protocol. -/
theorem thm_tpv_kpt_witness {i : ℕ} (P : TFSigmaPProblem i) (tBound : PVFunc i 2)
    (htBound : ∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
      bitsToCode0 Z ≤ tBound.fn ![bitsToCode0 X, bitsToCode0 Y])
    (ψ : (PVLang i).BoundedFormula (Fin 2) 1) (hψ : ψ.IsQF)
    (hSound : ∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
      @BoundedFormula.Realize (PVLang i) ℕ (pvNatStructure i) (Fin 2) 1 ψ
        ![bitsToCode0 X, bitsToCode0 Y] ![bitsToCode0 Z] →
      P.φ (X, Y, Z) = true)
    (hProv : ∀ (M : Type) [(PVLang i).Structure M] [M ⊨ TPV i] [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M,
        Structure.RelMap (L := PVLang i) PVRel.le
          ![z, Structure.funMap (L := PVLang i) tBound ![x, y] ] →
        ψ.Realize ![x, y] ![z]) :
    ∃ R : ℕ, P ∈ StudentTeacherClass i (fun _ => R + 1) (fun _ => 1) := by
  let sub3 : Fin 2 ⊕ Fin 1 → (PVLang i).Term (Fin 3) :=
    Sum.elim ![Term.var 0, Term.var 1] ![Term.var 2]
  let ψ3 : (PVLang i).BoundedFormula (Fin 3) 0 :=
    pvLe (pvLangHom (Nat.zero_le i)) (Term.var (Sum.inl 2))
      (Term.func tBound ![Term.var (Sum.inl 0), Term.var (Sum.inl 1)]) ⟹
    ψ.toFormula.subst sub3
  have hψ3 : ψ3.IsQF :=
    (BoundedFormula.IsAtomic.rel _ _).isQF.imp (isQF_subst (isQF_toFormula hψ) sub3)
  have hreal_ψ3 : ∀ {M : Type} [(PVLang i).Structure M] (x y z : M) (d0 : Fin 0 → M),
      ψ3.Realize ![x, y, z] d0 ↔
        (Structure.RelMap (L := PVLang i) PVRel.le
          ![z, Structure.funMap (L := PVLang i) tBound ![x, y] ] →
        ψ.Realize ![x, y] ![z]) := by
    intro M _ x y z d0
    rw [BoundedFormula.realize_imp, realize_pvLe, pvLangHom_onRelation,
      BoundedFormula.realize_subst]
    have hvec2 : (fun k : Fin 2 =>
        (![(Term.var (Sum.inl 0) : (PVLang i).Term (Fin 3 ⊕ Fin 0)),
          Term.var (Sum.inl 1)] k).realize (Sum.elim ![x, y, z] d0)) = ![x, y] := by
      ext k; fin_cases k <;> rfl
    have hsub : (fun a : Fin 2 ⊕ Fin 1 => (sub3 a).realize ![x, y, z]) =
        Sum.elim ![x, y] ![z] := by
      ext (a | b)
      · fin_cases a <;> rfl
      · fin_cases b; rfl
    have htoF : BoundedFormula.Realize ψ.toFormula (fun a => (sub3 a).realize ![x, y, z]) d0 ↔
        ψ.Realize ![x, y] ![z] := by
      have hd0 : d0 = default := Subsingleton.elim _ _
      rw [hd0]
      change ψ.toFormula.Realize (fun a => (sub3 a).realize ![x, y, z]) ↔ _
      rw [hsub, BoundedFormula.realize_toFormula, Sum.elim_comp_inl, Sum.elim_comp_inr]
    rw [htoF]
    change (Structure.RelMap (L := PVLang i) PVRel.le
      ![z, Structure.funMap (L := PVLang i) tBound _] → _) ↔ _
    rw [hvec2]
  have hKPT_in : ∀ (M : Type) [(PVLang i).Structure M] [M ⊨ TPV i] [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M, ∃ w : Fin 0 → M, ψ3.Realize ![x, y, z] w := by
    intro M _ _ _ x
    obtain ⟨y, hy⟩ := hProv M x
    exact ⟨y, fun z => ⟨default, (hreal_ψ3 x y z default).mpr (hy z)⟩⟩
  obtain ⟨k, ts, hkpos, hts⟩ := general_kpt_theorem (T := TPV i) (r := 0) (ψ := ψ3) hψ3 hKPT_in
  let relabelT : ∀ r : Fin k, (PVLang i).Term (Fin (r.1 + 1)) := fun r =>
    (ts r).relabel (Sum.elim (fun _ => (0 : Fin (r.1 + 1))) Fin.succ)
  let roundF : ℕ → List Bool × List (List (List Bool)) → List (List Bool) := fun r p =>
    if hr : r < k then
      let v : Fin (r + 1) → ℕ := Fin.cases (bitsToCode0 p.1) fun j =>
        bitsToCode0 ((p.2.getD j.1 []).getD 0 [])
      [codeToBits0 (@Term.realize (PVLang i) ℕ (pvNatStructure i) (Fin (r + 1)) v
        (relabelT ⟨r, hr⟩))]
    else []
  let stu := dispatchRounds roundF k
  have hround_comp : ∀ r : ℕ, ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) (roundF r)
      (encPair encBits (encList (encList encBits))) (encList encBits) := by
    intro r
    unfold roundF
    split_ifs with hr
    · have hv : ComputableInPolyTime
          (fun p : List Bool × List (List (List Bool)) =>
            (Fin.cases (bitsToCode0 p.1) (fun j : Fin r =>
              bitsToCode0 ((p.2.getD j.1 []).getD 0 [])) : Fin (r + 1) → ℕ))
          (encPair encBits (encList (encList encBits))) (encFinVec encNat (r + 1)) := by
        refine computableInPolyTime_finVec_mk fun j => ?_
        cases j using Fin.cases with
        | zero => exact computableInPolyTime_bitsToCode0.comp (ComputableInPolyTime.fst _ _)
        | succ j =>
          have hrow := ComputableInPolyTime.listGetDWithInput
            (ComputableInPolyTime.snd encBits (encList (encList encBits))) (.const j.1) []
          have hz := ComputableInPolyTime.listGetDWithInput hrow (.const 0) []
          exact computableInPolyTime_bitsToCode0.comp hz
      have hterm := (pvTerm_computable (relabelT ⟨r, hr⟩)).preprocess hv
      exact hterm.map ((ComputableInPolyTime.cons encBits).comp
        ((computableInPolyTime_codeToBits0.comp .id').prod (.const [])))
    · exact (ComputableInPolyTime.const ([] : List (List Bool))).computableInPolyTimeWithOracle _
  have hstu_comp : ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i) stu
      studentInputEnc (encList encBits) := by
    suffices ∀ N : ℕ, ComputableInPolyTimeWithOracle (canonicalSigmaPOracle i)
        (dispatchRounds roundF N) studentInputEnc (encList encBits) from this k
    intro N
    induction N with
    | zero =>
      exact (ComputableInPolyTime.const ([] : List (List Bool))).computableInPolyTimeWithOracle _
    | succ R ih =>
      have hcond : ComputableInPolyTime
          (fun p : List Bool × ℕ × List (List (List Bool)) => decide (p.2.1 = R))
          studentInputEnc encBool :=
        ComputableInPolyTime.decide_eq'
          ((ComputableInPolyTime.snd encBits _).fst') (.const R)
      have harg : ComputableInPolyTime
          (fun p : List Bool × ℕ × List (List (List Bool)) => (p.1, p.2.2))
          studentInputEnc (encPair encBits (encList (encList encBits))) :=
        (ComputableInPolyTime.fst encBits _).prod ((ComputableInPolyTime.snd encBits _).snd')
      exact oracle_ite (hcond.computableInPolyTimeWithOracle _)
        ((hround_comp R).preprocess harg) ih
  refine ⟨k - 1, mem_StudentTeacherClass_iff.mpr ⟨stu, hstu_comp, fun X zs hzs => ?_⟩⟩
  have hkEq : k - 1 + 1 = k := Nat.sub_add_cancel hkpos
  let _ : (PVLang i).Structure ℕ := pvNatStructure i
  have hNatM : ℕ ⊨ TPV i := ⟨fun _ h => h.2⟩
  let zN : Fin k → ℕ := fun r => bitsToCode0 ((zs r.1).getD 0 [])
  obtain ⟨r, w, hReal⟩ := hts ℕ (bitsToCode0 X) zN
  have hReal' := (hreal_ψ3 _ _ _ w).mp hReal
  refine ⟨r.1, by omega, 0, Nat.zero_lt_one, ?_⟩
  have hstu_r : stu (X, r.1, (List.range r.1).map zs) =
      [codeToBits0 ((ts r).realize (Sum.elim (fun _ => bitsToCode0 X)
        (fun j : Fin r.1 => zN ⟨j.1, j.2.trans r.2⟩)))] := by
    rw [show stu = dispatchRounds roundF k from rfl,
      dispatchRounds_eq roundF r.2 X ((List.range r.1).map zs)]
    simp only [roundF, r.2, ↓reduceDIte, relabelT, Term.realize_relabel]
    congr 2; congr 1; funext a
    rcases a with ⟨⟩ | j
    · rfl
    · simp only [Function.comp_apply, Sum.elim_inr, Fin.cases_succ, zN]
      have hlt : j.1 < r.1 := j.2
      rw [List.getD_eq_getElem ((List.range r.1).map zs) [] (by simp [hlt]),
        List.getElem_map, List.getElem_range]
  rw [hstu_r, List.getD_cons_zero]
  have hzLen : ((zs r.1).getD 0 []).length = P.pZ.eval X.length := by
    have h0 : 0 < (zs r.1).length := by rw [(hzs r.1 (by omega)).1]; omega
    rw [List.getD_eq_getElem _ _ h0]
    exact (hzs r.1 (by omega)).2 _ (List.getElem_mem h0)
  refine hSound X _ _ hzLen ?_
  rw [bitsToCode0_codeToBits0]
  refine hReal' ?_
  rw [pvNatStructure_relMap_le, pvNatStructure_funMap]
  simpa only [zN, bitsToCode0_codeToBits0, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons] using
    htBound X (codeToBits0 ((ts r).realize (Sum.elim (fun _ => bitsToCode0 X)
      (fun j : Fin r.1 => zN ⟨j.1, j.2.trans r.2⟩)))) ((zs r.1).getD 0 []) hzLen

/-- **KPT Witnessing for `T^i_2`**: Immediate corollary of `thm_tpv_kpt_witness` and
`T2_subset_TPV`. -/
theorem thm_t2_kpt_witness {i : ℕ} (P : TFSigmaPProblem i) (tBound : PVFunc 0 2)
    (htBound : ∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
      bitsToCode0 Z ≤ tBound.fn ![bitsToCode0 X, bitsToCode0 Y])
    (ψ : (PVLang 0).BoundedFormula (Fin 2) 1) (hψ : ψ.IsQF)
    (hSound : ∀ X Y Z : List Bool, Z.length = P.pZ.eval X.length →
      @BoundedFormula.Realize (PVLang 0) ℕ (pvNatStructure 0) (Fin 2) 1 ψ
        ![bitsToCode0 X, bitsToCode0 Y] ![bitsToCode0 Z] →
      P.φ (X, Y, Z) = true)
    (hProv : ∀ (M : Type) [(PVLang 0).Structure M] [M ⊨ T2 i] [Nonempty M] (x : M),
      ∃ y : M, ∀ z : M,
        Structure.RelMap (L := PVLang 0) PVRel.le
          ![z, Structure.funMap (L := PVLang 0) tBound ![x, y] ] →
        ψ.Realize ![x, y] ![z]) :
    ∃ R : ℕ, P ∈ StudentTeacherClass i (fun _ => R + 1) (fun _ => 1) := by
  let e0i := pvLangHom (Nat.zero_le i)
  refine thm_tpv_kpt_witness P (pvFuncLift (Nat.zero_le i) tBound)
    (fun X Y Z hZ => by rw [pvFuncLift_fn]; exact htBound X Y Z hZ)
    (e0i.onBoundedFormula ψ) (isQF_onBoundedFormula e0i hψ)
    (fun X Y Z hZ hReal => hSound X Y Z hZ ((pvLangHom_realize_boundedFormula (Nat.zero_le i) ψ
      ![bitsToCode0 X, bitsToCode0 Y] ![bitsToCode0 Z]).mp hReal))
    (fun M _ hM _ x => ?_)
  let _ : (PVLang 0).Structure M := e0i.reduct M
  have hMT2 : M ⊨ T2 i := by
    refine ⟨fun σ hσ => ?_⟩
    have hmod := Theory.models_sentence_iff.mp (T2_subset_TPV i σ hσ)
      (Theory.ModelType.of (TPV i) M)
    exact (e0i.realize_onSentence (M := M) σ).mp hmod
  obtain ⟨y, hy⟩ := hProv M x
  refine ⟨y, fun z hz => ?_⟩
  rw [e0i.realize_onBoundedFormula]
  refine hy z ?_
  change Structure.RelMap (L := PVLang i) (e0i.onRelation PVRel.le)
    ![z, Structure.funMap (L := PVLang i) (e0i.onFunction tBound) ![x, y] ]
  rwa [pvLangHom_onRelation, pvLangHom_onFunction]

end Papers.arxiv_2602_19934
