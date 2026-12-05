module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francisco Olivares, Gonzalo Navarro,
   "Practical Linear-Time Computation of Smallest Suffixient Sets", arXiv:2606.31034,
   https://arxiv.org/abs/2606.31034. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_31034.SuffixientCharacterization
import Mathlib.Data.Fintype.Card
import Mathlib.Data.List.GetD

/-!
# Algorithm 1 (PLC-Algorithm) and Lemma 1

This module formalizes Algorithm 1 (`\label{alg:plain-lc-algo}`, `main.tex:230-263`) and its
correctness, linear-time, and linear-space lemma (`main.tex:265-273`) from Francisco Olivares and
Gonzalo Navarro, *Practical Linear-Time Computation of Smallest Suffixient Sets*
(`arXiv:2606.31034`).

## Contents

1. **Linear-time monotone-stack PSV and NSV array builders** (`computeBoxLeftArray`,
   `computeNSVArray`): faithful `O(n)` constructions (`main.tex:239-240`, citing `[BerkmanSV93]`),
   with exact correctness and amortized pop-count bounds (`pops ≤ L.length`).
2. **Literal Algorithm 1 (`plcAlgorithm`, `plcRun`)**: line-by-line formalization of
   `alg:plain-lc-algo` (`main.tex:230-263`), proving that for any sentinel-terminated text `T` of
   length `≥ 2` over its effective alphabet (`∀ c : α, c ∈ T`), `plcAlgorithm T` computes a
   smallest suffixient set in `O(n)` elementary operations and `O(n)` space.
3. **Sharpness counterexamples and guarded repair (`plcAlgorithmGuarded`)**: concrete compiling
   counterexamples showing that literal `alg:plain-lc-algo` spuriously emits `text_pos = 0` when
   `Σ` contains an unused symbol or when `|T| = 1`, together with the guarded variant
   `plcAlgorithmGuarded` that is unconditionally correct for every sentinel-terminated text over
   any finite alphabet.
-/

public section

namespace Papers.arxiv_2606_31034

open Cslib.Algorithms.Lean.SuffixArray
open Cslib.Algorithms.Lean.BurrowsWheeler

/-! ## Linear-time stack construction of `boxLeft` (`1`-based PSV) and `nsv` arrays -/

/-- Pop indices `top` from `stk` while `L[i]! ≤ L[top]!`, returning `(remainingStack, popCount)`.
-/
@[expose] def popGe (L : List ℕ) (i : ℕ) : List ℕ → List ℕ × ℕ
  | [] => ([], 0)
  | top :: rest =>
    if L[i]! ≤ L[top]! then
      let (stk', p) := popGe L i rest
      (stk', p + 1)
    else
      (top :: rest, 0)

/-- One forward step of the linear-time `boxLeft` (`1`-based PSV) stack scan at index `i`. -/
@[expose] def boxLeftStep (L : List ℕ) (i : ℕ) (st : List ℕ × Array ℕ × ℕ) :
    List ℕ × Array ℕ × ℕ :=
  let (stk, out, pops) := st
  let (stk', p) := popGe L i stk
  let val := match stk' with
    | [] => 0
    | top :: _ => top + 1
  (i :: stk', out.push val, pops + p)

/-- Prefix scan computing `boxLeft L` (`1`-based `\mathrm{PSV}(L)`) on indices `0, …, k - 1`. -/
@[expose] def computeBoxLeftLoop (L : List ℕ) : ℕ → List ℕ × Array ℕ × ℕ
  | 0 => ([], #[], 0)
  | k + 1 => boxLeftStep L k (computeBoxLeftLoop L k)

/-- Linear-time monotone-stack computation of the `boxLeft` (`1`-based PSV) array of `L`, returning
`(arr, totalPops)`. -/
@[expose] def computeBoxLeftArray (L : List ℕ) : Array ℕ × ℕ :=
  let res := computeBoxLeftLoop L L.length
  (res.2.1, res.2.2)

theorem popGe_spec (L : List ℕ) (i : ℕ) (stk : List ℕ) :
    let (stk', p) := popGe L i stk
    stk'.length + p = stk.length ∧
      (∃ pref, stk = pref ++ stk' ∧ (∀ x ∈ pref, L[i]! ≤ L[x]!) ∧
        match stk' with
        | [] => True
        | top :: _ => L[top]! < L[i]!) := by
  induction stk with
  | nil => exact ⟨rfl, [], rfl, fun _ h => (List.not_mem_nil h).elim, trivial⟩
  | cons top rest ih =>
    unfold popGe
    split_ifs with hle
    · obtain ⟨hlen, pref, hpref, hge, htop⟩ := ih
      refine ⟨by simp only [List.length_cons]; omega, top :: pref,
        by rw [List.cons_append, ← hpref], fun x hx => ?_, htop⟩
      rcases List.mem_cons.mp hx with rfl | hx'
      · exact hle
      · exact hge x hx'
    · push Not at hle
      exact ⟨rfl, [], rfl, fun _ h => (List.not_mem_nil h).elim, hle⟩

private structure BoxLeftLoopInv (L : List ℕ) (k : ℕ) (st : List ℕ × Array ℕ × ℕ) : Prop where
  size_eq : st.2.1.size = k
  entries : ∀ t (ht : t < k), st.2.1[t]'(by rw [size_eq]; exact ht) = boxLeft L t
  stk_lt : ∀ x ∈ st.1, x < k
  stk_sorted : st.1.Pairwise (· > ·)
  dom : ∀ x < k, x ∉ st.1 → ∃ j, x < j ∧ j < k ∧ L[j]! ≤ L[x]!
  pops_eq : st.1.length + st.2.2 = k

private theorem computeBoxLeftLoop_inv (L : List ℕ) (k : ℕ) :
    BoxLeftLoopInv L k (computeBoxLeftLoop L k) := by
  induction k with
  | zero =>
    refine ⟨rfl, fun _ ht => (Nat.not_lt_zero _ ht).elim, fun _ h => (List.not_mem_nil h).elim,
      List.Pairwise.nil, fun _ h _ => (Nat.not_lt_zero _ h).elim, rfl⟩
  | succ k ih =>
    unfold computeBoxLeftLoop boxLeftStep
    set st := computeBoxLeftLoop L k
    set res := popGe L k st.1
    have hpop := popGe_spec L k st.1
    change res.1.length + res.2 = st.1.length ∧ _ at hpop
    obtain ⟨hpop_len, pref, hpref_eq, hpref_ge, htop_lt⟩ := hpop
    have hstk'_sub : ∀ x ∈ res.1, x ∈ st.1 := fun x hx =>
      hpref_eq ▸ List.mem_append_right pref hx
    have hstk'_sorted : res.1.Pairwise (· > ·) := by
      have hp := ih.stk_sorted
      rw [hpref_eq, List.pairwise_append] at hp
      exact hp.2.1
    -- Prove the computed value for `k` equals `boxLeft L k`.
    have hval_eq : (match res.1 with | [] => 0 | top :: _ => top + 1) = boxLeft L k := by
      cases hres : res.1 with
      | nil =>
        symm
        rw [boxLeft_eq_zero_iff]
        -- Strong induction from `k - 1` down to `0` showing `L[k]! ≤ L[x]!` for all `x < k`.
        have hdom_all : ∀ d x, x < k → k - x = d → L[k]! ≤ L[x]! := by
          intro d
          induction d using Nat.strong_induction_on with
          | ind d ihd =>
            intro x hxk hdx
            by_cases hx_stk : x ∈ st.1
            · rw [hpref_eq, hres, List.append_nil] at hx_stk
              exact hpref_ge x hx_stk
            · obtain ⟨j, hxj, hjk, hLjx⟩ := ih.dom x hxk hx_stk
              have hj := ihd (k - j) (by omega) j hjk rfl
              exact le_trans hj hLjx
        intro x hxk
        exact hdom_all (k - x) x hxk rfl
      | cons top tl =>
        rw [hres] at htop_lt
        have htop_mem : top ∈ st.1 := hstk'_sub top (hres ▸ List.mem_cons_self)
        have htop_lt_k : top < k := ih.stk_lt top htop_mem
        symm
        refine (boxLeft_eq_iff L k (top + 1)).mpr ⟨by omega, ?_, by simpa using htop_lt⟩
        -- For every `j` with `top < j < k`, show `L[k]! ≤ L[j]!` by downward induction.
        have hdom_mid : ∀ d j, top < j → j < k → k - j = d → L[k]! ≤ L[j]! := by
          intro d
          induction d using Nat.strong_induction_on with
          | ind d ihd =>
            intro j htj hjk hdj
            by_cases hj_stk : j ∈ st.1
            · rw [hpref_eq, hres, List.mem_append] at hj_stk
              rcases hj_stk with hj_pref | hj_tail
              · exact hpref_ge j hj_pref
              · rcases List.mem_cons.mp hj_tail with rfl | hj_tl
                · omega
                · rw [hres, List.pairwise_cons] at hstk'_sorted
                  have := hstk'_sorted.1 j hj_tl
                  omega
            · obtain ⟨j', hjj', hj'k, hLj'⟩ := ih.dom j hjk hj_stk
              have hj' := ihd (k - j') (by omega) j' (by omega) hj'k rfl
              exact le_trans hj' hLj'
        intro j htop_j hjk
        rcases eq_or_lt_of_le hjk with rfl | hlt_k
        · exact le_rfl
        · exact hdom_mid (k - j) j (by omega) hlt_k rfl
    refine ⟨by simp [ih.size_eq], ?_, ?_, ?_, ?_, ?_⟩
    · intro t ht
      rw [Array.getElem_push]
      split_ifs with htk
      · exact ih.entries t (by rw [ih.size_eq] at htk; exact htk)
      · have heq : t = k := by rw [ih.size_eq] at htk; omega
        subst heq
        exact hval_eq
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx'
      · omega
      · exact Nat.lt_succ_of_lt (ih.stk_lt x (hstk'_sub x hx'))
    · rw [List.pairwise_cons]
      exact ⟨fun x hx => ih.stk_lt x (hstk'_sub x hx), hstk'_sorted⟩
    · intro x hxk hx_not
      have hx_ne : x ≠ k := fun heq => hx_not (heq ▸ List.mem_cons_self)
      have hx_lt_k : x < k := by omega
      have hx_not_res : x ∉ res.1 := fun h => hx_not (List.mem_cons_of_mem k h)
      by_cases hx_st : x ∈ st.1
      · rw [hpref_eq, List.mem_append] at hx_st
        have hx_pref : x ∈ pref := hx_st.resolve_right hx_not_res
        exact ⟨k, hx_lt_k, Nat.lt_succ_self k, hpref_ge x hx_pref⟩
      · obtain ⟨j, hxj, hjk, hLj⟩ := ih.dom x hx_lt_k hx_st
        exact ⟨j, hxj, Nat.lt_succ_of_lt hjk, hLj⟩
    · change (k :: res.1).length + (st.2.2 + res.2) = k + 1
      have h1 : st.1.length + st.2.2 = k := ih.pops_eq
      simp only [List.length_cons]
      omega

/-- Correctness and linear pop-count bound for `computeBoxLeftArray`. -/
theorem computeBoxLeftArray_spec (L : List ℕ) :
    (computeBoxLeftArray L).1.size = L.length ∧
      (∀ i < L.length, (computeBoxLeftArray L).1[i]! = boxLeft L i) ∧
      (computeBoxLeftArray L).2 ≤ L.length := by
  have h := computeBoxLeftLoop_inv L L.length
  refine ⟨h.size_eq, fun i hi => ?_, ?_⟩
  · change (computeBoxLeftLoop L L.length).2.1[i]! = boxLeft L i
    rw [getElem!_pos _ i (by rw [h.size_eq]; exact hi)]
    exact h.entries i hi
  · change (computeBoxLeftLoop L L.length).2.2 ≤ L.length
    have := h.pops_eq
    omega

/-- Pop indices `top` from `stk` while `L[i]! < L[top]!`, writing `i` into `out[top]` and counting
pops. -/
@[expose] def popGtSet (L : List ℕ) (i : ℕ) :
    List ℕ → Array ℕ → List ℕ × Array ℕ × ℕ
  | [], out => ([], out, 0)
  | top :: rest, out =>
    if L[i]! < L[top]! then
      let (stk', out', p) := popGtSet L i rest (out.set! top i)
      (stk', out', p + 1)
    else
      (top :: rest, out, 0)

/-- Prefix scan computing `\mathrm{NSV}(L)` on indices `0, …, k - 1`. -/
@[expose] def computeNSVLoop (L : List ℕ) : ℕ → List ℕ × Array ℕ × ℕ
  | 0 => ([], Array.replicate L.length L.length, 0)
  | k + 1 =>
    let (stk, out, pops) := computeNSVLoop L k
    let (stk', out', p) := popGtSet L k stk out
    (k :: stk', out', pops + p)

/-- Linear-time monotone-stack computation of the `\mathrm{NSV}` array of `L`, returning
`(arr, totalPops)`. -/
@[expose] def computeNSVArray (L : List ℕ) : Array ℕ × ℕ :=
  let res := computeNSVLoop L L.length
  (res.2.1, res.2.2)

private theorem popGtSet_spec (L : List ℕ) (i : ℕ) (stk : List ℕ) (out : Array ℕ)
    (hnodup : stk.Nodup) (hlt : ∀ x ∈ stk, x < out.size) :
    let (stk', out', p) := popGtSet L i stk out
    stk'.length + p = stk.length ∧
      out'.size = out.size ∧
      (∃ pref, stk = pref ++ stk' ∧
        (∀ x ∈ pref, L[i]! < L[x]!) ∧
        (match stk' with | [] => True | top :: _ => L[top]! ≤ L[i]!) ∧
        (∀ x, x < out.size → out'[x]! = if x ∈ pref then i else out[x]!)) := by
  induction stk generalizing out with
  | nil =>
    exact ⟨rfl, rfl, [], rfl, fun _ h => (List.not_mem_nil h).elim, trivial, fun _ _ => by simp⟩
  | cons top rest ih =>
    unfold popGtSet
    obtain ⟨htop_not_rest, hrest_nd⟩ := List.nodup_cons.mp hnodup
    have htop_sz : top < out.size := hlt top List.mem_cons_self
    have hrest_lt : ∀ x ∈ rest, x < (out.set! top i).size := fun x hx => by
      rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      exact hlt x (List.mem_cons_of_mem top hx)
    split_ifs with hgt
    · obtain ⟨hlen, hsz, pref, hpref, hpref_gt, htop_le, hout'⟩ := ih (out.set! top i) hrest_nd
        hrest_lt
      have hsz_eq : (out.set! top i).size = out.size := by
        rw [Array.set!_eq_setIfInBounds, Array.size_setIfInBounds]
      refine ⟨by simp only [List.length_cons]; omega, hsz.trans hsz_eq, top :: pref,
        by rw [List.cons_append, ← hpref], fun x hx => ?_, htop_le, fun x hx => ?_⟩
      · rcases List.mem_cons.mp hx with rfl | hx'
        · exact hgt
        · exact hpref_gt x hx'
      · rw [hout' x (hsz_eq.symm ▸ hx)]
        by_cases hx_top : x = top
        · subst hx_top
          have hx_not_pref : x ∉ pref := fun h =>
            htop_not_rest (hpref ▸ List.mem_append_left _ h)
          simp only [hx_not_pref, ↓reduceIte, List.mem_cons_self]
          rw [Array.set!_eq_setIfInBounds,
            getElem!_pos _ x (by rw [Array.size_setIfInBounds]; exact hx),
            Array.getElem_setIfInBounds_self]
        · have hmem_cons : (x ∈ top :: pref) ↔ x ∈ pref := by simp [hx_top]
          simp only [hmem_cons]
          split_ifs
          · rfl
          · rw [Array.set!_eq_setIfInBounds,
              getElem!_pos _ x (by rw [Array.size_setIfInBounds]; exact hx),
              Array.getElem_setIfInBounds_ne hx (Ne.symm hx_top),
              getElem!_pos out x hx]
    · push Not at hgt
      exact ⟨rfl, rfl, [], rfl, fun _ h => (List.not_mem_nil h).elim, hgt, fun _ _ => by simp⟩

private structure NSVLoopInv (L : List ℕ) (k : ℕ) (st : List ℕ × Array ℕ × ℕ) : Prop where
  size_eq : st.2.1.size = L.length
  stk_mem : ∀ x, x ∈ st.1 ↔ x < k ∧ k ≤ nsv L x
  stk_sorted : st.1.Pairwise (· > ·)
  stk_mono : st.1.Pairwise (fun a b => L[b]! ≤ L[a]!)
  out_spec : ∀ x < L.length, st.2.1[x]! = if nsv L x < k then nsv L x else L.length
  pops_eq : st.1.length + st.2.2 = k

private theorem computeNSVLoop_inv (L : List ℕ) {k : ℕ} (hk : k ≤ L.length) :
    NSVLoopInv L k (computeNSVLoop L k) := by
  induction k with
  | zero =>
    unfold computeNSVLoop
    refine ⟨Array.size_replicate, fun x => by simp, List.Pairwise.nil, List.Pairwise.nil,
      fun x hx => by
        simp only [Nat.not_lt_zero, ↓reduceIte]
        rw [getElem!_pos (Array.replicate L.length L.length) x
          (by rw [Array.size_replicate]; exact hx), Array.getElem_replicate],
      rfl⟩
  | succ k ih =>
    have ih' := ih (by omega)
    unfold computeNSVLoop
    set st := computeNSVLoop L k
    set res := popGtSet L k st.1 st.2.1
    have hstk_nd : st.1.Nodup := ih'.stk_sorted.imp (fun h => ne_of_gt h)
    have hstk_lt : ∀ x ∈ st.1, x < st.2.1.size := fun x hx => by
      rw [ih'.size_eq]
      have := (ih'.stk_mem x).mp hx
      omega
    have hpop := popGtSet_spec L k st.1 st.2.1 hstk_nd hstk_lt
    change res.1.length + res.2.2 = st.1.length ∧ _ at hpop
    obtain ⟨hpop_len, hsz_eq, pref, hpref_eq, hpref_gt, htop_le, hout'⟩ := hpop
    -- Every `x ∈ pref` has `nsv L x = k`, and every `x ∈ res.1` has `k + 1 ≤ nsv L x`.
    have hpref_nsv : ∀ x ∈ pref, nsv L x = k := by
      intro x hx
      have hx_st : x ∈ st.1 := hpref_eq ▸ List.mem_append_left res.1 hx
      obtain ⟨hxk, hnsv_ge⟩ := (ih'.stk_mem x).mp hx_st
      have hle : nsv L x ≤ k :=
        (nsv_le_iff L (by omega) (by omega)).mpr
          (Or.inr ⟨k, hxk, le_rfl, by omega, hpref_gt x hx⟩)
      omega
    have hres_le : ∀ x ∈ res.1, L[x]! ≤ L[k]! := by
      cases hres : res.1 with
      | nil => intro _ h; exact (List.not_mem_nil h).elim
      | cons top tl =>
        rw [hres] at htop_le
        have hmono := ih'.stk_mono
        rw [hpref_eq, hres, List.pairwise_append] at hmono
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hx_tl
        · exact htop_le
        · exact le_trans ((List.pairwise_cons.mp hmono.2.1).1 x hx_tl) htop_le
    have hres_nsv : ∀ x ∈ res.1, k + 1 ≤ nsv L x := by
      intro x hx
      have hx_st : x ∈ st.1 := hpref_eq ▸ List.mem_append_right pref hx
      obtain ⟨hxk, hnsv_ge⟩ := (ih'.stk_mem x).mp hx_st
      have hne : nsv L x ≠ k := by
        intro heq
        have hlt := getElem!_nsv_lt L (i := x) (by omega)
        rw [heq] at hlt
        have := hres_le x hx
        omega
      omega
    have hmem_pref_iff : ∀ x, x ∈ pref ↔ x < k ∧ nsv L x = k := by
      intro x
      constructor
      · intro hx
        have hx_st : x ∈ st.1 := hpref_eq ▸ List.mem_append_left res.1 hx
        exact ⟨((ih'.stk_mem x).mp hx_st).1, hpref_nsv x hx⟩
      · rintro ⟨hxk, hnsv_eq⟩
        have hx_st : x ∈ st.1 := (ih'.stk_mem x).mpr ⟨hxk, by omega⟩
        rw [hpref_eq, List.mem_append] at hx_st
        refine hx_st.resolve_right fun hx_res => ?_
        have := hres_nsv x hx_res
        omega
    have hres_sorted : res.1.Pairwise (· > ·) := by
      have hp := ih'.stk_sorted
      rw [hpref_eq, List.pairwise_append] at hp
      exact hp.2.1
    have hres_mono : res.1.Pairwise (fun a b => L[b]! ≤ L[a]!) := by
      have hp := ih'.stk_mono
      rw [hpref_eq, List.pairwise_append] at hp
      exact hp.2.1
    refine ⟨hsz_eq.trans ih'.size_eq, ?_, ?_, ?_, ?_, ?_⟩
    · intro x
      rw [List.mem_cons]
      constructor
      · rintro (hx_eq | hx)
        · subst hx_eq
          exact ⟨Nat.lt_succ_self x, lt_nsv L (by omega)⟩
        · have hx_st : x ∈ st.1 := hpref_eq ▸ List.mem_append_right pref hx
          exact ⟨Nat.lt_succ_of_lt ((ih'.stk_mem x).mp hx_st).1, hres_nsv x hx⟩
      · rintro ⟨hxk1, hnsv_ge⟩
        rcases eq_or_lt_of_le (Nat.le_of_lt_succ hxk1) with rfl | hxk
        · exact Or.inl rfl
        · right
          have hx_st : x ∈ st.1 := (ih'.stk_mem x).mpr ⟨hxk, by omega⟩
          rw [hpref_eq, List.mem_append] at hx_st
          refine hx_st.resolve_left fun hx_pref => ?_
          have := hpref_nsv x hx_pref
          omega
    · rw [List.pairwise_cons]
      exact ⟨fun x hx => ((ih'.stk_mem x).mp (hpref_eq ▸ List.mem_append_right pref hx)).1,
        hres_sorted⟩
    · rw [List.pairwise_cons]
      exact ⟨hres_le, hres_mono⟩
    · intro x hx
      rw [hout' x (ih'.size_eq.symm ▸ hx)]
      by_cases hx_pref : x ∈ pref
      · obtain ⟨hxk, hnsv_eq⟩ := (hmem_pref_iff x).mp hx_pref
        simp [hx_pref, hnsv_eq]
      · simp only [hx_pref, ↓reduceIte, ih'.out_spec x hx]
        by_cases hlt_k : nsv L x < k
        · simp [hlt_k, Nat.lt_succ_of_lt hlt_k]
        · have hnot_lt : ¬(nsv L x < k + 1) := by
            intro hlt1
            have hnsv_eq : nsv L x = k := by omega
            have hxk : x < k := by have := lt_nsv L hx; omega
            exact hx_pref ((hmem_pref_iff x).mpr ⟨hxk, hnsv_eq⟩)
          simp [hlt_k, hnot_lt]
    · change (k :: res.1).length + (st.2.2 + res.2.2) = k + 1
      have h1 : st.1.length + st.2.2 = k := ih'.pops_eq
      simp only [List.length_cons]
      omega

/-- Correctness and linear pop-count bound for `computeNSVArray`. -/
theorem computeNSVArray_spec (L : List ℕ) :
    (computeNSVArray L).1.size = L.length ∧
      (∀ i < L.length, (computeNSVArray L).1[i]! = nsv L i) ∧
      (computeNSVArray L).2 ≤ L.length := by
  have h := computeNSVLoop_inv L le_rfl
  refine ⟨h.size_eq, fun i hi => ?_, ?_⟩
  · change (computeNSVLoop L L.length).2.1[i]! = nsv L i
    have h1 := h.out_spec i hi
    rw [h1]
    split_ifs with hlt
    · rfl
    · have hle := nsv_le_length L i
      omega
  · change (computeNSVLoop L L.length).2.2 ≤ L.length
    have := h.pops_eq
    omega

/-! ## Algorithm 1: PLC-Algorithm (`\label{alg:plain-lc-algo}`, `main.tex:230-263`) -/

/-- Per-symbol state `R[c]` stored by Algorithm 1 (`alg:plain-lc-algo`, `main.tex:242`). -/
@[ext] structure PLCEntry where
  /-- `0`-based suffix-array position of the last seen `c`-run break (`0` initially, corresponding
  to `1`-based `sa_pos = 1`). -/
  saPos : ℕ
  /-- `1`-based text position `n - SA_r[i'] + 1` (`0` initially). -/
  textPos : ℕ
  /-- Whether the last seen `c`-run break is a `c`-candidate (`true` initially). -/
  candidate : Bool
  deriving DecidableEq, Repr

/-- Initial entry `(sa_pos := 1, text_pos := 0, candidate := true)` in `0`-based rank coordinates
(`main.tex:242`). -/
@[expose] def PLCEntry.init : PLCEntry :=
  { saPos := 0, textPos := 0, candidate := true }

theorem plcEntry_init_saPos : PLCEntry.init.saPos = 0 := rfl

theorem plcEntry_init_textPos : PLCEntry.init.textPos = 0 := rfl

theorem plcEntry_init_candidate : PLCEntry.init.candidate = true := rfl

/-- Inner update of Algorithm 1 (`main.tex:246-256`) for one `i' ∈ {i - 1, i}` with symbol
`c = BWT_r[i']` and `1`-based text position `tp = n - SA_r[i']`. -/
@[expose] def plcUpdate {α : Type*} [DecidableEq α]
    (nsvArr psv1Arr : Array ℕ) (i : ℕ) (c : α) (tp : ℕ)
    (S : Finset ℕ) (R : α → PLCEntry) : Finset ℕ × (α → PLCEntry) :=
  let e := R c
  let (S', cand1) :=
    if nsvArr[e.saPos]! ≤ i && e.candidate then
      (insert e.textPos S, false)
    else
      (S, e.candidate)
  let cand2 := if e.saPos < psv1Arr[i]! then true else cand1
  (S', Function.update R c { saPos := i, textPos := tp, candidate := cand2 })

theorem plcUpdate_fst {α : Type*} [DecidableEq α]
    (nsvArr psv1Arr : Array ℕ) (i : ℕ) (c : α) (tp : ℕ)
    (S : Finset ℕ) (R : α → PLCEntry) :
    (plcUpdate nsvArr psv1Arr i c tp S R).1 =
      if nsvArr[(R c).saPos]! ≤ i && (R c).candidate then insert (R c).textPos S else S := by
  dsimp only [plcUpdate]
  split_ifs <;> rfl

theorem plcUpdate_snd_self {α : Type*} [DecidableEq α]
    (nsvArr psv1Arr : Array ℕ) (i : ℕ) (c : α) (tp : ℕ)
    (S : Finset ℕ) (R : α → PLCEntry) :
    (plcUpdate nsvArr psv1Arr i c tp S R).2 c =
      { saPos := i
        textPos := tp
        candidate :=
          if (R c).saPos < psv1Arr[i]! then true
          else if nsvArr[(R c).saPos]! ≤ i && (R c).candidate then false
          else (R c).candidate } := by
  dsimp only [plcUpdate]
  rw [Function.update_self]
  congr 1
  split_ifs <;> rfl

theorem plcUpdate_snd_ne {α : Type*} [DecidableEq α]
    (nsvArr psv1Arr : Array ℕ) (i : ℕ) {c d : α} (hdc : d ≠ c) (tp : ℕ)
    (S : Finset ℕ) (R : α → PLCEntry) :
    (plcUpdate nsvArr psv1Arr i c tp S R).2 d = R d := by
  dsimp only [plcUpdate]
  exact Function.update_of_ne hdc _ _

/-- Forward scan loop (`main.tex:243-257`) processing positions `0, …, k - 1` (`0`-based) of
`\mathrm{BWT}_r`. -/
@[expose] def plcScanLoop {α : Type*} [DecidableEq α]
    (B : List α) (sa : List ℕ) (nsvArr psv1Arr : Array ℕ) :
    ℕ → Finset ℕ → (α → PLCEntry) → Finset ℕ × (α → PLCEntry)
  | 0, S, R => (S, R)
  | k + 1, S, R =>
    let (S1, R1) := plcScanLoop B sa nsvArr psv1Arr k S R
    if h1 : 1 ≤ k then
      if h2 : k < B.length then
        if B[k]'h2 ≠ B[k - 1]'(by omega) then
          let (S2, R2) := plcUpdate nsvArr psv1Arr k (B[k - 1]'(by omega))
            (B.length - sa[k - 1]!) S1 R1
          plcUpdate nsvArr psv1Arr k (B[k]'h2) (B.length - sa[k]!) S2 R2
        else (S1, R1)
      else (S1, R1)
    else (S1, R1)

theorem plcScanLoop_zero {α : Type*} [DecidableEq α]
    (B : List α) (sa : List ℕ) (nsvArr psv1Arr : Array ℕ)
    (S : Finset ℕ) (R : α → PLCEntry) :
    plcScanLoop B sa nsvArr psv1Arr 0 S R = (S, R) := rfl

theorem plcScanLoop_one {α : Type*} [DecidableEq α]
    (B : List α) (sa : List ℕ) (nsvArr psv1Arr : Array ℕ)
    (S : Finset ℕ) (R : α → PLCEntry) :
    plcScanLoop B sa nsvArr psv1Arr 1 S R = (S, R) := by
  simp [plcScanLoop]

/-- Finalization loop of literal Algorithm 1 (`main.tex:258-261`). -/
@[expose] def plcFinalize {α : Type*} [Fintype α]
    (S : Finset ℕ) (R : α → PLCEntry) : Finset ℕ :=
  S ∪ (Finset.univ.filter (fun c : α => (R c).candidate)).image (fun c => (R c).textPos)

/-- Guarded finalization loop repairing the unused-symbol and singleton-text (`|T| = 1`) edge
cases (`R[c].textPos ≠ 0` guard, returning `{1}` when `|T| = 1`). -/
@[expose] def plcFinalizeGuarded {α : Type*} [Fintype α]
    (n : ℕ) (S : Finset ℕ) (R : α → PLCEntry) : Finset ℕ :=
  if n = 1 then {1}
  else
    S ∪ (Finset.univ.filter (fun c : α =>
      (R c).candidate && decide ((R c).textPos ≠ 0))).image (fun c => (R c).textPos)

/-- **Algorithm 1 (`PLC-Algorithm`)** (`\label{alg:plain-lc-algo}`, `main.tex:230-263`): literal
executable implementation using linear-time `PSV`/`NSV` stack precomputation. -/
@[expose] def plcAlgorithm {α : Type*} [LinearOrder α] [Fintype α] (T : List α) : Finset ℕ :=
  let B := bwtR T
  let L := lcpR T
  let sa := saR T
  let psv1Arr := (computeBoxLeftArray L).1
  let nsvArr := (computeNSVArray L).1
  let (S, R) := plcScanLoop B sa nsvArr psv1Arr B.length ∅ (fun _ => PLCEntry.init)
  plcFinalize S R

/-- Guarded repair of Algorithm 1 (`PLC-Algorithm`) that computes a smallest suffixient set for
every sentinel-terminated text over any finite alphabet (without requiring `|T| ≥ 2` or
alphabet surjectivity). -/
@[expose] def plcAlgorithmGuarded {α : Type*} [LinearOrder α] [Fintype α] (T : List α) :
    Finset ℕ :=
  let B := bwtR T
  let L := lcpR T
  let sa := saR T
  let psv1Arr := (computeBoxLeftArray L).1
  let nsvArr := (computeNSVArray L).1
  let (S, R) := plcScanLoop B sa nsvArr psv1Arr B.length ∅ (fun _ => PLCEntry.init)
  plcFinalizeGuarded T.length S R

theorem plcAlgorithm_eq_union {α : Type*} [LinearOrder α] [Fintype α] (T : List α) :
    let st := plcScanLoop (bwtR T) (saR T) (computeNSVArray (lcpR T)).1
      (computeBoxLeftArray (lcpR T)).1 (bwtR T).length ∅ (fun _ => PLCEntry.init)
    plcAlgorithm T =
      st.1 ∪ (Finset.univ.filter (fun c : α => (st.2 c).candidate)).image
        (fun c => (st.2 c).textPos) := rfl

theorem plcAlgorithmGuarded_eq_ite {α : Type*} [LinearOrder α] [Fintype α] (T : List α) :
    let st := plcScanLoop (bwtR T) (saR T) (computeNSVArray (lcpR T)).1
      (computeBoxLeftArray (lcpR T)).1 (bwtR T).length ∅ (fun _ => PLCEntry.init)
    plcAlgorithmGuarded T =
      if T.length = 1 then {1}
      else
        st.1 ∪ (Finset.univ.filter (fun c : α =>
          (st.2 c).candidate && decide ((st.2 c).textPos ≠ 0))).image
            (fun c => (st.2 c).textPos) := rfl

/-- Execution trace of Algorithm 1 (`PLC-Algorithm`) recording output, exact operation counts, and
exact working-structure cell counts (`main.tex:272`). -/
@[ext] structure PLCTrace where
  /-- Output set `\mathcal{S}`. -/
  output : Finset ℕ
  /-- Number of pops executed during `PSV` stack construction. -/
  psvPops : ℕ
  /-- Number of pops executed during `NSV` stack construction. -/
  nsvPops : ℕ
  /-- Number of scan loop iterations plus `PSV`/`NSV` pushes. -/
  scanSteps : ℕ
  /-- Number of finalization loop iterations (`σ = |Σ|`). -/
  finalSteps : ℕ
  /-- Total array cells allocated for `BWT_r`, `LCP_r`, `SA_r`, `PSV`, `NSV` (`5n`). -/
  arrayCells : ℕ
  /-- Number of entries in table `R` (`σ = |Σ|`). -/
  tableEntries : ℕ
  deriving DecidableEq

/-- Total elementary operations counted by `PLCTrace`. -/
@[expose] def PLCTrace.totalOps (tr : PLCTrace) : ℕ :=
  tr.psvPops + tr.nsvPops + tr.scanSteps + tr.finalSteps

/-- Total memory cells (arrays + table `R` + output set `\mathcal{S}`) counted by `PLCTrace`. -/
@[expose] def PLCTrace.totalSpace (tr : PLCTrace) : ℕ :=
  tr.arrayCells + tr.tableEntries + tr.output.card

/-- Instrumented execution of Algorithm 1 (`alg:plain-lc-algo`) returning output together with exact
operation and space counts (`main.tex:272`). -/
@[expose] def plcRun {α : Type*} [LinearOrder α] [Fintype α] (T : List α) : PLCTrace :=
  let B := bwtR T
  let L := lcpR T
  let sa := saR T
  let (psv1Arr, psvPops) := computeBoxLeftArray L
  let (nsvArr, nsvPops) := computeNSVArray L
  let (S, R) := plcScanLoop B sa nsvArr psv1Arr B.length ∅ (fun _ => PLCEntry.init)
  let out := plcFinalize S R
  { output := out
    psvPops := psvPops
    nsvPops := nsvPops
    scanSteps := 3 * B.length
    finalSteps := Fintype.card α
    arrayCells := B.length + L.length + sa.length + psv1Arr.size + nsvArr.size
    tableEntries := Fintype.card α }

/-! ## Correctness invariant for `plcScanLoop` -/

/-- Number of `c`-run breaks strictly before `k` in `B`. -/
private def countCRunBreaksBefore {α : Type*} [DecidableEq α] (B : List α) (c : α) (k : ℕ) : ℕ :=
  ((cRunBreaks B c).filter (· < k)).length

private theorem filter_lt_cRunBreaks_eq_take {α : Type*} [DecidableEq α] (B : List α) (c : α)
    (k : ℕ) :
    (cRunBreaks B c).filter (· < k) = (cRunBreaks B c).take (countCRunBreaksBefore B c k) := by
  have hsorted : (cRunBreaks B c).Pairwise (· < ·) := pairwise_lt_cRunBreaks B c
  -- For any strictly increasing list `l`, `l.filter (· < k) = l.take (l.filter (· < k)).length`.
  have aux : ∀ (l : List ℕ), l.Pairwise (· < ·) →
      l.filter (fun x => decide (x < k)) = l.take (l.filter (fun x => decide (x < k))).length := by
    intro l hl
    induction l with
    | nil => simp
    | cons a tl ih =>
      obtain ⟨ha_lt, htl⟩ := List.pairwise_cons.mp hl
      by_cases hak : a < k
      · rw [List.filter_cons_of_pos (by simpa using hak), List.length_cons, List.take_succ_cons,
          ← ih htl]
      · have hnil : tl.filter (fun x => decide (x < k)) = [] := by
          rw [List.filter_eq_nil_iff]
          intro x hx
          have := ha_lt x hx
          simp only [decide_eq_true_eq]
          omega
        rw [List.filter_cons_of_neg (by simpa using hak), hnil]
        rfl
  simpa only [countCRunBreaksBefore] using aux (cRunBreaks B c) hsorted

private theorem countCRunBreaksBefore_le {α : Type*} [DecidableEq α] (B : List α) (c : α) (k : ℕ) :
    countCRunBreaksBefore B c k ≤ (cRunBreaks B c).length :=
  List.length_filter_le _ _

private theorem countCRunBreaksBefore_length {α : Type*} [DecidableEq α] (B : List α) (c : α) :
    countCRunBreaksBefore B c B.length = (cRunBreaks B c).length := by
  unfold countCRunBreaksBefore
  rw [List.filter_eq_self.mpr]
  intro i hi
  simp [cRunBreaks_lt_length B c hi]

private theorem countCRunBreaksBefore_succ_of_not {α : Type*} [DecidableEq α] (B : List α) (c : α)
    (k : ℕ) (hnot : ¬IsCRunBreak B c k) :
    countCRunBreaksBefore B c (k + 1) = countCRunBreaksBefore B c k := by
  unfold countCRunBreaksBefore
  congr 1
  apply List.filter_congr
  intro i hi
  have hne : i ≠ k := fun heq => hnot (heq ▸ (mem_cRunBreaks_iff B c i).mp hi)
  simp only [decide_eq_decide]
  omega

private theorem countCRunBreaksBefore_succ_of_mem {α : Type*} [DecidableEq α] (B : List α) (c : α)
    (k : ℕ) (hmem : IsCRunBreak B c k) :
    let m := countCRunBreaksBefore B c k
    countCRunBreaksBefore B c (k + 1) = m + 1 ∧
      ∃ hm : m < (cRunBreaks B c).length, (cRunBreaks B c)[m]'hm = k := by
  set bs := cRunBreaks B c
  have hsorted : bs.Pairwise (· < ·) := pairwise_lt_cRunBreaks B c
  have hk_mem : k ∈ bs := (mem_cRunBreaks_iff B c k).mpr hmem
  obtain ⟨idx, hidx, hget⟩ := List.getElem_of_mem hk_mem
  have htake : bs.filter (fun x => decide (x < k)) = bs.take idx := by
    have h1 := filter_lt_cRunBreaks_eq_take B c k
    have hlen_eq : (bs.filter (fun x => decide (x < k))).length = idx := by
      -- Show `x ∈ bs.filter (· < k) ↔ ∃ j < idx, bs[j] = x` via `take` / `drop`.
      have hsplit : bs = bs.take idx ++ bs.drop idx := (List.take_append_drop idx bs).symm
      have hflt_take : (bs.take idx).filter (fun x => decide (x < k)) = bs.take idx := by
        rw [List.filter_eq_self]
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        simp only [List.length_take] at hj
        simp only [List.getElem_take, decide_eq_true_eq]
        rw [← hget]
        exact List.pairwise_iff_getElem.mp hsorted j idx (by omega) hidx (by omega)
      have hflt_drop : (bs.drop idx).filter (fun x => decide (x < k)) = [] := by
        rw [List.filter_eq_nil_iff]
        intro x hx
        obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
        simp only [List.length_drop] at hj
        simp only [List.getElem_drop, decide_eq_true_eq, not_lt]
        rcases Nat.eq_zero_or_pos j with rfl | hjpos
        · simp [hget]
        · rw [← hget]
          exact le_of_lt (List.pairwise_iff_getElem.mp hsorted idx (idx + j) hidx (by omega)
            (by omega))
      conv_lhs => rw [hsplit, List.filter_append, hflt_take, hflt_drop, List.append_nil]
      simp [Nat.min_eq_left hidx.le]
    simpa [countCRunBreaksBefore, bs, hlen_eq] using h1
  have hm_eq : countCRunBreaksBefore B c k = idx := by
    unfold countCRunBreaksBefore
    change (bs.filter (fun x => decide (x < k))).length = idx
    rw [htake, List.length_take, Nat.min_eq_left hidx.le]
  have htake1 : bs.filter (fun x => decide (x < k + 1)) = bs.take (idx + 1) := by
    have hsplit : bs = bs.take (idx + 1) ++ bs.drop (idx + 1) :=
      (List.take_append_drop (idx + 1) bs).symm
    have hflt_take : (bs.take (idx + 1)).filter (fun x => decide (x < k + 1)) =
        bs.take (idx + 1) := by
      rw [List.filter_eq_self]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      simp only [List.length_take] at hj
      simp only [List.getElem_take, decide_eq_true_eq]
      rcases eq_or_lt_of_le (show j ≤ idx by omega) with rfl | hlt
      · simp [hget]
      · have := List.pairwise_iff_getElem.mp hsorted j idx (by omega) hidx hlt
        omega
    have hflt_drop : (bs.drop (idx + 1)).filter (fun x => decide (x < k + 1)) = [] := by
      rw [List.filter_eq_nil_iff]
      intro x hx
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
      simp only [List.length_drop] at hj
      simp only [List.getElem_drop, decide_eq_true_eq, not_lt]
      have := List.pairwise_iff_getElem.mp hsorted idx (idx + 1 + j) hidx (by omega) (by omega)
      omega
    conv_lhs => rw [hsplit, List.filter_append, hflt_take, hflt_drop, List.append_nil]
  refine ⟨?_, hm_eq ▸ hidx, by simpa [hm_eq] using hget⟩
  have h1 : countCRunBreaksBefore B c (k + 1) = idx + 1 := by
    unfold countCRunBreaksBefore
    change (bs.filter (fun x => decide (x < k + 1))).length = idx + 1
    rw [htake1, List.length_take, Nat.min_eq_left (by omega)]
  omega

private structure PLCScanInv {α : Type*} [DecidableEq α]
    (B : List α) (L : List ℕ) (sa : List ℕ) (k : ℕ)
    (S : Finset ℕ) (R : α → PLCEntry) : Prop where
  table_zero : ∀ c : α, countCRunBreaksBefore B c k = 0 → R c = PLCEntry.init
  table_pos : ∀ c : α, ∀ m, countCRunBreaksBefore B c k = m + 1 →
    ∃ hm : m < (cRunBreaks B c).length,
      let j := (cRunBreaks B c)[m]'hm
      R c = { saPos := j
              textPos := B.length - sa[cRunBreakWitness B c j]!
              candidate := isCCandidateAt L (cRunBreaks B c) m }
  set_spec : ∀ x, x ∈ S ↔
    ∃ (c : α) (h : ℕ) (hh : h + 1 < countCRunBreaksBefore B c k),
      let hm : h < (cRunBreaks B c).length :=
        lt_of_lt_of_le (Nat.lt_of_succ_lt hh) (countCRunBreaksBefore_le B c k)
      IsLastCCandidate L (cRunBreaks B c) h ∧
        x = B.length - sa[cRunBreakWitness B c ((cRunBreaks B c)[h]'hm)]!

private theorem plcUpdate_preserves {α : Type*} [DecidableEq α]
    {B : List α} {L : List ℕ} {sa : List ℕ} {nsvArr psv1Arr : Array ℕ}
    (hL_len : L.length = B.length)
    (hL0 : ∀ h : 0 < L.length, L[0]'h = 0)
    (hnsv : ∀ j < B.length, nsvArr[j]! = nsv L j)
    (hpsv1 : ∀ j < B.length, psv1Arr[j]! = boxLeft L j)
    {k : ℕ} (hk1 : 1 ≤ k) (hk2 : k < B.length)
    {c : α} (hc_cb : IsCRunBreak B c k)
    {i' : ℕ} (hi'_mem : i' = k - 1 ∨ i' = k) (hi'_lt : i' < B.length) (hi'_eq : B[i']'hi'_lt = c)
    {S : Finset ℕ} {R : α → PLCEntry}
    (hinv_c0 : countCRunBreaksBefore B c k = 0 → R c = PLCEntry.init)
    (hinv_cpos : ∀ m, countCRunBreaksBefore B c k = m + 1 →
      ∃ hm : m < (cRunBreaks B c).length,
        let j := (cRunBreaks B c)[m]'hm
        R c = { saPos := j
                textPos := B.length - sa[cRunBreakWitness B c j]!
                candidate := isCCandidateAt L (cRunBreaks B c) m }) :
    let res := plcUpdate nsvArr psv1Arr k c (B.length - sa[i']!) S R
    let m := countCRunBreaksBefore B c k
    (∃ hm : m < (cRunBreaks B c).length,
      let j := (cRunBreaks B c)[m]'hm
      res.2 c = { saPos := j
                  textPos := B.length - sa[cRunBreakWitness B c j]!
                  candidate := isCCandidateAt L (cRunBreaks B c) m }) ∧
    (∀ d, d ≠ c → res.2 d = R d) ∧
    (∀ x, x ∈ res.1 ↔
      x ∈ S ∨ ∃ (m' : ℕ), m = m' + 1 ∧
        ∃ hm' : m' < (cRunBreaks B c).length,
          IsLastCCandidate L (cRunBreaks B c) m' ∧
            x = B.length - sa[cRunBreakWitness B c ((cRunBreaks B c)[m']'hm')]!) := by
  intro res m
  obtain ⟨hcount_succ, hm_lt, hm_get⟩ := countCRunBreaksBefore_succ_of_mem B c k hc_cb
  have hwit : i' = cRunBreakWitness B c k := cRunBreakWitness_eq_of_eq hc_cb hi'_mem hi'_lt hi'_eq
  have hother : ∀ d, d ≠ c → res.2 d = R d := fun d hdc => by
    simp only [res, plcUpdate, Function.update_of_ne hdc]
  rcases Nat.eq_zero_or_pos m with hm0 | hm_pos
  · -- First `c`-run break (`m = 0`): `R c = PLCEntry.init`.
    have hRc : R c = PLCEntry.init := hinv_c0 hm0
    have hnsv0 : nsvArr[0]! = B.length := by
      rw [hnsv 0 (by omega), ← hL_len]
      refine (nsv_eq_length_iff L 0).mpr fun j _ _ => ?_
      rw [getElem!_pos L 0 (by omega), hL0 (by omega)]
      exact Nat.zero_le _
    have hnot_le : ¬(nsvArr[0]! ≤ k) := by omega
    have hupd_eq : res = (S, Function.update R c
        { saPos := k, textPos := B.length - sa[i']!, candidate := true }) := by
      dsimp only [res, plcUpdate]
      rw [hRc]
      dsimp only [PLCEntry.init]
      simp only [hnot_le, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte, ite_self]
    refine ⟨⟨hm_lt, ?_⟩, hother, ?_⟩
    · rw [hupd_eq]
      dsimp only
      rw [Function.update_self, hm_get, ← hwit]
      have h0 : isCCandidateAt L (cRunBreaks B c) m = true := by
        rw [hm0, isCCandidateAt_zero]
        exact decide_eq_true (by omega)
      rw [h0]
    · intro x
      rw [hupd_eq]
      simp [hm0]
  · -- Subsequent `c`-run break (`m = m' + 1`).
    obtain ⟨m', hm_eq⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    obtain ⟨hm'_lt, hRc⟩ := hinv_cpos m' hm_eq
    set bs := cRunBreaks B c
    set j := bs[m']'hm'_lt
    have hj_lt_B : j < B.length := cRunBreaks_lt_length B c (List.getElem_mem hm'_lt)
    have hj_lt_L : j < L.length := hL_len.symm ▸ hj_lt_B
    have hnsv_j : nsvArr[j]! = nsv L j := hnsv j hj_lt_B
    have hpsv_k : psv1Arr[k]! = boxLeft L k := hpsv1 k hk2
    have hm'_succ_lt : m' + 1 < bs.length := by rw [← hm_eq]; exact hm_lt
    have hm'_succ_eq : bs[m' + 1]'hm'_succ_lt = k := by
      have h1 : bs[m]'hm_lt = k := hm_get
      simpa only [hm_eq] using h1
    have hlast_iff : (decide (nsvArr[j]! ≤ k) && isCCandidateAt L bs m') = true ↔
        IsLastCCandidate L bs m' := by
      rw [isLastCCandidate_iff, Bool.and_eq_true, decide_eq_true_eq, hnsv_j,
        ← boxRight_lt_iff_nsv_le L hj_lt_L]
      constructor
      · rintro ⟨hlt, hcand⟩
        refine ⟨hm'_lt, hcand, fun hnext => ?_⟩
        simpa only [hm'_succ_eq] using hlt
      · rintro ⟨_, hcand, hall⟩
        exact ⟨by simpa only [hm'_succ_eq] using hall hm'_succ_lt, hcand⟩
    have hcand_eq :
        (if j < psv1Arr[k]! then true
         else (if (decide (nsvArr[j]! ≤ k) && isCCandidateAt L bs m') = true
           then (insert (B.length - sa[cRunBreakWitness B c j]!) S, false)
           else (S, isCCandidateAt L bs m')).2) = isCCandidateAt L bs (m' + 1) := by
      have hstep_cand : isCCandidateAt L bs (m' + 1) =
          (decide (j < boxLeft L k) ||
            (decide (k ≤ boxRight L j) && isCCandidateAt L bs m')) := by
        rw [isCCandidateAt_succ L bs hm'_succ_lt, hm'_succ_eq]
      rw [hstep_cand, hpsv_k, hnsv_j]
      simp only [le_boxRight_iff_lt_nsv L hj_lt_L]
      by_cases h1 : j < boxLeft L k
      · simp [h1]
      · by_cases h2 : nsv L j ≤ k
        · have hnot : ¬(k < nsv L j) := by omega
          cases hc : isCCandidateAt L bs m' <;> simp [h1, h2, hnot]
        · have hlt : k < nsv L j := by omega
          cases hc : isCCandidateAt L bs m' <;> simp [h1, h2, hlt]
    refine ⟨⟨hm_lt, ?_⟩, hother, ?_⟩
    · dsimp only [res, plcUpdate]
      rw [hRc, Function.update_self]
      dsimp only
      have hcand_m : (if j < psv1Arr[k]! then true
          else (if (decide (nsvArr[j]! ≤ k) && isCCandidateAt L bs m') = true
            then (insert (B.length - sa[cRunBreakWitness B c j]!) S, false)
            else (S, isCCandidateAt L bs m')).2) = isCCandidateAt L bs m := by
        rw [hcand_eq, ← hm_eq]
      rw [hm_get, ← hwit, hcand_m]
    · intro x
      dsimp only [res, plcUpdate]
      rw [hRc]
      dsimp only
      split_ifs with hcond
      · have hlc : IsLastCCandidate L bs m' := hlast_iff.mp hcond
        rw [Finset.mem_insert]
        constructor
        · rintro (rfl | hxS)
          · exact Or.inr ⟨m', hm_eq, hm'_lt, hlc, rfl⟩
          · exact Or.inl hxS
        · rintro (hxS | ⟨m'', hm'', hm''_lt, _, rfl⟩)
          · exact Or.inr hxS
          · have : m'' = m' := by omega
            subst this
            exact Or.inl rfl
      · have hnlc : ¬IsLastCCandidate L bs m' := fun h => hcond (hlast_iff.mpr h)
        constructor
        · exact Or.inl
        · rintro (hxS | ⟨m'', hm'', hm''_lt, hlc, _⟩)
          · exact hxS
          · have : m'' = m' := by omega
            subst this
            exact (hnlc hlc).elim

private theorem plcScanLoop_inv {α : Type*} [DecidableEq α]
    {B : List α} {L : List ℕ} {sa : List ℕ} {nsvArr psv1Arr : Array ℕ}
    (hL_len : L.length = B.length)
    (hL0 : ∀ h : 0 < L.length, L[0]'h = 0)
    (hnsv : ∀ j < B.length, nsvArr[j]! = nsv L j)
    (hpsv1 : ∀ j < B.length, psv1Arr[j]! = boxLeft L j)
    {k : ℕ} (hk : k ≤ B.length) :
    let (S, R) := plcScanLoop B sa nsvArr psv1Arr k ∅ (fun _ => PLCEntry.init)
    PLCScanInv B L sa k S R := by
  induction k with
  | zero =>
    refine ⟨fun _ _ => rfl, fun c m hm => ?_, fun x => ?_⟩
    · simp [countCRunBreaksBefore] at hm
    · simp [countCRunBreaksBefore]
  | succ k ih =>
    have ih' := ih (by omega)
    set res1 := plcScanLoop B sa nsvArr psv1Arr k ∅ (fun _ => PLCEntry.init)
    change PLCScanInv B L sa k res1.1 res1.2 at ih'
    have hstep_eq : plcScanLoop B sa nsvArr psv1Arr (k + 1) ∅ (fun _ => PLCEntry.init) =
        if h1 : 1 ≤ k then
          if h2 : k < B.length then
            if B[k]'h2 ≠ B[k - 1]'(by omega) then
              let (S2, R2) := plcUpdate nsvArr psv1Arr k (B[k - 1]'(by omega))
                (B.length - sa[k - 1]!) res1.1 res1.2
              plcUpdate nsvArr psv1Arr k (B[k]'h2) (B.length - sa[k]!) S2 R2
            else res1
          else res1
        else res1 := rfl
    dsimp only
    rw [hstep_eq]
    by_cases hk1 : 1 ≤ k
    · have hk2 : k < B.length := by omega
      simp only [hk1, hk2, ↓reduceDIte]
      split_ifs with hbrk
      · set c1 := B[k - 1]'(by omega)
        set c2 := B[k]'hk2
        have hc12 : c1 ≠ c2 := Ne.symm hbrk
        have hcb1 : IsCRunBreak B c1 k := ⟨hk1, hk2, Ne.symm hbrk, Or.inl rfl⟩
        have hcb2 : IsCRunBreak B c2 k := ⟨hk1, hk2, Ne.symm hbrk, Or.inr rfl⟩
        set res2 := plcUpdate nsvArr psv1Arr k c1 (B.length - sa[k - 1]!) res1.1 res1.2
        have hstep1 := plcUpdate_preserves (S := res1.1) hL_len hL0 hnsv hpsv1 hk1 hk2 hcb1
          (Or.inl rfl) (by omega) rfl (ih'.table_zero c1) (ih'.table_pos c1)
        change _ ∧ (∀ d, d ≠ c1 → res2.2 d = res1.2 d) ∧ _ at hstep1
        obtain ⟨hres2_c1, hres2_other, hres2_set⟩ := hstep1
        have hR2_c2 : res2.2 c2 = res1.2 c2 := hres2_other c2 hc12.symm
        set res3 := plcUpdate nsvArr psv1Arr k c2 (B.length - sa[k]!) res2.1 res2.2
        have hstep2 := plcUpdate_preserves (S := res2.1) hL_len hL0 hnsv hpsv1 hk1 hk2 hcb2
          (Or.inr rfl) hk2 rfl
          (fun h0 => hR2_c2.trans (ih'.table_zero c2 h0))
          (fun m hm => by rw [hR2_c2]; exact ih'.table_pos c2 m hm)
        change _ ∧ (∀ d, d ≠ c2 → res3.2 d = res2.2 d) ∧ _ at hstep2
        obtain ⟨hres3_c2, hres3_other, hres3_set⟩ := hstep2
        have hcnt1 := (countCRunBreaksBefore_succ_of_mem B c1 k hcb1).1
        have hcnt2 := (countCRunBreaksBefore_succ_of_mem B c2 k hcb2).1
        refine ⟨?_, ?_, ?_⟩
        · intro c h0
          have hne1 : c ≠ c1 := by intro h; subst h; omega
          have hne2 : c ≠ c2 := by intro h; subst h; omega
          have hnot_cb : ¬IsCRunBreak B c k := by
            rintro ⟨_, _, _, hc | hc⟩
            · exact hne1 hc.symm
            · exact hne2 hc.symm
          have hcnt_eq := countCRunBreaksBefore_succ_of_not B c k hnot_cb
          rw [hres3_other c hne2, hres2_other c hne1]
          exact ih'.table_zero c (hcnt_eq ▸ h0)
        · intro c m hm
          by_cases hc2 : c = c2
          · subst hc2
            have hm_eq : m = countCRunBreaksBefore B c2 k := by omega
            subst hm_eq
            exact hres3_c2
          · by_cases hc1 : c = c1
            · subst hc1
              have hm_eq : m = countCRunBreaksBefore B c1 k := by omega
              subst hm_eq
              rw [hres3_other c1 hc2]
              exact hres2_c1
            · have hnot_cb : ¬IsCRunBreak B c k := by
                rintro ⟨_, _, _, hc | hc⟩
                · exact hc1 hc.symm
                · exact hc2 hc.symm
              have hcnt_eq := countCRunBreaksBefore_succ_of_not B c k hnot_cb
              rw [hres3_other c hc2, hres2_other c hc1]
              exact ih'.table_pos c m (hcnt_eq ▸ hm)
        · intro x
          rw [hres3_set x, hres2_set x, ih'.set_spec x]
          constructor
          · rintro ((⟨c, h, hh, hlc, rfl⟩ | ⟨m', hm', hm'_lt, hlc, rfl⟩) |
              ⟨m', hm', hm'_lt, hlc, rfl⟩)
            · have hle : countCRunBreaksBefore B c k ≤ countCRunBreaksBefore B c (k + 1) := by
                by_cases hcb : IsCRunBreak B c k
                · have := (countCRunBreaksBefore_succ_of_mem B c k hcb).1; omega
                · have := countCRunBreaksBefore_succ_of_not B c k hcb; omega
              exact ⟨c, h, lt_of_lt_of_le hh hle, hlc, rfl⟩
            · exact ⟨c1, m', by omega, hlc, rfl⟩
            · exact ⟨c2, m', by omega, hlc, rfl⟩
          · rintro ⟨c, h, hh, hlc, rfl⟩
            by_cases hc2 : c = c2
            · subst hc2
              rcases eq_or_lt_of_le (show h + 1 ≤ countCRunBreaksBefore B c2 k by omega) with
                heq | hlt
              · exact Or.inr ⟨h, heq.symm, lt_of_lt_of_le (by omega)
                  (countCRunBreaksBefore_le B c2 k), hlc, rfl⟩
              · exact Or.inl (Or.inl ⟨c2, h, hlt, hlc, rfl⟩)
            · by_cases hc1 : c = c1
              · subst hc1
                rcases eq_or_lt_of_le (show h + 1 ≤ countCRunBreaksBefore B c1 k by omega) with
                  heq | hlt
                · exact Or.inl (Or.inr ⟨h, heq.symm, lt_of_lt_of_le (by omega)
                    (countCRunBreaksBefore_le B c1 k), hlc, rfl⟩)
                · exact Or.inl (Or.inl ⟨c1, h, hlt, hlc, rfl⟩)
              · have hnot_cb : ¬IsCRunBreak B c k := by
                  rintro ⟨_, _, _, hc | hc⟩
                  · exact hc1 hc.symm
                  · exact hc2 hc.symm
                have hcnt_eq := countCRunBreaksBefore_succ_of_not B c k hnot_cb
                exact Or.inl (Or.inl ⟨c, h, hcnt_eq ▸ hh, hlc, rfl⟩)
      · have hnot_all : ∀ c : α, ¬IsCRunBreak B c k := fun c ⟨_, _, hne, _⟩ =>
          hbrk (Ne.symm hne)
        have hcnt_all : ∀ c : α, countCRunBreaksBefore B c (k + 1) =
            countCRunBreaksBefore B c k := fun c =>
          countCRunBreaksBefore_succ_of_not B c k (hnot_all c)
        refine ⟨fun c h0 => ih'.table_zero c (hcnt_all c ▸ h0),
          fun c m hm => ih'.table_pos c m (hcnt_all c ▸ hm),
          fun x => by simpa only [hcnt_all] using ih'.set_spec x⟩
    · simp only [hk1, ↓reduceDIte]
      have hnot_all : ∀ c : α, ¬IsCRunBreak B c k := fun c ⟨h1, _, _⟩ => hk1 h1
      have hcnt_all : ∀ c : α, countCRunBreaksBefore B c (k + 1) =
          countCRunBreaksBefore B c k := fun c =>
        countCRunBreaksBefore_succ_of_not B c k (hnot_all c)
      refine ⟨fun c h0 => ih'.table_zero c (hcnt_all c ▸ h0),
        fun c m hm => ih'.table_pos c m (hcnt_all c ▸ hm),
        fun x => by simpa only [hcnt_all] using ih'.set_spec x⟩

private theorem mem_bwtR_iff_mem {α : Type*} [LinearOrder α] {T : List α}
    (hT : SentinelTerminated T) (c : α) : c ∈ bwtR T ↔ c ∈ T := by
  constructor
  · intro hc
    obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem hc
    rw [length_bwtR] at hr
    rw [getElem_bwtR_eq_getElem_textPos hT hr]
    exact List.getElem_mem _
  · intro hc
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
    let r := bwtPos T (i + 1)
    have hr : r < T.length := bwtPos_lt T (by omega) (by omega)
    have htp : textPos T r = i + 1 := textPos_bwtPos T (by omega) (by omega)
    have hbwt := getElem_bwtR_eq_getElem_textPos hT hr
    have hget : (bwtR T)[r]'(by rwa [length_bwtR]) = T[i]'hi := by
      simpa [htp] using hbwt
    exact hget ▸ List.getElem_mem (by rwa [length_bwtR])

private theorem cRunBreaks_nonempty_of_mem {α : Type*} [LinearOrder α] {T : List α}
    (hT : SentinelTerminated T) (hlen : 2 ≤ T.length) {c : α} (hc : c ∈ T) :
    0 < (cRunBreaks (bwtR T) c).length := by
  have hc_bwt : c ∈ bwtR T := (mem_bwtR_iff_mem hT c).mpr hc
  obtain ⟨p, hp, hpc⟩ := List.getElem_of_mem hc_bwt
  -- Since `|T| ≥ 2` and `T` is sentinel-terminated, `bwtR T` has at least two distinct symbols.
  have htwo : ∃ d ∈ bwtR T, d ≠ c := by
    have h0_mem : T[0]'(by omega) ∈ bwtR T :=
      (mem_bwtR_iff_mem hT _).mpr (List.getElem_mem (by omega))
    have hlast_mem : T[T.length - 1]'(by omega) ∈ bwtR T :=
      (mem_bwtR_iff_mem hT _).mpr (List.getElem_mem (by omega))
    have hne : T[0]'(by omega) ≠ T[T.length - 1]'(by omega) :=
      ne_of_gt (hT.sentinel_lt 0 (by omega))
    by_cases h0c : T[0]'(by omega) = c
    · exact ⟨T[T.length - 1]'(by omega), hlast_mem, fun h => hne (h0c.trans h.symm)⟩
    · exact ⟨T[0]'(by omega), h0_mem, h0c⟩
  obtain ⟨d, hd_bwt, hdc⟩ := htwo
  obtain ⟨q, hq, hqd⟩ := List.getElem_of_mem hd_bwt
  -- Walk between `p` and `q` to locate a `c`-run break.
  have hwalk : ∀ a b (ha : a < (bwtR T).length) (hb : b < (bwtR T).length),
      (bwtR T)[a]'ha = c → (bwtR T)[b]'hb ≠ c → ∃ i, IsCRunBreak (bwtR T) c i := by
    intro a b ha hb hac hbc
    have aux_r : ∀ n x (hx : x < (bwtR T).length) (hxn : x + n < (bwtR T).length),
        (bwtR T)[x]'hx = c → (bwtR T)[x + n]'hxn ≠ c → ∃ i, IsCRunBreak (bwtR T) c i := by
      intro n
      induction n with
      | zero => intro x _ _ h1 h2; exact absurd h1 h2
      | succ n ih =>
        intro x hx hxn h1 h2
        by_cases hnext : (bwtR T)[x + 1]'(by omega) = c
        · exact ih (x + 1) (by omega) (by omega) hnext
            (by simpa [show x + 1 + n = x + (n + 1) by omega] using h2)
        · exact ⟨x + 1, by omega, by omega, by simpa [h1] using Ne.symm hnext,
            Or.inl (by simpa using h1)⟩
    have aux_l : ∀ n x (hx : x < (bwtR T).length) (hxn : x + n < (bwtR T).length),
        (bwtR T)[x]'hx ≠ c → (bwtR T)[x + n]'hxn = c → ∃ i, IsCRunBreak (bwtR T) c i := by
      intro n
      induction n with
      | zero => intro x _ _ h1 h2; exact absurd h2 h1
      | succ n ih =>
        intro x hx hxn h1 h2
        by_cases hnext : (bwtR T)[x + 1]'(by omega) = c
        · exact ⟨x + 1, by omega, by omega, by simpa [hnext] using h1, Or.inr hnext⟩
        · exact ih (x + 1) (by omega) (by omega) hnext
            (by simpa [show x + 1 + n = x + (n + 1) by omega] using h2)
    rcases lt_trichotomy a b with hab | rfl | hba
    · exact aux_r (b - a) a ha (by omega) hac (by simpa [Nat.add_sub_of_le hab.le] using hbc)
    · exact absurd hac hbc
    · exact aux_l (a - b) b hb (by omega) hbc (by simpa [Nat.add_sub_of_le hba.le] using hac)
  obtain ⟨i, hi⟩ := hwalk p q hp hq hpc (hqd.symm ▸ hdc)
  have hmem : i ∈ cRunBreaks (bwtR T) c := (mem_cRunBreaks_iff (bwtR T) c i).mpr hi
  exact List.length_pos_iff.mpr (List.ne_nil_of_mem hmem)

/-! ## Lemma 1 (`main.tex:265-273`): Correctness, Time, and Space of Algorithm 1 -/

/-- For any sentinel-terminated text `T` of length `|T| ≥ 2` over its effective alphabet
(`∀ c : α, c ∈ T`), Algorithm 1 (`plcAlgorithm T`) outputs `lastCandidateSet T`. -/
theorem plcAlgorithm_eq_lastCandidateSet {α : Type*} [LinearOrder α] [Fintype α] {T : List α}
    (hT : SentinelTerminated T) (hlen : 2 ≤ T.length) (heff : ∀ c : α, c ∈ T) :
    plcAlgorithm T = lastCandidateSet T := by
  unfold plcAlgorithm plcFinalize
  set B := bwtR T
  set L := lcpR T
  set sa := saR T
  set psv1Arr := (computeBoxLeftArray L).1
  set nsvArr := (computeNSVArray L).1
  have hL_len : L.length = B.length := by simp [L, B]
  have hL0 : ∀ h : 0 < L.length, L[0]'h = 0 := fun h => getElem_lcpArray_zero (revText T) sa h
  have hpsv_spec := computeBoxLeftArray_spec L
  have hnsv_spec := computeNSVArray_spec L
  have hpsv1 : ∀ j < B.length, psv1Arr[j]! = boxLeft L j := fun j hj =>
    hpsv_spec.2.1 j (hL_len.symm ▸ hj)
  have hnsv : ∀ j < B.length, nsvArr[j]! = nsv L j := fun j hj =>
    hnsv_spec.2.1 j (hL_len.symm ▸ hj)
  have hinv := plcScanLoop_inv (sa := sa) hL_len hL0 hnsv hpsv1 (k := B.length) le_rfl
  set res := plcScanLoop B sa nsvArr psv1Arr B.length ∅ (fun _ => PLCEntry.init)
  change PLCScanInv B L sa B.length res.1 res.2 at hinv
  ext x
  rw [mem_lastCandidateSet_iff]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  rw [hinv.set_spec x]
  constructor
  · rintro (⟨c, h, hh, hlc, rfl⟩ | ⟨c, hcand, rfl⟩)
    · rw [countCRunBreaksBefore_length] at hh
      have hh' : h < (cRunBreaks B c).length := Nat.lt_of_succ_lt hh
      refine ⟨c, (mem_bwtR_iff_mem hT c).mpr (heff c), h, hh', hlc, ?_⟩
      rw [textPos_eq_sub, getElem!_pos (cRunBreaks (bwtR T) c) h hh']
      simp only [B, length_bwtR, sa]
    · have hpos : 0 < (cRunBreaks B c).length := cRunBreaks_nonempty_of_mem hT hlen (heff c)
      set m := (cRunBreaks B c).length - 1
      have hcnt : countCRunBreaksBefore B c B.length = m + 1 := by
        rw [countCRunBreaksBefore_length]; omega
      obtain ⟨hm_lt, hRc⟩ := hinv.table_pos c m hcnt
      rw [hRc] at hcand ⊢
      have hlc : IsLastCCandidate L (cRunBreaks B c) m :=
        (isLastCCandidate_iff L (cRunBreaks B c) m).mpr ⟨hm_lt, hcand, fun hnext => by omega⟩
      refine ⟨c, (mem_bwtR_iff_mem hT c).mpr (heff c), m, hm_lt, hlc, ?_⟩
      rw [textPos_eq_sub, getElem!_pos (cRunBreaks (bwtR T) c) m hm_lt]
      simp only [B, length_bwtR, sa]
  · rintro ⟨c, _, h, hh, hlc, rfl⟩
    by_cases hnext : h + 1 < (cRunBreaks B c).length
    · left
      refine ⟨c, h, (countCRunBreaksBefore_length B c).symm ▸ hnext, hlc, ?_⟩
      rw [textPos_eq_sub, getElem!_pos (cRunBreaks (bwtR T) c) h hh]
      simp only [B, length_bwtR, sa]
    · right
      have hhB : h < (cRunBreaks B c).length := hh
      have hm_eq : countCRunBreaksBefore B c B.length = h + 1 := by
        rw [countCRunBreaksBefore_length]; omega
      obtain ⟨hh', hRc⟩ := hinv.table_pos c h hm_eq
      refine ⟨c, ?_, ?_⟩
      · rw [hRc]
        exact ((isLastCCandidate_iff L (cRunBreaks B c) h).mp hlc).2.1
      · rw [hRc, textPos_eq_sub, getElem!_pos (cRunBreaks (bwtR T) c) h hh]
        simp only [B, length_bwtR, sa]

/-- **Lemma 1 (Correctness)** (`main.tex:265-267`): for every sentinel-terminated text `T` of
length `|T| ≥ 2` over its effective alphabet (`∀ c : α, c ∈ T`), Algorithm 1 (`plcAlgorithm T`)
computes a suffixient set of smallest cardinality. -/
theorem plcAlgorithm_isSmallestSuffixientSet {α : Type*} [LinearOrder α] [Fintype α] {T : List α}
    (hT : SentinelTerminated T) (hlen : 2 ≤ T.length) (heff : ∀ c : α, c ∈ T) :
    IsSmallestSuffixientSet T (plcAlgorithm T) := by
  rw [plcAlgorithm_eq_lastCandidateSet hT hlen heff]
  exact lastCandidateSet_isSmallestSuffixientSet hT hlen

/-- For any text `T` of length `|T| ≥ 2` over any finite alphabet `α`, guarded Algorithm 1
(`plcAlgorithmGuarded T`) equals `lastCandidateSet T` (without requiring alphabet surjectivity). -/
theorem plcAlgorithmGuarded_eq_lastCandidateSet {α : Type*} [LinearOrder α] [Fintype α]
    {T : List α} (hlen : 2 ≤ T.length) :
    plcAlgorithmGuarded T = lastCandidateSet T := by
  unfold plcAlgorithmGuarded plcFinalizeGuarded
  have hne1 : T.length ≠ 1 := by omega
  simp only [hne1, ↓reduceIte]
  set B := bwtR T
  set L := lcpR T
  set sa := saR T
  set psv1Arr := (computeBoxLeftArray L).1
  set nsvArr := (computeNSVArray L).1
  have hL_len : L.length = B.length := by simp [L, B]
  have hL0 : ∀ h : 0 < L.length, L[0]'h = 0 := fun h => getElem_lcpArray_zero (revText T) sa h
  have hpsv_spec := computeBoxLeftArray_spec L
  have hnsv_spec := computeNSVArray_spec L
  have hpsv1 : ∀ j < B.length, psv1Arr[j]! = boxLeft L j := fun j hj =>
    hpsv_spec.2.1 j (hL_len.symm ▸ hj)
  have hnsv : ∀ j < B.length, nsvArr[j]! = nsv L j := fun j hj =>
    hnsv_spec.2.1 j (hL_len.symm ▸ hj)
  have hinv := plcScanLoop_inv (sa := sa) hL_len hL0 hnsv hpsv1 (k := B.length) le_rfl
  set res := plcScanLoop B sa nsvArr psv1Arr B.length ∅ (fun _ => PLCEntry.init)
  change PLCScanInv B L sa B.length res.1 res.2 at hinv
  ext x
  rw [mem_lastCandidateSet_iff]
  simp only [Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
    Bool.and_eq_true, decide_eq_true_eq]
  rw [hinv.set_spec x]
  constructor
  · rintro (⟨c, h, hh, hlc, rfl⟩ | ⟨c, ⟨hcand, hnz⟩, rfl⟩)
    · rw [countCRunBreaksBefore_length] at hh
      have hh' : h < (cRunBreaks B c).length := Nat.lt_of_succ_lt hh
      have hi_cb := (mem_cRunBreaks_iff B c _).mp (List.getElem_mem hh')
      obtain ⟨_, hi'_lt, hi'_eq⟩ := cRunBreakWitness_spec hi_cb
      refine ⟨c, hi'_eq ▸ List.getElem_mem hi'_lt, h, hh', hlc, ?_⟩
      rw [textPos_eq_sub, getElem!_pos (cRunBreaks (bwtR T) c) h hh']
      simp only [B, length_bwtR, sa]
    · rcases Nat.eq_zero_or_pos (countCRunBreaksBefore B c B.length) with h0 | hpos
      · have hRc := hinv.table_zero c h0
        rw [hRc] at hnz
        exact absurd rfl hnz
      · set m := countCRunBreaksBefore B c B.length - 1
        have hcnt : countCRunBreaksBefore B c B.length = m + 1 := by omega
        obtain ⟨hm_lt, hRc⟩ := hinv.table_pos c m hcnt
        rw [hRc] at hcand ⊢
        have hlen_bs : (cRunBreaks B c).length = m + 1 := by
          rwa [countCRunBreaksBefore_length] at hcnt
        have hlc : IsLastCCandidate L (cRunBreaks B c) m :=
          (isLastCCandidate_iff L (cRunBreaks B c) m).mpr ⟨hm_lt, hcand, fun hnext => by omega⟩
        have hi_cb := (mem_cRunBreaks_iff B c _).mp (List.getElem_mem hm_lt)
        obtain ⟨_, hi'_lt, hi'_eq⟩ := cRunBreakWitness_spec hi_cb
        refine ⟨c, hi'_eq ▸ List.getElem_mem hi'_lt, m, hm_lt, hlc, ?_⟩
        rw [textPos_eq_sub, getElem!_pos (cRunBreaks (bwtR T) c) m hm_lt]
        simp only [B, length_bwtR, sa]
  · rintro ⟨c, hc_bwt, h, hh, hlc, rfl⟩
    by_cases hnext : h + 1 < (cRunBreaks B c).length
    · left
      refine ⟨c, h, (countCRunBreaksBefore_length B c).symm ▸ hnext, hlc, ?_⟩
      rw [textPos_eq_sub, getElem!_pos (cRunBreaks (bwtR T) c) h hh]
      simp only [B, length_bwtR, sa]
    · right
      have hhB : h < (cRunBreaks B c).length := hh
      have hm_eq : countCRunBreaksBefore B c B.length = h + 1 := by
        rw [countCRunBreaksBefore_length]; omega
      obtain ⟨hh', hRc⟩ := hinv.table_pos c h hm_eq
      have hi_cb := (mem_cRunBreaks_iff B c _).mp (List.getElem_mem hhB)
      obtain ⟨_, hi'_lt, _⟩ := cRunBreakWitness_spec hi_cb
      have htp_pos : 1 ≤ textPos T (cRunBreakWitness B c ((cRunBreaks B c)[h]'hhB)) :=
        (textPos_bounds T (by simpa only [B, length_bwtR] using hi'_lt)).1
      refine ⟨c, ⟨?_, ?_⟩, ?_⟩
      · rw [hRc]
        exact ((isLastCCandidate_iff L (cRunBreaks B c) h).mp hlc).2.1
      · rw [hRc]
        change B.length - sa[cRunBreakWitness B c ((cRunBreaks B c)[h]'hhB)]! ≠ 0
        rw [show B.length - sa[cRunBreakWitness B c ((cRunBreaks B c)[h]'hhB)]! =
            textPos T (cRunBreakWitness B c ((cRunBreaks B c)[h]'hhB)) from by
          rw [textPos_eq_sub]; simp only [B, length_bwtR, sa]]
        omega
      · rw [hRc, textPos_eq_sub, getElem!_pos (cRunBreaks (bwtR T) c) h hh]
        simp only [B, length_bwtR, sa]

/-- Guarded Algorithm 1 (`plcAlgorithmGuarded T`) computes a smallest suffixient set for EVERY
sentinel-terminated text `T` over ANY finite alphabet `α` (without requiring `|T| ≥ 2` or alphabet
surjectivity). -/
theorem plcAlgorithmGuarded_isSmallestSuffixientSet {α : Type*} [LinearOrder α] [Fintype α]
    {T : List α} (hT : SentinelTerminated T) :
    IsSmallestSuffixientSet T (plcAlgorithmGuarded T) := by
  have hpos : 0 < T.length := List.length_pos_iff.mpr hT.nonempty
  rcases eq_or_lt_of_le (show 1 ≤ T.length by omega) with hlen1 | hlen2
  · -- Singleton case `|T| = 1`: `{1}` is the unique smallest suffixient set.
    have hguard : plcAlgorithmGuarded T = {1} := by
      simp [plcAlgorithmGuarded, plcFinalizeGuarded, hlen1.symm]
    rw [hguard]
    refine ⟨⟨fun x hx => by simp only [Finset.mem_singleton] at hx; omega, ?_⟩, ?_⟩
    · intro u c _ huc
      obtain ⟨p, s, hp⟩ := huc
      have hlen := congrArg List.length hp
      simp only [List.length_append, List.length_singleton] at hlen
      have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hu0 : u = [] := List.eq_nil_of_length_eq_zero (by omega)
      have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
      subst hp0; subst hu0; subst hs0
      simp only [List.nil_append, List.append_nil] at hp
      exact ⟨1, Finset.mem_singleton_self 1, by
        rw [← hp, List.take_of_length_le (by simp)]
        exact List.suffix_rfl⟩
    · intro S' hS'
      obtain ⟨x, hxS', _⟩ := hS'.2 [] (T[0]'(by omega)) (isRightMaximal_nil T) (by
        obtain ⟨a, tl, hTa⟩ := List.exists_cons_of_ne_nil hT.nonempty
        have htl : tl = [] := List.eq_nil_of_length_eq_zero (by
          have := congrArg List.length hTa; simp at this; omega)
        subst htl
        exact ⟨[], [], by simp [hTa]⟩)
      have hne : S'.Nonempty := ⟨x, hxS'⟩
      simpa using Finset.Nonempty.card_pos hne
  · -- General case `|T| ≥ 2`: `plcAlgorithmGuarded T = lastCandidateSet T`.
    have hge2 : 2 ≤ T.length := by omega
    rw [plcAlgorithmGuarded_eq_lastCandidateSet hge2]
    exact lastCandidateSet_isSmallestSuffixientSet hT hge2

/-- `plcRun` computes the exact same output as `plcAlgorithm`. -/
theorem plcRun_output_eq {α : Type*} [LinearOrder α] [Fintype α] (T : List α) :
    (plcRun T).output = plcAlgorithm T := rfl

/-- **Lemma 1 (Linear Time & Space)** (`main.tex:265-273`): `plcRun T` executes in at most
`5 * |T| + |Σ|` elementary operations and uses at most `5 * |T| + |Σ| + |S|` memory cells. When
`Σ` is the effective alphabet of `T` (`|Σ| ≤ |T|`, implied by `∀ c : α, c ∈ T`) and `|T| ≥ 2`,
both are bounded by `O(|T|)` (specifically `≤ 6 * |T|` operations and `≤ 7 * |T|` cells). -/
theorem plcRun_time_and_space_bounds {α : Type*} [LinearOrder α] [Fintype α] {T : List α}
    (hT : SentinelTerminated T) (hlen : 2 ≤ T.length) (heff : ∀ c : α, c ∈ T) :
    (plcRun T).totalOps ≤ 5 * T.length + Fintype.card α ∧
      (plcRun T).totalOps ≤ 6 * T.length ∧
      (plcRun T).totalSpace ≤ 7 * T.length := by
  have hcard_le : Fintype.card α ≤ T.length := by
    have hsub : (Finset.univ : Finset α) ⊆ T.toFinset := fun c _ => List.mem_toFinset.mpr (heff c)
    exact le_trans (Finset.card_le_card hsub) (List.toFinset_card_le T)
  have hpsv := (computeBoxLeftArray_spec (lcpR T))
  have hnsv := (computeNSVArray_spec (lcpR T))
  have hout_sub : (plcRun T).output ⊆ Finset.Icc 1 T.length := fun x hx => by
    rw [plcRun_output_eq] at hx
    exact Finset.mem_Icc.mpr ((plcAlgorithm_isSmallestSuffixientSet hT hlen heff).1.1 x hx)
  have hout_card : (plcRun T).output.card ≤ T.length := by
    have := Finset.card_le_card hout_sub
    simpa only [Nat.card_Icc, Nat.add_sub_cancel] using this
  have hpsv_sz : (computeBoxLeftArray (lcpR T)).1.size = T.length := by
    rw [hpsv.1, length_lcpR]
  have hnsv_sz : (computeNSVArray (lcpR T)).1.size = T.length := by
    rw [hnsv.1, length_lcpR]
  have hpsv_pops : (plcRun T).psvPops ≤ T.length := by
    change (computeBoxLeftArray (lcpR T)).2 ≤ T.length
    simpa only [length_lcpR] using hpsv.2.2
  have hnsv_pops : (plcRun T).nsvPops ≤ T.length := by
    change (computeNSVArray (lcpR T)).2 ≤ T.length
    simpa only [length_lcpR] using hnsv.2.2
  have hscan : (plcRun T).scanSteps = 3 * T.length := by
    change 3 * (bwtR T).length = 3 * T.length
    rw [length_bwtR]
  have hfin : (plcRun T).finalSteps = Fintype.card α := rfl
  have harr : (plcRun T).arrayCells = 5 * T.length := by
    change (bwtR T).length + (lcpR T).length + (saR T).length +
      (computeBoxLeftArray (lcpR T)).1.size + (computeNSVArray (lcpR T)).1.size = 5 * T.length
    rw [length_bwtR, length_lcpR, length_saR, hpsv_sz, hnsv_sz]
    omega
  have htab : (plcRun T).tableEntries = Fintype.card α := rfl
  simp only [PLCTrace.totalOps, PLCTrace.totalSpace]
  omega

/-! ## Case 1 Sharpness Counterexamples (unused alphabet symbol and singleton text) -/

/-- Counterexample showing that literal Algorithm 1 (`alg:plain-lc-algo`, `main.tex:242,258-261`)
requires `Σ` to be the effective alphabet of `T`: on the sentinel-terminated string
`T = [1, 1, 0]` (`"aa$"` of length `3`) over `Σ = Fin 3 = {$, a, b}` (where `2 = b` is unused),
`plcAlgorithm T` spuriously includes `0 ∉ [1, 3]` and fails `IsSuffixientSet`. -/
theorem plcAlgorithm_counterexample_unused_symbol :
    let T : List (Fin 3) := [1, 1, 0]
    SentinelTerminated T ∧ 2 ≤ T.length ∧ 0 ∈ plcAlgorithm T ∧
      ¬IsSuffixientSet T (plcAlgorithm T) := by
  have hT : SentinelTerminated ([1, 1, 0] : List (Fin 3)) :=
    ⟨by decide, fun i hi => by
      rcases i with _ | _ | n
      · exact (by decide : (0 : Fin 3) < 1)
      · exact (by decide : (0 : Fin 3) < 1)
      · simp at hi; omega⟩
  have h0 : 0 ∈ plcAlgorithm ([1, 1, 0] : List (Fin 3)) := by
    have hmem : (2 : Fin 3) ∉ ([1, 1, 0] : List (Fin 3)) := by decide
    have hnot_bwt : (2 : Fin 3) ∉ bwtR ([1, 1, 0] : List (Fin 3)) := fun h =>
      hmem ((mem_bwtR_iff_mem hT 2).mp h)
    have hzero_cb : countCRunBreaksBefore (bwtR ([1, 1, 0] : List (Fin 3))) (2 : Fin 3)
        (bwtR ([1, 1, 0] : List (Fin 3))).length = 0 := by
      rw [countCRunBreaksBefore_length]
      have hnil : cRunBreaks (bwtR ([1, 1, 0] : List (Fin 3))) (2 : Fin 3) = [] := by
        rw [List.eq_nil_iff_forall_not_mem]
        intro i hi
        have hcb := (mem_cRunBreaks_iff _ _ _).mp hi
        obtain ⟨_, hi'_lt, hi'_eq⟩ := cRunBreakWitness_spec hcb
        exact hnot_bwt (hi'_eq ▸ List.getElem_mem hi'_lt)
      rw [hnil]; rfl
    have hL_len : (lcpR ([1, 1, 0] : List (Fin 3))).length =
        (bwtR ([1, 1, 0] : List (Fin 3))).length := by simp
    have hL0 : ∀ h : 0 < (lcpR ([1, 1, 0] : List (Fin 3))).length,
        (lcpR ([1, 1, 0] : List (Fin 3)))[0]'h = 0 := fun h =>
      getElem_lcpArray_zero _ _ h
    have hpsv_spec := computeBoxLeftArray_spec (lcpR ([1, 1, 0] : List (Fin 3)))
    have hnsv_spec := computeNSVArray_spec (lcpR ([1, 1, 0] : List (Fin 3)))
    have hinv := plcScanLoop_inv (sa := saR ([1, 1, 0] : List (Fin 3))) hL_len hL0
      (fun j hj => hnsv_spec.2.1 j (hL_len.symm ▸ hj))
      (fun j hj => hpsv_spec.2.1 j (hL_len.symm ▸ hj))
      (k := (bwtR ([1, 1, 0] : List (Fin 3))).length) le_rfl
    have hR2 := hinv.table_zero (2 : Fin 3) hzero_cb
    unfold plcAlgorithm plcFinalize
    dsimp only
    apply Finset.mem_union_right
    refine Finset.mem_image.mpr ⟨(2 : Fin 3), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact (congrArg PLCEntry.candidate hR2).trans rfl
    · exact (congrArg PLCEntry.textPos hR2).trans rfl
  refine ⟨hT, by decide, h0, fun hSuf => ?_⟩
  have := (hSuf.1 0 h0).1
  omega

/-- Counterexample showing that literal Algorithm 1 (`alg:plain-lc-algo`, `main.tex:242,258-261`)
also requires `|T| ≥ 2` even when `Σ` is the effective alphabet: on `T = [0]` (`"$"`, `|T| = 1`)
over `Σ = Fin 1`, `plcAlgorithm T = {0}`, which is not a suffixient set for `T`. -/
theorem plcAlgorithm_counterexample_singleton :
    let T : List (Fin 1) := [0]
    SentinelTerminated T ∧ (∀ c : Fin 1, c ∈ T) ∧
      plcAlgorithm T = {0} ∧ ¬IsSuffixientSet T (plcAlgorithm T) := by
  have hlen : (bwtR ([0] : List (Fin 1))).length = 1 := by simp
  have hplc : plcAlgorithm ([0] : List (Fin 1)) = {0} := by
    unfold plcAlgorithm plcFinalize
    dsimp only
    rw [hlen]
    simp [plcScanLoop, PLCEntry.init]
  refine ⟨⟨by decide, fun i hi => by simp at hi⟩,
    fun c => by
      cases c with
      | mk v hv =>
        have hv0 : v = 0 := by omega
        subst hv0
        exact List.mem_singleton_self _,
    hplc, ?_⟩
  intro hSuf
  have h0 : 0 ∈ plcAlgorithm ([0] : List (Fin 1)) := hplc ▸ Finset.mem_singleton_self 0
  have := (hSuf.1 0 h0).1
  omega

end Papers.arxiv_2606_31034
