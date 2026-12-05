module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajiv Raman, Siddhartha Sarkar, Jatin
   Yadav, "Hitting Axis-Parallel Segments with Weighted Points", arXiv:2605.14499,
   https://arxiv.org/abs/2605.14499. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_14499.APXHardnessDefs
import CslibFrontier.Computability.Machines.Turing.MultiTape.Encodings.Length
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Basic
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.List
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Membership
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith

/-!
# APX-Hardness of Discrete 3-Slope Line Cover (Appendix D)

This module formalizes Appendix D (Definition of L-reduction and Theorem `thm:threeline`) of
Raman, Sarkar, and Yadav, *"Hitting Axis-Parallel Segments with Weighted Points"*
(arXiv:2605.14499), together with unconditional non-degenerate joint non-vacuity witnesses for
the paper's geometric and combinatorial instance structures.

We recall `Cslib.Complexity.LReduction` directly and construct an explicit polynomial-time
L-reduction (`optimumFactor = 1`, `errorFactor = 1`) from `Special-3SC` (defined on a cubic graph
`G = (V, E)` with four vertex elements `w_t, x_t, y_t, z_t` per vertex, one element `a_r` per
edge, and five sets `{w_t, a_i}, {w_t, x_t}, {x_t, y_t, a_j}, {y_t, z_t}, {z_t, a_k}` per vertex
incident to `e_i, e_j, e_k` with `i < j < k`) to `Discrete 3-Slope Line Cover` (minimum hitting
set for lines belonging to three parallel slope families `s ∈ {1, 2, 3}` with a finite candidate
point set `P`).

In the dual plane, placing the edge points `a_r = (1, 2r)` on `L_3 : x = 1`, the vertex points
`x_t = (2, (t + 1) P_2 + j_t)` and `z_t = (2, (t + 1) P_2 + 3 P_1)` on `L_2 : x = 2`, and
`y_t = (3, 2(t + 1) P_2)` and `w_t = (3, 2(t + 1) P_2 + 2 P_1)` on `L_1 : x = 3` (with
`N = |V| + |E| + 1`, `P_1 = 20 N`, `P_2 = 400 N`) makes all `5 |V|` candidate dual lines pass
through exact positive natural-number coordinates `(a, b)` under point-line duality
`p = (p_x, p_y) ↔ p* : b = p_x * a - p_y`, with exact incidence equivalence and pairwise distinct
primal candidate points. Consequently `OPT_3SLC = OPT_SC` and solution cardinalities match
identically, giving an L-reduction with `α = 1`, `β = 1`.

## Main definitions

* `Papers.arxiv_2605_14499.LReductionDef`: 1:1 recall of `Cslib.Complexity.LReduction`.
* `Papers.arxiv_2605_14499.special3SCProblem`: `Special-3SC` as a Cslib `NPOptimizationProblem`.
* `Papers.arxiv_2605_14499.discrete3SlopeLineCoverProblem`: `Discrete 3-Slope Line Cover` as a
  Cslib `NPOptimizationProblem`.
* `Papers.arxiv_2605_14499.special3SC_to_3SLC_lReduction`: explicit polynomial-time L-reduction
  with `optimumFactor = 1` and `errorFactor = 1`.

## Main results

* `Papers.arxiv_2605_14499.discrete3SlopeLineCover_ptas_implies_special3SC_ptas`: Theorem
  `thm:threeline` (a PTAS for Discrete 3-Slope Line Cover implies a PTAS for `Special-3SC`).
-/

public section

namespace Papers.arxiv_2605_14499

open Cslib.Complexity Turing.MultiTapeTM

/-! ### Definition of L-reduction (Appendix D, `main.tex:1378-1384`) -/

/-- 1:1 recall of the `L`-reduction definition (Appendix D) from `Cslib.Complexity.LReduction`. -/
public abbrev LReductionDef := @Cslib.Complexity.LReduction

/-! ### `Special-3SC` problem definition -/

/-- Edge-incidence triple `(i, (j, k))` of a vertex in a cubic graph (`i < j < k`). -/
public abbrev EdgeTriple : Type := ℕ × (ℕ × ℕ)

/-- Standard binary encoding of an edge-incidence triple. -/
public abbrev encEdgeTriple : EdgeTriple ↪ List Bool :=
  encPair encNat (encPair encNat encNat)

/-- Raw data `(m, verts)` for a `Special-3SC` instance derived from a cubic graph with `m` edges
`0, ..., m - 1` and vertex incidence list `verts`. -/
public abbrev Special3SCRaw : Type := ℕ × List EdgeTriple

/-- Standard binary encoding of raw `Special-3SC` data. -/
public abbrev encSpecial3SCRaw : Special3SCRaw ↪ List Bool :=
  encPair encNat (encList encEdgeTriple)

/-- A set identifier `(t, slot)` in `Special-3SC` (`t < |V|`, `slot ∈ {0, 1, 2, 3, 4}`),
corresponding to `{w_t, a_i}`, `{w_t, x_t}`, `{x_t, y_t, a_j}`, `{y_t, z_t}`, `{z_t, a_k}`. -/
public abbrev Special3SCSetId : Type := ℕ × ℕ

/-- Standard binary encoding of a `Special-3SC` set identifier. -/
public abbrev encSpecial3SCSetId : Special3SCSetId ↪ List Bool :=
  encPair encNat encNat

/-- Validity predicate for `Special-3SC`: every vertex has three strictly ordered incident edges
`< m`, and every edge `r < m` is incident to exactly two vertices. -/
@[expose] def ValidSpecial3SC (raw : Special3SCRaw) : Prop :=
  (∀ tri ∈ raw.2, tri.1 < tri.2.1 ∧ tri.2.1 < tri.2.2 ∧ tri.2.2 < raw.1) ∧
  (∀ r < raw.1,
    (raw.2.countP fun tri => decide (tri.1 = r ∨ tri.2.1 = r ∨ tri.2.2 = r)) = 2)

/-- A valid `Special-3SC` instance. -/
public abbrev Special3SCInput : Type :=
  { raw : Special3SCRaw // ValidSpecial3SC raw }

/-- Standard binary encoding of `Special3SCInput`. -/
public abbrev encSpecial3SCInput : Special3SCInput ↪ List Bool :=
  (Function.Embedding.subtype ValidSpecial3SC).trans encSpecial3SCRaw

/-- Whether a list of set identifiers `sol` covers every element `w_t, x_t, y_t, z_t` (`t < |V|`)
and every edge element `a_r` (`r < m`) of a `Special-3SC` instance. -/
@[expose] def IsSpecial3SCCover (raw : Special3SCRaw) (sol : List Special3SCSetId) : Prop :=
  (∀ t < raw.2.length,
    ((t, 0) ∈ sol ∨ (t, 1) ∈ sol) ∧
    ((t, 1) ∈ sol ∨ (t, 2) ∈ sol) ∧
    ((t, 2) ∈ sol ∨ (t, 3) ∈ sol) ∧
    ((t, 3) ∈ sol ∨ (t, 4) ∈ sol)) ∧
  (∀ r < raw.1, ∃ p ∈ raw.2.zipIdx,
    (p.1.1 = r ∧ (p.2, 0) ∈ sol) ∨
    (p.1.2.1 = r ∧ (p.2, 2) ∈ sol) ∨
    (p.1.2.2 = r ∧ (p.2, 4) ∈ sol))

private theorem sum_edgeInc_eq_three_mul {m : ℕ} {verts : List EdgeTriple}
    (hord : ∀ tri ∈ verts, tri.1 < tri.2.1 ∧ tri.2.1 < tri.2.2 ∧ tri.2.2 < m) :
    ∑ r ∈ Finset.range m,
      (verts.countP fun tri => decide (tri.1 = r ∨ tri.2.1 = r ∨ tri.2.2 = r)) =
    3 * verts.length := by
  induction verts with
  | nil => simp
  | cons tri rest ih =>
    have ht := hord tri (List.mem_cons_self ..)
    have hrest := ih fun tri' h => hord tri' (List.mem_cons_of_mem _ h)
    have hstep (r : ℕ) :
        ((tri :: rest).countP fun x => decide (x.1 = r ∨ x.2.1 = r ∨ x.2.2 = r)) =
        (if tri.1 = r ∨ tri.2.1 = r ∨ tri.2.2 = r then 1 else 0) +
        (rest.countP fun x => decide (x.1 = r ∨ x.2.1 = r ∨ x.2.2 = r)) := by
      simp only [List.countP_cons]
      by_cases h : tri.1 = r ∨ tri.2.1 = r ∨ tri.2.2 = r
      · simp [h, Nat.add_comm]
      · simp [h]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, hrest]
    have hsingle :
        ∑ r ∈ Finset.range m, (if tri.1 = r ∨ tri.2.1 = r ∨ tri.2.2 = r then 1 else 0) = 3 := by
      let S : Finset ℕ := {tri.1, tri.2.1, tri.2.2}
      have hsub : S ⊆ Finset.range m := by
        intro r hr
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
        rcases hr with rfl | rfl | rfl <;> exact Finset.mem_range.mpr (by omega)
      have heq :
          ∑ r ∈ Finset.range m, (if tri.1 = r ∨ tri.2.1 = r ∨ tri.2.2 = r then 1 else 0) =
          ∑ _r ∈ S, 1 := by
        rw [← Finset.sum_subset hsub]
        · refine Finset.sum_congr rfl fun r hr => ?_
          have hmem : tri.1 = r ∨ tri.2.1 = r ∨ tri.2.2 = r := by
            simp only [S, Finset.mem_insert, Finset.mem_singleton] at hr
            rcases hr with rfl | rfl | rfl <;> tauto
          simp [hmem]
        · intro r _ hr
          have hmem : ¬(tri.1 = r ∨ tri.2.1 = r ∨ tri.2.2 = r) := by
            intro h
            apply hr
            simp only [S, Finset.mem_insert, Finset.mem_singleton]
            rcases h with rfl | rfl | rfl <;> tauto
          simp [hmem]
      rw [heq, Finset.sum_const, smul_eq_mul, mul_one]
      have hcard : S.card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp; omega),
          Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
      exact hcard
    rw [hsingle, List.length_cons]
    omega

private theorem validSpecial3SC_m_le_two_mul {raw : Special3SCRaw} (hv : ValidSpecial3SC raw) :
    raw.1 ≤ 2 * raw.2.length := by
  have hsum : 2 * raw.1 = 3 * raw.2.length := by
    have h1 : ∑ r ∈ Finset.range raw.1,
        (raw.2.countP fun tri => decide (tri.1 = r ∨ tri.2.1 = r ∨ tri.2.2 = r)) =
        ∑ _r ∈ Finset.range raw.1, 2 :=
      Finset.sum_congr rfl fun r hr => hv.2 r (Finset.mem_range.mp hr)
    rw [sum_edgeInc_eq_three_mul hv.1, Finset.sum_const, Finset.card_range, smul_eq_mul] at h1
    omega
  omega

/-- `Special-3SC` formalized as a Cslib `NPOptimizationProblem` (minimization). -/
noncomputable def special3SCProblem :
    NPOptimizationProblem encSpecial3SCInput (encList encSpecial3SCSetId) where
  Feasible a sol :=
    sol.Nodup ∧ (∀ s ∈ sol, s.1 < a.1.2.length ∧ s.2 < 5) ∧ IsSpecial3SCCover a.1 sol
  exists_feasible a := by
    let allSets : List Special3SCSetId :=
      (List.range a.1.2.length).flatMap fun t => [(t, 0), (t, 1), (t, 2), (t, 3), (t, 4)]
    have hmem_all : ∀ t slot, t < a.1.2.length → slot < 5 → (t, slot) ∈ allSets := by
      intro t slot ht hslot
      rw [List.mem_flatMap]
      refine ⟨t, List.mem_range.mpr ht, ?_⟩
      interval_cases slot <;> simp
    refine ⟨allSets, ?_, ?_, ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun t _ => by simp [List.nodup_cons], ?_⟩
      rw [List.pairwise_iff_getElem]
      intro i j hi hj hlt p hp1 hp2
      simp only [List.getElem_range, List.mem_cons, List.not_mem_nil, or_false] at hp1 hp2
      rcases hp1 with rfl | rfl | rfl | rfl | rfl <;>
        rcases hp2 with h | h | h | h | h <;>
        have := (Prod.mk.inj h).1 <;> omega
    · intro s hs
      rw [List.mem_flatMap] at hs
      rcases hs with ⟨t, ht, hst⟩
      have htlt := List.mem_range.mp ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hst
      rcases hst with rfl | rfl | rfl | rfl | rfl <;> exact ⟨htlt, by omega⟩
    · intro t ht
      exact ⟨Or.inl (hmem_all t 0 ht (by omega)), Or.inl (hmem_all t 1 ht (by omega)),
        Or.inl (hmem_all t 2 ht (by omega)), Or.inl (hmem_all t 3 ht (by omega))⟩
    · intro r hr
      have hcnt : 0 < a.1.2.countP fun tri => decide (tri.1 = r ∨ tri.2.1 = r ∨ tri.2.2 = r) := by
        rw [a.2.2 r hr]; omega
      obtain ⟨tri, htri_mem, hpred⟩ := List.countP_pos_iff.mp hcnt
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp htri_mem
      refine ⟨(a.1.2[t], t),
        List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem ht]), ?_⟩
      rcases of_decide_eq_true hpred with h1 | h2 | h3
      · exact Or.inl ⟨h1, hmem_all t 0 ht (by omega)⟩
      · exact Or.inr (Or.inl ⟨h2, hmem_all t 2 ht (by omega)⟩)
      · exact Or.inr (Or.inr ⟨h3, hmem_all t 4 ht (by omega)⟩)
  feasible_mem_P := by
    rw [mem_P]
    let dec : Special3SCInput × List Special3SCSetId → Bool := fun p =>
      let m := p.1.1.1
      let verts := p.1.1.2
      let n := verts.length
      let mu := min (2 * n) m
      let sol := p.2
      (sol.all fun s => decide (sol.count s = 1)) &&
      (sol.all fun s => decide (s.1 < n ∧ s.2 < 5)) &&
      ((List.range n).all fun t =>
        (decide ((t, 0) ∈ sol) || decide ((t, 1) ∈ sol)) &&
        (decide ((t, 1) ∈ sol) || decide ((t, 2) ∈ sol)) &&
        (decide ((t, 2) ∈ sol) || decide ((t, 3) ∈ sol)) &&
        (decide ((t, 3) ∈ sol) || decide ((t, 4) ∈ sol))) &&
      ((List.range mu).all fun r =>
        verts.zipIdx.any fun q =>
          (decide (q.1.1 = r) && decide ((q.2, 0) ∈ sol)) ||
          (decide (q.1.2.1 = r) && decide ((q.2, 2) ∈ sol)) ||
          (decide (q.1.2.2 = r) && decide ((q.2, 4) ∈ sol)))
    refine ⟨dec, ?_, ?_⟩
    · let encP := encPair encSpecial3SCInput (encList encSpecial3SCSetId)
      have hval : ComputableInPolyTime (fun p : Special3SCInput × List Special3SCSetId => p.1.1)
          encP encSpecial3SCRaw :=
        (ComputableInPolyTime.of_eq fun _ => rfl).comp (ComputableInPolyTime.fst _ _)
      have hm : ComputableInPolyTime (fun p : Special3SCInput × List Special3SCSetId => p.1.1.1)
          encP encNat := hval.fst'
      have hv : ComputableInPolyTime (fun p : Special3SCInput × List Special3SCSetId => p.1.1.2)
          encP (encList encEdgeTriple) := hval.snd'
      have hnu : ComputableInPolyTime
          (fun p : Special3SCInput × List Special3SCSetId => p.1.1.2.length) encP encUnary :=
        (ComputableInPolyTime.length_list encEdgeTriple).comp hv
      have hnb : ComputableInPolyTime
          (fun p : Special3SCInput × List Special3SCSetId => p.1.1.2.length) encP encNat :=
        ComputableInPolyTime.unary_to_binary.comp hnu
      have hmu : ComputableInPolyTime
          (fun p : Special3SCInput × List Special3SCSetId => min (2 * p.1.1.2.length) p.1.1.1)
          encP encUnary :=
        ComputableInPolyTime.binary_min_unary'
          (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hnu) hm
      have hsol : ComputableInPolyTime (fun p : Special3SCInput × List Special3SCSetId => p.2)
          encP (encList encSpecial3SCSetId) := ComputableInPolyTime.snd _ _
      have h1 : ComputableInPolyTime
          (fun p : Special3SCInput × List Special3SCSetId =>
            p.2.all fun s => decide (p.2.count s = 1)) encP encBool := by
        refine ComputableInPolyTime.allWith
          (test := fun q : List Special3SCSetId × Special3SCSetId => decide (q.1.count q.2 = 1))
          ?_ hsol hsol
        exact ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.countWithInput (ComputableInPolyTime.fst _ _)
            (ComputableInPolyTime.snd _ _))
          (ComputableInPolyTime.const 1)
      have h2 : ComputableInPolyTime
          (fun p : Special3SCInput × List Special3SCSetId =>
            p.2.all fun s => decide (s.1 < p.1.1.2.length ∧ s.2 < 5)) encP encBool := by
        refine ComputableInPolyTime.allWith
          (test := fun q : ℕ × Special3SCSetId => decide (q.2.1 < q.1 ∧ q.2.2 < 5))
          ?_ hnb hsol
        have hs := ComputableInPolyTime.snd encNat encSpecial3SCSetId
        have hn' := ComputableInPolyTime.fst encNat encSpecial3SCSetId
        have hlt1 := ComputableInPolyTime.binary_lt' hs.fst' hn'
        have hlt2 := ComputableInPolyTime.binary_lt' hs.snd' (ComputableInPolyTime.const 5)
        simpa only [Bool.decide_and, Function.comp_def] using
          ComputableInPolyTime.bool_and.comp (hlt1.prod hlt2)
      have h3 : ComputableInPolyTime
          (fun p : Special3SCInput × List Special3SCSetId =>
            (List.range p.1.1.2.length).all fun t =>
              (decide ((t, 0) ∈ p.2) || decide ((t, 1) ∈ p.2)) &&
              (decide ((t, 1) ∈ p.2) || decide ((t, 2) ∈ p.2)) &&
              (decide ((t, 2) ∈ p.2) || decide ((t, 3) ∈ p.2)) &&
              (decide ((t, 3) ∈ p.2) || decide ((t, 4) ∈ p.2))) encP encBool := by
        refine ComputableInPolyTime.allWith
          (test := fun q : List Special3SCSetId × ℕ =>
            (decide ((q.2, 0) ∈ q.1) || decide ((q.2, 1) ∈ q.1)) &&
            (decide ((q.2, 1) ∈ q.1) || decide ((q.2, 2) ∈ q.1)) &&
            (decide ((q.2, 2) ∈ q.1) || decide ((q.2, 3) ∈ q.1)) &&
            (decide ((q.2, 3) ∈ q.1) || decide ((q.2, 4) ∈ q.1)))
          ?_ hsol (ComputableInPolyTime.range.comp hnu)
        have hsol' := ComputableInPolyTime.fst (encList encSpecial3SCSetId) encUnary
        have ht' := ComputableInPolyTime.unary_to_binary.comp
          (ComputableInPolyTime.snd (encList encSpecial3SCSetId) encUnary)
        have hmem (k : ℕ) : ComputableInPolyTime
            (fun q : List Special3SCSetId × ℕ => decide ((q.2, k) ∈ q.1))
            (encPair (encList encSpecial3SCSetId) encUnary) encBool :=
          ComputableInPolyTime.decide_mem hsol' (ht'.prod (ComputableInPolyTime.const k))
        have m01 := ComputableInPolyTime.bool_or.comp ((hmem 0).prod (hmem 1))
        have m12 := ComputableInPolyTime.bool_or.comp ((hmem 1).prod (hmem 2))
        have m23 := ComputableInPolyTime.bool_or.comp ((hmem 2).prod (hmem 3))
        have m34 := ComputableInPolyTime.bool_or.comp ((hmem 3).prod (hmem 4))
        exact ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp
            ((ComputableInPolyTime.bool_and.comp (m01.prod m12)).prod m23)).prod m34)
      have h4 : ComputableInPolyTime
          (fun p : Special3SCInput × List Special3SCSetId =>
            (List.range (min (2 * p.1.1.2.length) p.1.1.1)).all fun r =>
              p.1.1.2.zipIdx.any fun q =>
                (decide (q.1.1 = r) && decide ((q.2, 0) ∈ p.2)) ||
                (decide (q.1.2.1 = r) && decide ((q.2, 2) ∈ p.2)) ||
                (decide (q.1.2.2 = r) && decide ((q.2, 4) ∈ p.2))) encP encBool := by
        refine ComputableInPolyTime.allWithInput (ComputableInPolyTime.range.comp hmu) ?_
        have hzip : ComputableInPolyTime
            (fun x : (Special3SCInput × List Special3SCSetId) × ℕ => x.1.1.1.2.zipIdx)
            (encPair encP encUnary) (encList (encPair encEdgeTriple encUnary)) :=
          (ComputableInPolyTime.zipIdx encEdgeTriple).comp
            (hv.comp (ComputableInPolyTime.fst _ _))
        refine ComputableInPolyTime.anyWithInput hzip ?_
        have hf := ComputableInPolyTime.fst (encPair encP encUnary) (encPair encEdgeTriple encUnary)
        have hq := ComputableInPolyTime.snd (encPair encP encUnary) (encPair encEdgeTriple encUnary)
        have hr := ComputableInPolyTime.unary_to_binary.comp hf.snd'
        have hsol' := hsol.comp hf.fst'
        have ht := ComputableInPolyTime.unary_to_binary.comp hq.snd'
        have htri := hq.fst'
        have e0 := ComputableInPolyTime.decide_eq' htri.fst' hr
        have e2 := ComputableInPolyTime.decide_eq' htri.snd'.fst' hr
        have e4 := ComputableInPolyTime.decide_eq' htri.snd'.snd' hr
        have m0 := ComputableInPolyTime.decide_mem hsol' (ht.prod (ComputableInPolyTime.const 0))
        have m2 := ComputableInPolyTime.decide_mem hsol' (ht.prod (ComputableInPolyTime.const 2))
        have m4 := ComputableInPolyTime.decide_mem hsol' (ht.prod (ComputableInPolyTime.const 4))
        have c0 := ComputableInPolyTime.bool_and.comp (e0.prod m0)
        have c2 := ComputableInPolyTime.bool_and.comp (e2.prod m2)
        have c4 := ComputableInPolyTime.bool_and.comp (e4.prod m4)
        exact ComputableInPolyTime.bool_or.comp
          ((ComputableInPolyTime.bool_or.comp (c0.prod c2)).prod c4)
      dsimp only [dec]
      exact ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp
          ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)).prod h4)
    · intro ⟨a, sol⟩
      have hmu : min (2 * a.1.2.length) a.1.1 = a.1.1 :=
        Nat.min_eq_right (validSpecial3SC_m_le_two_mul a.2)
      change (sol.Nodup ∧ (∀ s ∈ sol, s.1 < a.1.2.length ∧ s.2 < 5) ∧
          IsSpecial3SCCover a.1 sol) ↔ dec (a, sol) = true
      rw [list_nodup_iff_all_count_one]
      simp only [dec, hmu, Bool.and_eq_true, Bool.or_eq_true, List.all_eq_true, List.any_eq_true,
        List.mem_range, decide_eq_true_eq, IsSpecial3SCCover]
      constructor
      · rintro ⟨hnd, hbd, hwxyz, ha⟩
        refine ⟨⟨⟨hnd, hbd⟩, fun t ht => ?_⟩, fun r hr => ?_⟩
        · obtain ⟨h1, h2, h3, h4⟩ := hwxyz t ht
          exact ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
        · obtain ⟨p, hp, h1 | h2 | h3⟩ := ha r hr
          · exact ⟨p, hp, Or.inl (Or.inl h1)⟩
          · exact ⟨p, hp, Or.inl (Or.inr h2)⟩
          · exact ⟨p, hp, Or.inr h3⟩
      · rintro ⟨⟨⟨hnd, hbd⟩, hwxyz⟩, ha⟩
        refine ⟨hnd, hbd, fun t ht => ?_, fun r hr => ?_⟩
        · obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hwxyz t ht
          exact ⟨h1, h2, h3, h4⟩
        · obtain ⟨p, hp, (h1 | h2) | h3⟩ := ha r hr
          · exact ⟨p, hp, Or.inl h1⟩
          · exact ⟨p, hp, Or.inr (Or.inl h2)⟩
          · exact ⟨p, hp, Or.inr (Or.inr h3)⟩
  solution_length_bound := by
    refine ⟨Polynomial.C 5 * Polynomial.X * (Polynomial.C 4 * Polynomial.X + Polynomial.C 30),
      fun a sol hsol => ?_⟩
    set n := a.1.2.length
    set L := (encSpecial3SCInput a).length
    have hnL : n ≤ L := by
      have h1 : n ≤ (encList encEdgeTriple a.1.2).length :=
        length_le_length_encList encEdgeTriple a.1.2
      have h2 : L = (encSpecial3SCRaw a.1).length := rfl
      rw [h2, length_encPair]
      omega
    have hcard : sol.length ≤ 5 * n := by
      classical
      rw [← List.toFinset_card_of_nodup hsol.1]
      have hsub : sol.toFinset ⊆ (Finset.range n) ×ˢ (Finset.range 5) := by
        intro s hs
        have hbd := hsol.2.1 s (List.mem_toFinset.mp hs)
        exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hbd.1, Finset.mem_range.mpr hbd.2⟩
      exact (Finset.card_le_card hsub).trans (by
        rw [Finset.card_product, Finset.card_range, Finset.card_range]; omega)
    have helem : ∀ s ∈ sol, (encSpecial3SCSetId s).length ≤ 2 * L + 14 := by
      intro s hs
      have hbd := hsol.2.1 s hs
      have h1 : (encNat s.1).length ≤ n := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le_self s.1).trans (le_of_lt hbd.1)
      have h2 : (encNat s.2).length ≤ 5 := by
        rw [encNat_apply, Nat.size_eq_bits_len]
        exact (Nat.size_le_self s.2).trans (le_of_lt hbd.2)
      simp only [encSpecial3SCSetId, length_encPair]
      omega
    have hlist := length_encList_le encSpecial3SCSetId sol (b := 2 * L + 14) helem
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    calc (encList encSpecial3SCSetId sol).length
        ≤ sol.length * (2 * (2 * L + 14) + 1) := hlist
      _ ≤ (5 * L) * (4 * L + 30) := by
          apply Nat.mul_le_mul <;> omega
  value p := p.2.length
  computableInPolyTime_value :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encSpecial3SCSetId).comp (ComputableInPolyTime.snd _ _))
  goal := .minimize

/-! ### `Discrete 3-Slope Line Cover` problem definition -/

/-- A line `(s, c)` of slope `s ∈ {1, 2, 3}` representing `{(a, b) ∈ ℝ² | b = s * a - c}`
(equivalently `b + c = s * a` in `ℕ`). -/
public abbrev ThreeSlopeLine : Type := ℕ × ℕ

/-- Standard binary encoding of a `ThreeSlopeLine`. -/
public abbrev encThreeSlopeLine : ThreeSlopeLine ↪ List Bool :=
  encPair encNat encNat

/-- Boolean incidence test: point `p = (a, b)` lies on line `l = (s, c)` iff `b + c = s * a`. -/
@[expose] def discretePtHitsSlopeLine (p : DiscretePt) (l : ThreeSlopeLine) : Bool :=
  decide (p.2 + l.2 = l.1 * p.1)

/-- Incidence equivalence in `ℝ²`: `p.2 + l.2 = l.1 * p.1` in `ℕ` iff
`(p.2 : ℝ) = (l.1 : ℝ) * (p.1 : ℝ) - (l.2 : ℝ)`. -/
theorem discretePtHitsSlopeLine_iff_real (p : DiscretePt) (l : ThreeSlopeLine) :
    discretePtHitsSlopeLine p l = true ↔
      (p.2 : ℝ) = (l.1 : ℝ) * (p.1 : ℝ) - (l.2 : ℝ) := by
  simp only [discretePtHitsSlopeLine, decide_eq_true_eq]
  constructor
  · intro h
    have hr : (p.2 : ℝ) + (l.2 : ℝ) = (l.1 : ℝ) * (p.1 : ℝ) := by exact_mod_cast h
    linarith
  · intro h
    have hr : (p.2 : ℝ) + (l.2 : ℝ) = (l.1 : ℝ) * (p.1 : ℝ) := by linarith
    exact_mod_cast hr

/-- Raw data `(P, S)` for a `Discrete 3-Slope Line Cover` instance. -/
public abbrev ThreeSlopeRaw : Type := List DiscretePt × List ThreeSlopeLine

/-- Standard binary encoding of raw `Discrete 3-Slope Line Cover` data. -/
public abbrev encThreeSlopeRaw : ThreeSlopeRaw ↪ List Bool :=
  encPair (encList encDiscretePt) (encList encThreeSlopeLine)

/-- Validity predicate for `Discrete 3-Slope Line Cover`: `P` is duplicate-free, every line
belongs to one of the three parallel slope families `s ∈ {1, 2, 3}`, and every line contains
at least one point of `P`. -/
@[expose] def ValidThreeSlope (raw : ThreeSlopeRaw) : Prop :=
  raw.1.Nodup ∧
  ∀ l ∈ raw.2, (l.1 = 1 ∨ l.1 = 2 ∨ l.1 = 3) ∧
    ∃ p ∈ raw.1, discretePtHitsSlopeLine p l = true

/-- A valid `Discrete 3-Slope Line Cover` instance. -/
public abbrev Discrete3SlopeLineCoverInput : Type :=
  { raw : ThreeSlopeRaw // ValidThreeSlope raw }

/-- Standard binary encoding of `Discrete3SlopeLineCoverInput`. -/
public abbrev encThreeSlopeInput : Discrete3SlopeLineCoverInput ↪ List Bool :=
  (Function.Embedding.subtype ValidThreeSlope).trans encThreeSlopeRaw

/-- `Discrete 3-Slope Line Cover` formalized as a Cslib `NPOptimizationProblem` (minimization). -/
noncomputable def discrete3SlopeLineCoverProblem :
    NPOptimizationProblem encThreeSlopeInput (encList encDiscretePt) where
  Feasible a sol :=
    sol.Nodup ∧ (∀ p ∈ sol, p ∈ a.1.1) ∧
    ∀ l ∈ a.1.2, ∃ p ∈ sol, discretePtHitsSlopeLine p l = true
  exists_feasible a :=
    ⟨a.1.1, a.2.1, fun _ hp => hp, fun l hl => (a.2.2 l hl).2⟩
  feasible_mem_P := by
    rw [mem_P]
    let dec : Discrete3SlopeLineCoverInput × List DiscretePt → Bool := fun p =>
      (p.2.all fun x => decide (p.2.count x = 1)) &&
      (p.2.all fun x => decide (x ∈ p.1.1.1)) &&
      (p.1.1.2.all fun l => p.2.any fun x => discretePtHitsSlopeLine x l)
    refine ⟨dec, ?_, ?_⟩
    · let encP := encPair encThreeSlopeInput (encList encDiscretePt)
      have hval : ComputableInPolyTime
          (fun p : Discrete3SlopeLineCoverInput × List DiscretePt => p.1.1)
          encP encThreeSlopeRaw :=
        (ComputableInPolyTime.of_eq fun _ => rfl).comp (ComputableInPolyTime.fst _ _)
      have hpts := hval.fst'
      have hlines := hval.snd'
      have hsol : ComputableInPolyTime
          (fun p : Discrete3SlopeLineCoverInput × List DiscretePt => p.2)
          encP (encList encDiscretePt) := ComputableInPolyTime.snd _ _
      have h1 : ComputableInPolyTime
          (fun p : Discrete3SlopeLineCoverInput × List DiscretePt =>
            p.2.all fun x => decide (p.2.count x = 1)) encP encBool := by
        refine ComputableInPolyTime.allWith
          (test := fun q : List DiscretePt × DiscretePt => decide (q.1.count q.2 = 1))
          ?_ hsol hsol
        exact ComputableInPolyTime.decide_eq'
          (ComputableInPolyTime.countWithInput (ComputableInPolyTime.fst _ _)
            (ComputableInPolyTime.snd _ _))
          (ComputableInPolyTime.const 1)
      have h2 : ComputableInPolyTime
          (fun p : Discrete3SlopeLineCoverInput × List DiscretePt =>
            p.2.all fun x => decide (x ∈ p.1.1.1)) encP encBool := by
        refine ComputableInPolyTime.allWith
          (test := fun q : List DiscretePt × DiscretePt => decide (q.2 ∈ q.1))
          ?_ hpts hsol
        exact ComputableInPolyTime.decide_mem (ComputableInPolyTime.fst _ _)
          (ComputableInPolyTime.snd _ _)
      have h3 : ComputableInPolyTime
          (fun p : Discrete3SlopeLineCoverInput × List DiscretePt =>
            p.1.1.2.all fun l => p.2.any fun x => discretePtHitsSlopeLine x l) encP encBool := by
        refine ComputableInPolyTime.allWith
          (test := fun q : List DiscretePt × ThreeSlopeLine =>
            q.1.any fun x => discretePtHitsSlopeLine x q.2)
          ?_ hsol hlines
        refine ComputableInPolyTime.anyWith
          (test := fun q : ThreeSlopeLine × DiscretePt => discretePtHitsSlopeLine q.2 q.1)
          ?_ (ComputableInPolyTime.snd _ _) (ComputableInPolyTime.fst _ _)
        unfold discretePtHitsSlopeLine
        fun_prop
      dsimp only [dec]
      exact ComputableInPolyTime.bool_and.comp
        ((ComputableInPolyTime.bool_and.comp (h1.prod h2)).prod h3)
    · intro ⟨a, sol⟩
      change (sol.Nodup ∧ (∀ p ∈ sol, p ∈ a.1.1) ∧
          ∀ l ∈ a.1.2, ∃ p ∈ sol, discretePtHitsSlopeLine p l = true) ↔ dec (a, sol) = true
      rw [list_nodup_iff_all_count_one]
      simp only [dec, Bool.and_eq_true, List.all_eq_true, List.any_eq_true, decide_eq_true_eq]
      tauto
  solution_length_bound := by
    refine ⟨Polynomial.X, fun a sol hsol => ?_⟩
    have hle := length_encList_le_of_nodup_subset encDiscretePt hsol.1 a.2.1 hsol.2.1
    have henc : (encThreeSlopeInput a).length = (encThreeSlopeRaw a.1).length := rfl
    simp only [Polynomial.eval_X, henc, length_encPair]
    omega
  value p := p.2.length
  computableInPolyTime_value :=
    ComputableInPolyTime.unary_to_binary.comp
      ((ComputableInPolyTime.length_list encDiscretePt).comp (ComputableInPolyTime.snd _ _))
  goal := .minimize

/-! ### Explicit dual placement and point-line duality reduction `Special-3SC → 3SLC` -/

/-- Explicit primal candidate point `(a, b)` dual to one of the five candidate lines
(`slot ∈ {0, 1, 2, 3, 4}`) of vertex gadget `t` with edge triple `tri = (i, (j, k))` and
scale parameter `N = |V| + |E| + 1` (`P₁ = 20 N`, `P₂ = 400 N`). -/
@[expose] def gadgetPrimalPt (N t : ℕ) (tri : EdgeTriple) (slot : ℕ) : DiscretePt :=
  let P1 := 20 * N
  let P2 := 400 * N
  let B := (t + 1) * P2
  match slot with
  | 0 => (B + P1 - tri.1, B + P1 - 3 * tri.1)
  | 1 => (B + 2 * P1 - tri.2.1, B + 4 * P1 - 3 * tri.2.1)
  | 2 => (B - tri.2.1, B - 3 * tri.2.1)
  | 3 => (B - 3 * P1, B - 9 * P1)
  | _ => (B + 3 * P1 - 2 * tri.2.2, B + 3 * P1 - 4 * tri.2.2)

/-- Raw `Discrete 3-Slope Line Cover` instance produced from a `Special-3SC` instance. -/
@[expose] def special3SCTo3SLCRaw (raw : Special3SCRaw) : ThreeSlopeRaw :=
  let m := raw.1
  let verts := raw.2
  let n := verts.length
  let N := n + m + 1
  let P1 := 20 * N
  let P2 := 400 * N
  let mu := min (2 * n) m
  let pts := verts.zipIdx.flatMap fun p =>
    [gadgetPrimalPt N p.2 p.1 0, gadgetPrimalPt N p.2 p.1 1, gadgetPrimalPt N p.2 p.1 2,
      gadgetPrimalPt N p.2 p.1 3, gadgetPrimalPt N p.2 p.1 4]
  let linesA := (List.range mu).map fun r => (1, 2 * r)
  let linesV := verts.zipIdx.flatMap fun p =>
    [(2, (p.2 + 1) * P2 + p.1.2.1),
     (2, (p.2 + 1) * P2 + 3 * P1),
     (3, 2 * (p.2 + 1) * P2),
     (3, 2 * (p.2 + 1) * P2 + 2 * P1)]
  (pts, linesA ++ linesV)

/-- Recover the corresponding `Special-3SC` set cover from a `Discrete 3-Slope Line Cover`
solution by inverting the bijective point-line duality map. -/
@[expose] def recover3SCRaw (raw : Special3SCRaw) (sol : List DiscretePt) :
    List Special3SCSetId :=
  let m := raw.1
  let verts := raw.2
  let N := verts.length + m + 1
  let pairs := verts.zipIdx.flatMap fun p =>
    [((p.2, 0), gadgetPrimalPt N p.2 p.1 0),
     ((p.2, 1), gadgetPrimalPt N p.2 p.1 1),
     ((p.2, 2), gadgetPrimalPt N p.2 p.1 2),
     ((p.2, 3), gadgetPrimalPt N p.2 p.1 3),
     ((p.2, 4), gadgetPrimalPt N p.2 p.1 4)]
  (pairs.filter fun pair => decide (pair.2 ∈ sol)).map Prod.fst

/-! ### Exact injectivity and incidence characterization of the dual placement -/

private theorem gadgetPrimalPt_fst_injective {m N : ℕ} (hN : m < N)
    {t₁ t₂ slot₁ slot₂ : ℕ} {tri₁ tri₂ : EdgeTriple}
    (htri₁ : tri₁.1 < tri₁.2.1 ∧ tri₁.2.1 < tri₁.2.2 ∧ tri₁.2.2 < m)
    (htri₂ : tri₂.1 < tri₂.2.1 ∧ tri₂.2.1 < tri₂.2.2 ∧ tri₂.2.2 < m)
    (hs₁ : slot₁ < 5) (hs₂ : slot₂ < 5)
    (heq : (gadgetPrimalPt N t₁ tri₁ slot₁).1 = (gadgetPrimalPt N t₂ tri₂ slot₂).1) :
    t₁ = t₂ ∧ slot₁ = slot₂ := by
  have h1 : ∀ (t s : ℕ) (tri : EdgeTriple),
      tri.1 < tri.2.1 ∧ tri.2.1 < tri.2.2 ∧ tri.2.2 < m → s < 5 →
      ((t + 1) * (400 * N) - 60 * N ≤ (gadgetPrimalPt N t tri s).1 ∧
       (gadgetPrimalPt N t tri s).1 ≤ (t + 1) * (400 * N) + 60 * N) := by
    intro t s tri ht hs
    interval_cases s <;> simp only [gadgetPrimalPt] <;> omega
  have hb1 := h1 t₁ slot₁ tri₁ htri₁ hs₁
  have hb2 := h1 t₂ slot₂ tri₂ htri₂ hs₂
  have ht_eq : t₁ = t₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have : (t₁ + 1) * (400 * N) + 400 * N ≤ (t₂ + 1) * (400 * N) := by nlinarith
      omega
    · have : (t₂ + 1) * (400 * N) + 400 * N ≤ (t₁ + 1) * (400 * N) := by nlinarith
      omega
  subst ht_eq
  have hB1 : 400 * N ≤ (t₁ + 1) * (400 * N) := Nat.le_mul_of_pos_left _ (Nat.succ_pos t₁)
  refine ⟨rfl, ?_⟩
  interval_cases slot₁ <;> interval_cases slot₂ <;> simp only [gadgetPrimalPt] at heq <;> omega

/-- Exact incidence characterization between primal candidate points `gadgetPrimalPt N t tri slot`
and all primal lines of the reduction. -/
private theorem gadgetPrimalPt_incidences {m N : ℕ} (hN : m < N)
    {t s slot : ℕ} {tri tris : EdgeTriple}
    (htri : tri.1 < tri.2.1 ∧ tri.2.1 < tri.2.2 ∧ tri.2.2 < m)
    (htris : tris.1 < tris.2.1 ∧ tris.2.1 < tris.2.2 ∧ tris.2.2 < m)
    (heq_tri : t = s → tri = tris)
    (hslot : slot < 5) :
    (∀ r < m,
      discretePtHitsSlopeLine (gadgetPrimalPt N t tri slot) (1, 2 * r) = true ↔
        (slot = 0 ∧ tri.1 = r) ∨ (slot = 2 ∧ tri.2.1 = r) ∨ (slot = 4 ∧ tri.2.2 = r)) ∧
    (discretePtHitsSlopeLine (gadgetPrimalPt N t tri slot)
        (2, (s + 1) * (400 * N) + tris.2.1) = true ↔
      t = s ∧ (slot = 1 ∨ slot = 2)) ∧
    (discretePtHitsSlopeLine (gadgetPrimalPt N t tri slot)
        (2, (s + 1) * (400 * N) + 3 * (20 * N)) = true ↔
      t = s ∧ (slot = 3 ∨ slot = 4)) ∧
    (discretePtHitsSlopeLine (gadgetPrimalPt N t tri slot)
        (3, 2 * (s + 1) * (400 * N)) = true ↔
      t = s ∧ (slot = 2 ∨ slot = 3)) ∧
    (discretePtHitsSlopeLine (gadgetPrimalPt N t tri slot)
        (3, 2 * (s + 1) * (400 * N) + 2 * (20 * N)) = true ↔
      t = s ∧ (slot = 0 ∨ slot = 1)) := by
  have hBt : 400 * N ≤ (t + 1) * (400 * N) := Nat.le_mul_of_pos_left _ (Nat.succ_pos t)
  have hBs : 400 * N ≤ (s + 1) * (400 * N) := Nat.le_mul_of_pos_left _ (Nat.succ_pos s)
  have hts_sep : ∀ a b : ℕ, a ≠ b →
      (a + 1) * (400 * N) + 400 * N ≤ (b + 1) * (400 * N) ∨
      (b + 1) * (400 * N) + 400 * N ≤ (a + 1) * (400 * N) := by
    intro a b hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · left; nlinarith
    · right; nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    interval_cases slot <;> simp only [discretePtHitsSlopeLine, gadgetPrimalPt, decide_eq_true_eq]
    · constructor
      · intro h; exact Or.inl ⟨trivial, by omega⟩
      · rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
    · constructor
      · intro h; omega
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
    · constructor
      · intro h; exact Or.inr (Or.inl ⟨trivial, by omega⟩)
      · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩) <;> omega
    · constructor
      · intro h; omega
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> omega
    · constructor
      · intro h; exact Or.inr (Or.inr ⟨trivial, by omega⟩)
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h⟩) <;> omega
  · -- Line `x_s`: `(2, (s + 1) * P2 + tris.2.1)`
    interval_cases slot <;> simp only [discretePtHitsSlopeLine, gadgetPrimalPt, decide_eq_true_eq]
    all_goals exact ⟨fun h => by
      by_cases hts : t = s
      · subst hts; first | exact ⟨rfl, by decide⟩ | omega
      · rcases hts_sep t s hts with hlt | hgt <;> omega,
      by rintro ⟨rfl, _ | _⟩ <;> first | omega | (have := heq_tri rfl; subst this; omega)⟩
  · -- Line `z_s`: `(2, (s + 1) * P2 + 3 * P1)`
    interval_cases slot <;> simp only [discretePtHitsSlopeLine, gadgetPrimalPt, decide_eq_true_eq]
    all_goals exact ⟨fun h => by
      by_cases hts : t = s
      · subst hts; first | exact ⟨rfl, by decide⟩ | omega
      · rcases hts_sep t s hts with hlt | hgt <;> omega,
      by rintro ⟨rfl, _ | _⟩ <;> omega⟩
  · -- Line `y_s`: `(3, 2 * (s + 1) * P2)`
    rw [mul_assoc 2 (s + 1) (400 * N)]
    interval_cases slot <;> simp only [discretePtHitsSlopeLine, gadgetPrimalPt, decide_eq_true_eq]
    all_goals exact ⟨fun h => by
      by_cases hts : t = s
      · subst hts; first | exact ⟨rfl, by decide⟩ | omega
      · rcases hts_sep t s hts with hlt | hgt <;> omega,
      by rintro ⟨rfl, _ | _⟩ <;> omega⟩
  · -- Line `w_s`: `(3, 2 * (s + 1) * P2 + 2 * P1)`
    rw [mul_assoc 2 (s + 1) (400 * N)]
    interval_cases slot <;> simp only [discretePtHitsSlopeLine, gadgetPrimalPt, decide_eq_true_eq]
    all_goals exact ⟨fun h => by
      by_cases hts : t = s
      · subst hts; first | exact ⟨rfl, by decide⟩ | omega
      · rcases hts_sep t s hts with hlt | hgt <;> omega,
      by rintro ⟨rfl, _ | _⟩ <;> omega⟩

private theorem special3SC_scale_bounds (a : Special3SCInput) :
    a.1.1 < a.1.2.length + a.1.1 + 1 ∧ min (2 * a.1.2.length) a.1.1 = a.1.1 :=
  ⟨by omega, Nat.min_eq_right (validSpecial3SC_m_le_two_mul a.2)⟩

theorem special3SCTo3SLCRaw_valid (a : Special3SCInput) :
    ValidThreeSlope (special3SCTo3SLCRaw a.1) := by
  obtain ⟨hN, -⟩ := special3SC_scale_bounds a
  set m := a.1.1
  set verts := a.1.2
  set n := verts.length
  set N := n + m + 1
  refine ⟨?_, ?_⟩
  · -- All `5 * n` candidate primal points are distinct (distinct first coordinates).
    dsimp only [special3SCTo3SLCRaw]
    rw [List.nodup_flatMap]
    refine ⟨?_, ?_⟩
    · intro p hp
      have htri : p.1.1 < p.1.2.1 ∧ p.1.2.1 < p.1.2.2 ∧ p.1.2.2 < m :=
        a.2.1 p.1 (List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp hp))
      have hne : ∀ s₁ s₂ : ℕ, s₁ < 5 → s₂ < 5 → s₁ ≠ s₂ →
          gadgetPrimalPt N p.2 p.1 s₁ ≠ gadgetPrimalPt N p.2 p.1 s₂ := by
        intro s₁ s₂ hs₁ hs₂ hneq heq
        exact hneq (gadgetPrimalPt_fst_injective hN htri htri hs₁ hs₂ (congrArg Prod.fst heq)).2
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true]
      refine ⟨⟨hne 0 1 (by omega) (by omega) (by omega),
        hne 0 2 (by omega) (by omega) (by omega),
        hne 0 3 (by omega) (by omega) (by omega),
        hne 0 4 (by omega) (by omega) (by omega)⟩,
        ⟨hne 1 2 (by omega) (by omega) (by omega),
         hne 1 3 (by omega) (by omega) (by omega),
         hne 1 4 (by omega) (by omega) (by omega)⟩,
        ⟨hne 2 3 (by omega) (by omega) (by omega),
         hne 2 4 (by omega) (by omega) (by omega)⟩,
        hne 3 4 (by omega) (by omega) (by omega)⟩
    · rw [List.pairwise_iff_getElem]
      intro i₁ i₂ hi₁ hi₂ hlt pt hp1 hp2
      simp only [List.length_zipIdx] at hi₁ hi₂
      simp only [List.getElem_zipIdx, Nat.zero_add, List.mem_cons, List.not_mem_nil, or_false]
        at hp1 hp2
      have htri1 := a.2.1 verts[i₁] (List.getElem_mem hi₁)
      have htri2 := a.2.1 verts[i₂] (List.getElem_mem hi₂)
      have hslot1 : ∃ s₁ < 5, pt = gadgetPrimalPt N i₁ verts[i₁] s₁ := by
        rcases hp1 with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
        · exact ⟨3, by omega, rfl⟩
        · exact ⟨4, by omega, rfl⟩
      have hslot2 : ∃ s₂ < 5, pt = gadgetPrimalPt N i₂ verts[i₂] s₂ := by
        rcases hp2 with rfl | rfl | rfl | rfl | rfl
        · exact ⟨0, by omega, rfl⟩
        · exact ⟨1, by omega, rfl⟩
        · exact ⟨2, by omega, rfl⟩
        · exact ⟨3, by omega, rfl⟩
        · exact ⟨4, by omega, rfl⟩
      rcases hslot1 with ⟨s₁, hs₁, rfl⟩
      rcases hslot2 with ⟨s₂, hs₂, heq⟩
      have := (gadgetPrimalPt_fst_injective hN htri1 htri2 hs₁ hs₂ (congrArg Prod.fst heq)).1
      omega
  · -- Every line has slope in `{1, 2, 3}` and contains at least one point of `P`.
    intro l hl
    have hmu' : min (2 * a.1.2.length) a.1.1 = a.1.1 := (special3SC_scale_bounds a).2
    simp only [special3SCTo3SLCRaw, hmu', List.mem_append, List.mem_map, List.mem_range,
      List.mem_flatMap] at hl
    have hmem_pt : ∀ (t : ℕ) (ht : t < n) (slot : ℕ), slot < 5 →
        gadgetPrimalPt N t verts[t] slot ∈ (special3SCTo3SLCRaw a.1).1 := by
      intro t ht slot hslot
      dsimp only [special3SCTo3SLCRaw]
      rw [List.mem_flatMap]
      refine ⟨(verts[t], t), List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem ht]),
        ?_⟩
      interval_cases slot <;> simp [N, n, m, verts]
    rcases hl with ⟨r, hr, rfl⟩ | ⟨⟨tri, t⟩, hp, hmem⟩
    · refine ⟨Or.inl rfl, ?_⟩
      have hcnt : 0 < verts.countP fun tri => decide (tri.1 = r ∨ tri.2.1 = r ∨ tri.2.2 = r) := by
        rw [a.2.2 r hr]; omega
      obtain ⟨tri, htri_mem, hpred⟩ := List.countP_pos_iff.mp hcnt
      obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.mp htri_mem
      have htri := a.2.1 verts[t] (List.getElem_mem ht)
      rcases of_decide_eq_true hpred with h1 | h2 | h3
      · refine ⟨gadgetPrimalPt N t verts[t] 0, hmem_pt t ht 0 (by omega), ?_⟩
        exact ((gadgetPrimalPt_incidences hN (s := t) htri htri (fun _ => rfl) (by omega)).1 r
          hr).mpr (Or.inl ⟨rfl, h1⟩)
      · refine ⟨gadgetPrimalPt N t verts[t] 2, hmem_pt t ht 2 (by omega), ?_⟩
        exact ((gadgetPrimalPt_incidences hN (s := t) htri htri (fun _ => rfl) (by omega)).1 r
          hr).mpr (Or.inr (Or.inl ⟨rfl, h2⟩))
      · refine ⟨gadgetPrimalPt N t verts[t] 4, hmem_pt t ht 4 (by omega), ?_⟩
        exact ((gadgetPrimalPt_incidences hN (s := t) htri htri (fun _ => rfl) (by omega)).1 r
          hr).mpr (Or.inr (Or.inr ⟨rfl, h3⟩))
    · have hget := List.mem_zipIdx_iff_getElem?.mp hp
      have ht : t < verts.length := by
        by_contra hge
        have hge' : a.1.2.length ≤ t := by dsimp only [verts] at hge; omega
        rw [List.getElem?_eq_none hge'] at hget
        simp at hget
      rw [List.getElem?_eq_getElem ht] at hget
      injection hget with htri_eq
      subst htri_eq
      have htri := a.2.1 verts[t] (List.getElem_mem ht)
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · refine ⟨Or.inr (Or.inl rfl), gadgetPrimalPt N t verts[t] 1, hmem_pt t ht 1 (by omega), ?_⟩
        exact (gadgetPrimalPt_incidences hN htri htri (fun _ => rfl) (by omega)).2.1.mpr
          ⟨rfl, Or.inl rfl⟩
      · refine ⟨Or.inr (Or.inl rfl), gadgetPrimalPt N t verts[t] 3, hmem_pt t ht 3 (by omega), ?_⟩
        exact (gadgetPrimalPt_incidences hN htri htri (fun _ => rfl) (by omega)).2.2.1.mpr
          ⟨rfl, Or.inl rfl⟩
      · refine ⟨Or.inr (Or.inr rfl), gadgetPrimalPt N t verts[t] 2, hmem_pt t ht 2 (by omega), ?_⟩
        exact (gadgetPrimalPt_incidences hN htri htri (fun _ => rfl) (by omega)).2.2.2.1.mpr
          ⟨rfl, Or.inl rfl⟩
      · refine ⟨Or.inr (Or.inr rfl), gadgetPrimalPt N t verts[t] 0, hmem_pt t ht 0 (by omega), ?_⟩
        exact (gadgetPrimalPt_incidences hN htri htri (fun _ => rfl) (by omega)).2.2.2.2.mpr
          ⟨rfl, Or.inl rfl⟩

/-- The polynomial-time instance map from `Special-3SC` to `Discrete 3-Slope Line Cover`. -/
@[expose] def special3SCTo3SLC (a : Special3SCInput) : Discrete3SlopeLineCoverInput :=
  ⟨special3SCTo3SLCRaw a.1, special3SCTo3SLCRaw_valid a⟩

/-! ### Exact bijection between feasible solutions and `OPT_3SLC = OPT_SC` -/

private theorem recover3SCRaw_spec (a : Special3SCInput) (sol : List DiscretePt)
    (hsol : discrete3SlopeLineCoverProblem.Feasible (special3SCTo3SLC a) sol) :
    special3SCProblem.Feasible a (recover3SCRaw a.1 sol) ∧
      (recover3SCRaw a.1 sol).length = sol.length := by
  classical
  obtain ⟨hN, hmu⟩ := special3SC_scale_bounds a
  set m := a.1.1
  set verts := a.1.2
  set n := verts.length
  set N := n + m + 1
  set pairs := verts.zipIdx.flatMap fun p =>
    [((p.2, 0), gadgetPrimalPt N p.2 p.1 0),
     ((p.2, 1), gadgetPrimalPt N p.2 p.1 1),
     ((p.2, 2), gadgetPrimalPt N p.2 p.1 2),
     ((p.2, 3), gadgetPrimalPt N p.2 p.1 3),
     ((p.2, 4), gadgetPrimalPt N p.2 p.1 4)]
  have hmem_pairs : ∀ id pt, (id, pt) ∈ pairs ↔
      ∃ ht : id.1 < n, id.2 < 5 ∧ pt = gadgetPrimalPt N id.1 verts[id.1] id.2 := by
    intro ⟨t, s⟩ pt
    simp only [pairs, List.mem_flatMap, List.mem_zipIdx_iff_getElem?, List.mem_cons,
      List.not_mem_nil, or_false, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨tri, t'⟩, hget, h⟩
      have ht' : t' < n := by
        by_contra hge
        rw [List.getElem?_eq_none (by omega)] at hget
        simp at hget
      rw [List.getElem?_eq_getElem ht'] at hget
      injection hget with htri_eq
      subst htri_eq
      rcases h with ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ |
          ⟨⟨rfl, rfl⟩, rfl⟩ | ⟨⟨rfl, rfl⟩, rfl⟩ <;>
        exact ⟨ht', by omega, rfl⟩
    · rintro ⟨ht, hs, rfl⟩
      refine ⟨(verts[t], t), by rw [List.getElem?_eq_getElem ht], ?_⟩
      interval_cases s <;> simp
  have hmem_rec : ∀ id : Special3SCSetId, id ∈ recover3SCRaw a.1 sol ↔
      ∃ ht : id.1 < n, id.2 < 5 ∧ gadgetPrimalPt N id.1 verts[id.1] id.2 ∈ sol := by
    intro id
    simp only [recover3SCRaw, List.mem_map, List.mem_filter, decide_eq_true_eq]
    constructor
    · rintro ⟨⟨id', pt⟩, ⟨hp, hpt⟩, rfl⟩
      obtain ⟨ht, hs, rfl⟩ := (hmem_pairs id' pt).mp hp
      exact ⟨ht, hs, hpt⟩
    · rintro ⟨ht, hs, hpt⟩
      exact ⟨(id, gadgetPrimalPt N id.1 verts[id.1] id.2),
        ⟨(hmem_pairs id _).mpr ⟨ht, hs, rfl⟩, hpt⟩, rfl⟩
  have hmap_pts : pairs.map Prod.snd = (special3SCTo3SLC a).1.1 := by
    simp only [pairs, special3SCTo3SLC, special3SCTo3SLCRaw, List.map_flatMap, List.map_cons,
      List.map_nil, N, n, m, verts]
  have hpairs_snd_nd : (pairs.map Prod.snd).Nodup := hmap_pts ▸ (special3SCTo3SLC a).2.1
  have hpairs_fst_nd : (pairs.map Prod.fst).Nodup := by
    have hnd_p : pairs.Nodup := List.Nodup.of_map Prod.snd hpairs_snd_nd
    rw [List.nodup_map_iff_inj_on hnd_p]
    intro ⟨id₁, pt₁⟩ h1 ⟨id₂, pt₂⟩ h2 heq
    dsimp only at heq
    subst heq
    obtain ⟨ht₁, hs₁, rfl⟩ := (hmem_pairs id₁ pt₁).mp h1
    obtain ⟨ht₂, hs₂, rfl⟩ := (hmem_pairs id₁ pt₂).mp h2
    rfl
  have hrec_nd : (recover3SCRaw a.1 sol).Nodup := by
    change ((pairs.filter fun pair => decide (pair.2 ∈ sol)).map Prod.fst).Nodup
    exact hpairs_fst_nd.sublist (List.Sublist.map Prod.fst (List.filter_sublist))
  have hrec_len : (recover3SCRaw a.1 sol).length = sol.length := by
    have hfilt_nd : ((pairs.filter fun pair => decide (pair.2 ∈ sol)).map Prod.snd).Nodup :=
      hpairs_snd_nd.sublist (List.Sublist.map Prod.snd (List.filter_sublist))
    have hto : ((pairs.filter fun pair => decide (pair.2 ∈ sol)).map Prod.snd).toFinset =
        sol.toFinset := by
      ext pt
      simp only [List.mem_toFinset, List.mem_map, List.mem_filter, decide_eq_true_eq]
      constructor
      · rintro ⟨_, ⟨_, hpt⟩, rfl⟩; exact hpt
      · intro hpt
        have hptP : pt ∈ pairs.map Prod.snd := hmap_pts ▸ hsol.2.1 pt hpt
        obtain ⟨pair, hpair, rfl⟩ := List.mem_map.mp hptP
        exact ⟨pair, ⟨hpair, hpt⟩, rfl⟩
    calc (recover3SCRaw a.1 sol).length
        = (pairs.filter fun pair => decide (pair.2 ∈ sol)).length := List.length_map _
      _ = ((pairs.filter fun pair => decide (pair.2 ∈ sol)).map Prod.snd).length :=
          (List.length_map _).symm
      _ = ((pairs.filter fun pair => decide (pair.2 ∈ sol)).map Prod.snd).toFinset.card :=
          (List.toFinset_card_of_nodup hfilt_nd).symm
      _ = sol.toFinset.card := by rw [hto]
      _ = sol.length := List.toFinset_card_of_nodup hsol.1
  -- Helper: unpack any point `p ∈ sol` as `gadgetPrimalPt N t verts[t] s`.
  have hpt_form : ∀ p ∈ sol, ∃ (t : ℕ) (ht : t < n) (s : ℕ), s < 5 ∧
      p = gadgetPrimalPt N t verts[t] s := by
    intro p hp
    have hpP : p ∈ pairs.map Prod.snd := hmap_pts ▸ hsol.2.1 p hp
    obtain ⟨⟨⟨t, s⟩, _⟩, hpair, rfl⟩ := List.mem_map.mp hpP
    obtain ⟨ht, hs, hpt⟩ := (hmem_pairs (t, s) _).mp hpair
    exact ⟨t, ht, s, hs, hpt⟩
  refine ⟨⟨hrec_nd, ?_, ?_, ?_⟩, hrec_len⟩
  · intro s hs
    obtain ⟨ht, hslot, _⟩ := (hmem_rec s).mp hs
    exact ⟨ht, hslot⟩
  · -- Vertex elements `w_t, x_t, y_t, z_t` for `t < n`.
    intro t ht
    have htri := a.2.1 verts[t] (List.getElem_mem ht)
    have hline_mem : ∀ l ∈ [(2, (t + 1) * (400 * N) + verts[t].2.1),
        (2, (t + 1) * (400 * N) + 3 * (20 * N)),
        (3, 2 * (t + 1) * (400 * N)),
        (3, 2 * (t + 1) * (400 * N) + 2 * (20 * N))], l ∈ (special3SCTo3SLC a).1.2 := by
      intro l hl
      simp only [special3SCTo3SLC, special3SCTo3SLCRaw, List.mem_append, List.mem_flatMap]
      right
      exact ⟨(verts[t], t),
        List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem ht]), hl⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · -- `w_t`
      obtain ⟨p, hp, hhit⟩ := hsol.2.2 _
        (hline_mem (3, 2 * (t + 1) * (400 * N) + 2 * (20 * N)) (by simp))
      obtain ⟨t', ht', s', hs', rfl⟩ := hpt_form p hp
      have htri' := a.2.1 verts[t'] (List.getElem_mem ht')
      obtain ⟨rfl, hs01⟩ :=
        (gadgetPrimalPt_incidences hN htri' htri (fun h => by subst h; rfl) hs').2.2.2.2.mp hhit
      rcases hs01 with rfl | rfl
      · exact Or.inl ((hmem_rec (t', 0)).mpr ⟨ht', by omega, hp⟩)
      · exact Or.inr ((hmem_rec (t', 1)).mpr ⟨ht', by omega, hp⟩)
    · -- `x_t`
      obtain ⟨p, hp, hhit⟩ := hsol.2.2 _
        (hline_mem (2, (t + 1) * (400 * N) + verts[t].2.1) (by simp))
      obtain ⟨t', ht', s', hs', rfl⟩ := hpt_form p hp
      have htri' := a.2.1 verts[t'] (List.getElem_mem ht')
      obtain ⟨rfl, hs12⟩ :=
        (gadgetPrimalPt_incidences hN htri' htri (fun h => by subst h; rfl) hs').2.1.mp hhit
      rcases hs12 with rfl | rfl
      · exact Or.inl ((hmem_rec (t', 1)).mpr ⟨ht', by omega, hp⟩)
      · exact Or.inr ((hmem_rec (t', 2)).mpr ⟨ht', by omega, hp⟩)
    · -- `y_t`
      obtain ⟨p, hp, hhit⟩ := hsol.2.2 _
        (hline_mem (3, 2 * (t + 1) * (400 * N)) (by simp))
      obtain ⟨t', ht', s', hs', rfl⟩ := hpt_form p hp
      have htri' := a.2.1 verts[t'] (List.getElem_mem ht')
      obtain ⟨rfl, hs23⟩ :=
        (gadgetPrimalPt_incidences hN htri' htri (fun h => by subst h; rfl) hs').2.2.2.1.mp hhit
      rcases hs23 with rfl | rfl
      · exact Or.inl ((hmem_rec (t', 2)).mpr ⟨ht', by omega, hp⟩)
      · exact Or.inr ((hmem_rec (t', 3)).mpr ⟨ht', by omega, hp⟩)
    · -- `z_t`
      obtain ⟨p, hp, hhit⟩ := hsol.2.2 _
        (hline_mem (2, (t + 1) * (400 * N) + 3 * (20 * N)) (by simp))
      obtain ⟨t', ht', s', hs', rfl⟩ := hpt_form p hp
      have htri' := a.2.1 verts[t'] (List.getElem_mem ht')
      obtain ⟨rfl, hs34⟩ :=
        (gadgetPrimalPt_incidences hN htri' htri (fun h => by subst h; rfl) hs').2.2.1.mp hhit
      rcases hs34 with rfl | rfl
      · exact Or.inl ((hmem_rec (t', 3)).mpr ⟨ht', by omega, hp⟩)
      · exact Or.inr ((hmem_rec (t', 4)).mpr ⟨ht', by omega, hp⟩)
  · -- Edge elements `a_r` for `r < m`.
    intro r hr
    have hmu' : min (2 * a.1.2.length) a.1.1 = a.1.1 :=
      Nat.min_eq_right (validSpecial3SC_m_le_two_mul a.2)
    have hline_mem : (1, 2 * r) ∈ (special3SCTo3SLC a).1.2 := by
      simp only [special3SCTo3SLC, special3SCTo3SLCRaw, hmu', List.mem_append, List.mem_map,
        List.mem_range]
      left
      exact ⟨r, hr, rfl⟩
    obtain ⟨p, hp, hhit⟩ := hsol.2.2 _ hline_mem
    obtain ⟨t', ht', s', hs', rfl⟩ := hpt_form p hp
    have htri' := a.2.1 verts[t'] (List.getElem_mem ht')
    have hinc :=
      ((gadgetPrimalPt_incidences hN (s := t') htri' htri' (fun _ => rfl) hs').1 r hr).mp hhit
    refine ⟨(verts[t'], t'),
      List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem ht']), ?_⟩
    rcases hinc with ⟨rfl, h1⟩ | ⟨rfl, h2⟩ | ⟨rfl, h3⟩
    · exact Or.inl ⟨h1, (hmem_rec (t', 0)).mpr ⟨ht', by omega, hp⟩⟩
    · exact Or.inr (Or.inl ⟨h2, (hmem_rec (t', 2)).mpr ⟨ht', by omega, hp⟩⟩)
    · exact Or.inr (Or.inr ⟨h3, (hmem_rec (t', 4)).mpr ⟨ht', by omega, hp⟩⟩)

/-- Forward direction: every feasible `Special-3SC` cover maps to a feasible `3SLC` hitting set
of the exact same cardinality. -/
private theorem optimum_3slc_le_optimum_3sc (a : Special3SCInput) :
    discrete3SlopeLineCoverProblem.optimum (special3SCTo3SLC a) ≤
      special3SCProblem.optimum a := by
  obtain ⟨cov, hcov, hval⟩ := special3SCProblem.exists_optimum a
  set m := a.1.1
  set verts := a.1.2
  set n := verts.length
  set N := n + m + 1
  have ⟨hN, hmu⟩ := special3SC_scale_bounds a
  let toPt : Special3SCSetId → DiscretePt := fun s =>
    gadgetPrimalPt N s.1 (verts.getD s.1 (0, (0, 0))) s.2
  let sol : List DiscretePt := cov.map toPt
  have htoPt_eq : ∀ s (hs : s ∈ cov),
      toPt s = gadgetPrimalPt N s.1 (verts[s.1]'(hcov.2.1 s hs).1) s.2 := by
    intro s hs
    have hbd : s.1 < verts.length := (hcov.2.1 s hs).1
    dsimp only [toPt]
    rw [List.getD_eq_getElem _ _ hbd]
  have hsol_nd : sol.Nodup := by
    rw [List.nodup_map_iff_inj_on hcov.1]
    intro s₁ hs₁ s₂ hs₂ heq
    have hb1 := hcov.2.1 s₁ hs₁
    have hb2 := hcov.2.1 s₂ hs₂
    rw [htoPt_eq s₁ hs₁, htoPt_eq s₂ hs₂] at heq
    have htri1 := a.2.1 verts[s₁.1] (List.getElem_mem hb1.1)
    have htri2 := a.2.1 verts[s₂.1] (List.getElem_mem hb2.1)
    have hpair := gadgetPrimalPt_fst_injective hN htri1 htri2 hb1.2 hb2.2 (congrArg Prod.fst heq)
    exact Prod.ext hpair.1 hpair.2
  have hsol_sub : ∀ p ∈ sol, p ∈ (special3SCTo3SLC a).1.1 := by
    intro p hp
    obtain ⟨⟨s1, s2⟩, hs, rfl⟩ := List.mem_map.mp hp
    have hbd := hcov.2.1 (s1, s2) hs
    rw [htoPt_eq (s1, s2) hs]
    dsimp only [special3SCTo3SLC, special3SCTo3SLCRaw]
    rw [List.mem_flatMap]
    refine ⟨(verts[s1], s1),
      List.mem_zipIdx_iff_getElem?.mpr (by rw [List.getElem?_eq_getElem hbd.1]), ?_⟩
    have hs2 : s2 < 5 := hbd.2
    interval_cases s2 <;> simp [N, n, m, verts]
  have hmem_sol : ∀ t (ht : t < n) slot, slot < 5 → (t, slot) ∈ cov →
      gadgetPrimalPt N t verts[t] slot ∈ sol := by
    intro t ht slot _ hmem
    have : toPt (t, slot) = gadgetPrimalPt N t verts[t] slot := by
      simp only [toPt, List.getD_eq_getElem _ _ ht]
    rw [← this]
    exact List.mem_map_of_mem hmem
  have hfeas : discrete3SlopeLineCoverProblem.Feasible (special3SCTo3SLC a) sol := by
    refine ⟨hsol_nd, hsol_sub, ?_⟩
    intro l hl
    simp only [special3SCTo3SLC, special3SCTo3SLCRaw, hmu, List.mem_append, List.mem_map,
      List.mem_range, List.mem_flatMap] at hl
    rcases hl with ⟨r, hr, rfl⟩ | ⟨⟨tri, t⟩, hp, hmem⟩
    · obtain ⟨⟨tri, t⟩, hzip, hor⟩ := hcov.2.2.2 r hr
      have hget := List.mem_zipIdx_iff_getElem?.mp hzip
      have ht : t < verts.length := by
        by_contra hge
        have hge' : a.1.2.length ≤ t := by dsimp only [verts] at hge; omega
        rw [List.getElem?_eq_none hge'] at hget
        simp at hget
      rw [List.getElem?_eq_getElem ht] at hget
      injection hget with htri_eq
      subst htri_eq
      have htri := a.2.1 verts[t] (List.getElem_mem ht)
      rcases hor with ⟨h1, hm0⟩ | ⟨h2, hm2⟩ | ⟨h3, hm4⟩
      · refine ⟨gadgetPrimalPt N t verts[t] 0, hmem_sol t ht 0 (by omega) hm0, ?_⟩
        exact ((gadgetPrimalPt_incidences hN (s := t) htri htri (fun _ => rfl) (by omega)).1 r
          hr).mpr (Or.inl ⟨rfl, h1⟩)
      · refine ⟨gadgetPrimalPt N t verts[t] 2, hmem_sol t ht 2 (by omega) hm2, ?_⟩
        exact ((gadgetPrimalPt_incidences hN (s := t) htri htri (fun _ => rfl) (by omega)).1 r
          hr).mpr (Or.inr (Or.inl ⟨rfl, h2⟩))
      · refine ⟨gadgetPrimalPt N t verts[t] 4, hmem_sol t ht 4 (by omega) hm4, ?_⟩
        exact ((gadgetPrimalPt_incidences hN (s := t) htri htri (fun _ => rfl) (by omega)).1 r
          hr).mpr (Or.inr (Or.inr ⟨rfl, h3⟩))
    · have hget := List.mem_zipIdx_iff_getElem?.mp hp
      have ht : t < verts.length := by
        by_contra hge
        have hge' : a.1.2.length ≤ t := by dsimp only [verts] at hge; omega
        rw [List.getElem?_eq_none hge'] at hget
        simp at hget
      rw [List.getElem?_eq_getElem ht] at hget
      injection hget with htri_eq
      subst htri_eq
      have htri := a.2.1 verts[t] (List.getElem_mem ht)
      obtain ⟨hw, hx, hy, hz⟩ := hcov.2.2.1 t ht
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem
      rcases hmem with rfl | rfl | rfl | rfl
      · rcases hx with h1 | h2
        · exact ⟨gadgetPrimalPt N t verts[t] 1, hmem_sol t ht 1 (by omega) h1,
            (gadgetPrimalPt_incidences hN htri htri (fun _ => rfl) (by omega)).2.1.mpr
              ⟨rfl, Or.inl rfl⟩⟩
        · exact ⟨gadgetPrimalPt N t verts[t] 2, hmem_sol t ht 2 (by omega) h2,
            (gadgetPrimalPt_incidences hN htri htri (fun _ => rfl) (by omega)).2.1.mpr
              ⟨rfl, Or.inr rfl⟩⟩
      · rcases hz with h3 | h4
        · exact ⟨gadgetPrimalPt N t verts[t] 3, hmem_sol t ht 3 (by omega) h3,
            (gadgetPrimalPt_incidences hN htri htri (fun _ => rfl) (by omega)).2.2.1.mpr
              ⟨rfl, Or.inl rfl⟩⟩
        · exact ⟨gadgetPrimalPt N t verts[t] 4, hmem_sol t ht 4 (by omega) h4,
            (gadgetPrimalPt_incidences hN htri htri (fun _ => rfl) (by omega)).2.2.1.mpr
              ⟨rfl, Or.inr rfl⟩⟩
      · rcases hy with h2 | h3
        · exact ⟨gadgetPrimalPt N t verts[t] 2, hmem_sol t ht 2 (by omega) h2,
            (gadgetPrimalPt_incidences hN htri htri (fun _ => rfl) (by omega)).2.2.2.1.mpr
              ⟨rfl, Or.inl rfl⟩⟩
        · exact ⟨gadgetPrimalPt N t verts[t] 3, hmem_sol t ht 3 (by omega) h3,
            (gadgetPrimalPt_incidences hN htri htri (fun _ => rfl) (by omega)).2.2.2.1.mpr
              ⟨rfl, Or.inr rfl⟩⟩
      · rcases hw with h0 | h1
        · exact ⟨gadgetPrimalPt N t verts[t] 0, hmem_sol t ht 0 (by omega) h0,
            (gadgetPrimalPt_incidences hN htri htri (fun _ => rfl) (by omega)).2.2.2.2.mpr
              ⟨rfl, Or.inl rfl⟩⟩
        · exact ⟨gadgetPrimalPt N t verts[t] 1, hmem_sol t ht 1 (by omega) h1,
            (gadgetPrimalPt_incidences hN htri htri (fun _ => rfl) (by omega)).2.2.2.2.mpr
              ⟨rfl, Or.inr rfl⟩⟩
  have hle := discrete3SlopeLineCoverProblem.optimum_le_value rfl hfeas
  change discrete3SlopeLineCoverProblem.optimum (special3SCTo3SLC a) ≤ sol.length at hle
  rw [List.length_map] at hle
  exact hle.trans_eq hval

/-- Exact optimum equality: `OPT_3SLC(f(I)) = OPT_SC(I)`. -/
theorem special3SC_to_3SLC_optimum_eq (a : Special3SCInput) :
    discrete3SlopeLineCoverProblem.optimum (special3SCTo3SLC a) =
      special3SCProblem.optimum a := by
  have hle := optimum_3slc_le_optimum_3sc a
  obtain ⟨sol, hsol, hval⟩ := discrete3SlopeLineCoverProblem.exists_optimum (special3SCTo3SLC a)
  obtain ⟨hrec_feas, hrec_len⟩ := recover3SCRaw_spec a sol hsol
  have hge := special3SCProblem.optimum_le_value rfl hrec_feas
  change special3SCProblem.optimum a ≤ (recover3SCRaw a.1 sol).length at hge
  rw [hrec_len] at hge
  change sol.length = discrete3SlopeLineCoverProblem.optimum (special3SCTo3SLC a) at hval
  omega

/-! ### Polynomial-time computability of `special3SCTo3SLC` and `recover3SCRaw` -/

private theorem computableInPolyTime_gadgetPrimalPt (slot : ℕ) :
    ComputableInPolyTime (fun p : (ℕ × ℕ) × EdgeTriple => gadgetPrimalPt p.1.1 p.1.2 p.2 slot)
      (encPair (encPair encNat encNat) encEdgeTriple) encDiscretePt := by
  let encA := encPair (encPair encNat encNat) encEdgeTriple
  have hN : ComputableInPolyTime (fun p : (ℕ × ℕ) × EdgeTriple => p.1.1) encA encNat :=
    (ComputableInPolyTime.fst _ _).fst'
  have ht : ComputableInPolyTime (fun p : (ℕ × ℕ) × EdgeTriple => p.1.2) encA encNat :=
    (ComputableInPolyTime.fst _ _).snd'
  have htri : ComputableInPolyTime (fun p : (ℕ × ℕ) × EdgeTriple => p.2) encA encEdgeTriple :=
    ComputableInPolyTime.snd _ _
  have hP1 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 20) hN
  have hP2 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 400) hN
  have hB := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_add' ht (ComputableInPolyTime.const 1)) hP2
  match slot with
  | 0 =>
    dsimp only [gadgetPrimalPt]
    have hx := ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add' hB hP1) htri.fst'
    have hy := ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add' hB hP1)
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) htri.fst')
    exact hx.prod hy
  | 1 =>
    dsimp only [gadgetPrimalPt]
    have hx := ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add' hB
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hP1)) htri.snd'.fst'
    have hy := ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add' hB
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) hP1))
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) htri.snd'.fst')
    exact hx.prod hy
  | 2 =>
    dsimp only [gadgetPrimalPt]
    have hx := ComputableInPolyTime.binary_sub' hB htri.snd'.fst'
    have hy := ComputableInPolyTime.binary_sub' hB
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) htri.snd'.fst')
    exact hx.prod hy
  | 3 =>
    dsimp only [gadgetPrimalPt]
    have hx := ComputableInPolyTime.binary_sub' hB
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hP1)
    have hy := ComputableInPolyTime.binary_sub' hB
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 9) hP1)
    exact hx.prod hy
  | _ + 4 =>
    dsimp only [gadgetPrimalPt]
    have hx := ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add' hB
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hP1))
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) htri.snd'.snd')
    have hy := ComputableInPolyTime.binary_sub'
      (ComputableInPolyTime.binary_add' hB
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hP1))
      (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 4) htri.snd'.snd')
    exact hx.prod hy

private theorem computableInPolyTime_congr {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f g : α → β} (hf : ComputableInPolyTime f encA encB)
    (h : ∀ x, f x = g x) : ComputableInPolyTime g encA encB :=
  (funext h) ▸ hf

private theorem computableInPolyTime_cons' {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f : α → β} {g : α → List β}
    (hf : ComputableInPolyTime f encA encB) (hg : ComputableInPolyTime g encA (encList encB)) :
    ComputableInPolyTime (fun x => f x :: g x) encA (encList encB) :=
  (ComputableInPolyTime.cons encB).comp (hf.prod hg)

private theorem computableInPolyTime_list4 {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f0 f1 f2 f3 : α → β}
    (h0 : ComputableInPolyTime f0 encA encB) (h1 : ComputableInPolyTime f1 encA encB)
    (h2 : ComputableInPolyTime f2 encA encB) (h3 : ComputableInPolyTime f3 encA encB) :
    ComputableInPolyTime (fun x => [f0 x, f1 x, f2 x, f3 x]) encA (encList encB) :=
  computableInPolyTime_cons' h0 (computableInPolyTime_cons' h1
    (computableInPolyTime_cons' h2 (computableInPolyTime_cons' h3
      (ComputableInPolyTime.const []))))

private theorem computableInPolyTime_list5 {α β : Type} {encA : α ↪ List Bool}
    {encB : β ↪ List Bool} {f0 f1 f2 f3 f4 : α → β}
    (h0 : ComputableInPolyTime f0 encA encB) (h1 : ComputableInPolyTime f1 encA encB)
    (h2 : ComputableInPolyTime f2 encA encB) (h3 : ComputableInPolyTime f3 encA encB)
    (h4 : ComputableInPolyTime f4 encA encB) :
    ComputableInPolyTime (fun x => [f0 x, f1 x, f2 x, f3 x, f4 x]) encA (encList encB) :=
  computableInPolyTime_cons' h0 (computableInPolyTime_list4 h1 h2 h3 h4)

private theorem computableInPolyTime_vertexPts :
    ComputableInPolyTime
      (fun q : ℕ × (EdgeTriple × ℕ) =>
        [gadgetPrimalPt q.1 q.2.2 q.2.1 0, gadgetPrimalPt q.1 q.2.2 q.2.1 1,
         gadgetPrimalPt q.1 q.2.2 q.2.1 2, gadgetPrimalPt q.1 q.2.2 q.2.1 3,
         gadgetPrimalPt q.1 q.2.2 q.2.1 4])
      (encPair encNat (encPair encEdgeTriple encUnary)) (encList encDiscretePt) := by
  have hN := ComputableInPolyTime.fst encNat (encPair encEdgeTriple encUnary)
  have hp := ComputableInPolyTime.snd encNat (encPair encEdgeTriple encUnary)
  have harg : ComputableInPolyTime
      (fun q : ℕ × (EdgeTriple × ℕ) => ((q.1, q.2.2), q.2.1))
      (encPair encNat (encPair encEdgeTriple encUnary))
      (encPair (encPair encNat encNat) encEdgeTriple) :=
    computableInPolyTime_congr
      ((hN.prod (ComputableInPolyTime.unary_to_binary.comp hp.snd')).prod hp.fst') (fun _ => rfl)
  refine computableInPolyTime_congr (computableInPolyTime_list5
    ((computableInPolyTime_gadgetPrimalPt 0).comp harg)
    ((computableInPolyTime_gadgetPrimalPt 1).comp harg)
    ((computableInPolyTime_gadgetPrimalPt 2).comp harg)
    ((computableInPolyTime_gadgetPrimalPt 3).comp harg)
    ((computableInPolyTime_gadgetPrimalPt 4).comp harg)) (fun _ => rfl)

private theorem computableInPolyTime_vertexLines :
    ComputableInPolyTime
      (fun q : ℕ × (EdgeTriple × ℕ) =>
        [(2, (q.2.2 + 1) * (400 * q.1) + q.2.1.2.1),
         (2, (q.2.2 + 1) * (400 * q.1) + 3 * (20 * q.1)),
         (3, 2 * (q.2.2 + 1) * (400 * q.1)),
         (3, 2 * (q.2.2 + 1) * (400 * q.1) + 2 * (20 * q.1))])
      (encPair encNat (encPair encEdgeTriple encUnary)) (encList encThreeSlopeLine) := by
  have hN := ComputableInPolyTime.fst encNat (encPair encEdgeTriple encUnary)
  have hp := ComputableInPolyTime.snd encNat (encPair encEdgeTriple encUnary)
  have ht := ComputableInPolyTime.unary_to_binary.comp hp.snd'
  have hj := hp.fst'.snd'.fst'
  have hP1 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 20) hN
  have hP2 := ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 400) hN
  have hB := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_add' ht (ComputableInPolyTime.const 1)) hP2
  have h2B := ComputableInPolyTime.binary_mul'
    (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2)
      (ComputableInPolyTime.binary_add' ht (ComputableInPolyTime.const 1))) hP2
  refine computableInPolyTime_congr (computableInPolyTime_list4
    ((ComputableInPolyTime.const 2).prod (ComputableInPolyTime.binary_add' hB hj))
    ((ComputableInPolyTime.const 2).prod
      (ComputableInPolyTime.binary_add' hB
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 3) hP1)))
    ((ComputableInPolyTime.const 3).prod h2B)
    ((ComputableInPolyTime.const 3).prod
      (ComputableInPolyTime.binary_add' h2B
        (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hP1)))) (fun _ => rfl)

private theorem computableInPolyTime_vertexPairs :
    ComputableInPolyTime
      (fun q : ℕ × (EdgeTriple × ℕ) =>
        [((q.2.2, 0), gadgetPrimalPt q.1 q.2.2 q.2.1 0),
         ((q.2.2, 1), gadgetPrimalPt q.1 q.2.2 q.2.1 1),
         ((q.2.2, 2), gadgetPrimalPt q.1 q.2.2 q.2.1 2),
         ((q.2.2, 3), gadgetPrimalPt q.1 q.2.2 q.2.1 3),
         ((q.2.2, 4), gadgetPrimalPt q.1 q.2.2 q.2.1 4)])
      (encPair encNat (encPair encEdgeTriple encUnary))
      (encList (encPair encSpecial3SCSetId encDiscretePt)) := by
  have hN := ComputableInPolyTime.fst encNat (encPair encEdgeTriple encUnary)
  have hp := ComputableInPolyTime.snd encNat (encPair encEdgeTriple encUnary)
  have ht := ComputableInPolyTime.unary_to_binary.comp hp.snd'
  have harg : ComputableInPolyTime
      (fun q : ℕ × (EdgeTriple × ℕ) => ((q.1, q.2.2), q.2.1))
      (encPair encNat (encPair encEdgeTriple encUnary))
      (encPair (encPair encNat encNat) encEdgeTriple) :=
    computableInPolyTime_congr ((hN.prod ht).prod hp.fst') (fun _ => rfl)
  have item (k : ℕ) : ComputableInPolyTime
      (fun q : ℕ × (EdgeTriple × ℕ) => ((q.2.2, k), gadgetPrimalPt q.1 q.2.2 q.2.1 k))
      (encPair encNat (encPair encEdgeTriple encUnary))
      (encPair encSpecial3SCSetId encDiscretePt) :=
    computableInPolyTime_congr
      ((ht.prod (ComputableInPolyTime.const (encOut := encNat) k)).prod
        ((computableInPolyTime_gadgetPrimalPt k).comp harg)) (fun _ => rfl)
  exact computableInPolyTime_list5 (item 0) (item 1) (item 2) (item 3) (item 4)

private theorem computableInPolyTime_special3SCTo3SLC :
    ComputableInPolyTime special3SCTo3SLC encSpecial3SCInput encThreeSlopeInput := by
  have hraw : ComputableInPolyTime (fun a : Special3SCInput => special3SCTo3SLCRaw a.1)
      encSpecial3SCInput encThreeSlopeRaw := by
    have hval : ComputableInPolyTime (fun a : Special3SCInput => a.1)
        encSpecial3SCInput encSpecial3SCRaw := ComputableInPolyTime.of_eq fun _ => rfl
    have hm := hval.fst'
    have hv := hval.snd'
    have hnu := (ComputableInPolyTime.length_list encEdgeTriple).comp hv
    have hnb := ComputableInPolyTime.unary_to_binary.comp hnu
    have hN : ComputableInPolyTime (fun a : Special3SCInput => a.1.2.length + a.1.1 + 1)
        encSpecial3SCInput encNat :=
      ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hnb hm)
        (ComputableInPolyTime.const 1)
    have hmu : ComputableInPolyTime (fun a : Special3SCInput => min (2 * a.1.2.length) a.1.1)
        encSpecial3SCInput encUnary :=
      ComputableInPolyTime.binary_min_unary'
        (ComputableInPolyTime.unary_mul' (ComputableInPolyTime.const 2) hnu) hm
    have hzip : ComputableInPolyTime (fun a : Special3SCInput => a.1.2.zipIdx)
        encSpecial3SCInput (encList (encPair encEdgeTriple encUnary)) :=
      (ComputableInPolyTime.zipIdx encEdgeTriple).comp hv
    have hpairN : ComputableInPolyTime
        (fun q : Special3SCInput × (EdgeTriple × ℕ) => (q.1.1.2.length + q.1.1.1 + 1, q.2))
        (encPair encSpecial3SCInput (encPair encEdgeTriple encUnary))
        (encPair encNat (encPair encEdgeTriple encUnary)) :=
      computableInPolyTime_congr
        ((hN.comp (ComputableInPolyTime.fst encSpecial3SCInput
          (encPair encEdgeTriple encUnary))).prod
          (ComputableInPolyTime.snd encSpecial3SCInput (encPair encEdgeTriple encUnary)))
        (fun _ => rfl)
    have hpts : ComputableInPolyTime
        (fun a : Special3SCInput =>
          let N := a.1.2.length + a.1.1 + 1
          a.1.2.zipIdx.flatMap fun p =>
            [gadgetPrimalPt N p.2 p.1 0, gadgetPrimalPt N p.2 p.1 1, gadgetPrimalPt N p.2 p.1 2,
             gadgetPrimalPt N p.2 p.1 3, gadgetPrimalPt N p.2 p.1 4])
        encSpecial3SCInput (encList encDiscretePt) :=
      ComputableInPolyTime.flatMapWithInput hzip
        (computableInPolyTime_congr (computableInPolyTime_vertexPts.comp hpairN) (fun _ => rfl))
    have hlinesA : ComputableInPolyTime
        (fun a : Special3SCInput =>
          (List.range (min (2 * a.1.2.length) a.1.1)).map fun r => (1, 2 * r))
        encSpecial3SCInput (encList encThreeSlopeLine) := by
      refine ComputableInPolyTime.mapWithInput (ComputableInPolyTime.range.comp hmu) ?_
      have hr := ComputableInPolyTime.unary_to_binary.comp
        (ComputableInPolyTime.snd encSpecial3SCInput encUnary)
      exact computableInPolyTime_congr
        ((ComputableInPolyTime.const 1).prod
          (ComputableInPolyTime.binary_mul' (ComputableInPolyTime.const 2) hr))
        (fun _ => rfl)
    have hlinesV : ComputableInPolyTime
        (fun a : Special3SCInput =>
          let N := a.1.2.length + a.1.1 + 1
          let P1 := 20 * N
          let P2 := 400 * N
          a.1.2.zipIdx.flatMap fun p =>
            [(2, (p.2 + 1) * P2 + p.1.2.1),
             (2, (p.2 + 1) * P2 + 3 * P1),
             (3, 2 * (p.2 + 1) * P2),
             (3, 2 * (p.2 + 1) * P2 + 2 * P1)])
        encSpecial3SCInput (encList encThreeSlopeLine) :=
      ComputableInPolyTime.flatMapWithInput hzip
        (computableInPolyTime_congr (computableInPolyTime_vertexLines.comp hpairN) (fun _ => rfl))
    exact computableInPolyTime_congr
      (hpts.prod ((ComputableInPolyTime.listAppend encThreeSlopeLine).comp
        (hlinesA.prod hlinesV))) (fun _ => rfl)
  exact hraw.of_enc_eq fun _ => rfl

private theorem computableInPolyTime_recoverPairs :
    ComputableInPolyTime
      (fun a : Special3SCInput =>
        let N := a.1.2.length + a.1.1 + 1
        a.1.2.zipIdx.flatMap fun q =>
          [((q.2, 0), gadgetPrimalPt N q.2 q.1 0),
           ((q.2, 1), gadgetPrimalPt N q.2 q.1 1),
           ((q.2, 2), gadgetPrimalPt N q.2 q.1 2),
           ((q.2, 3), gadgetPrimalPt N q.2 q.1 3),
           ((q.2, 4), gadgetPrimalPt N q.2 q.1 4)])
      encSpecial3SCInput (encList (encPair encSpecial3SCSetId encDiscretePt)) := by
  have hval : ComputableInPolyTime (fun a : Special3SCInput => a.1)
      encSpecial3SCInput encSpecial3SCRaw := ComputableInPolyTime.of_eq fun _ => rfl
  have hm := hval.fst'
  have hv := hval.snd'
  have hnb := ComputableInPolyTime.unary_to_binary.comp
    ((ComputableInPolyTime.length_list encEdgeTriple).comp hv)
  have hN : ComputableInPolyTime (fun a : Special3SCInput => a.1.2.length + a.1.1 + 1)
      encSpecial3SCInput encNat :=
    ComputableInPolyTime.binary_add' (ComputableInPolyTime.binary_add' hnb hm)
      (ComputableInPolyTime.const 1)
  have hzip : ComputableInPolyTime (fun a : Special3SCInput => a.1.2.zipIdx)
      encSpecial3SCInput (encList (encPair encEdgeTriple encUnary)) :=
    (ComputableInPolyTime.zipIdx encEdgeTriple).comp hv
  have hpairN : ComputableInPolyTime
      (fun x : Special3SCInput × (EdgeTriple × ℕ) => (x.1.1.2.length + x.1.1.1 + 1, x.2))
      (encPair encSpecial3SCInput (encPair encEdgeTriple encUnary))
      (encPair encNat (encPair encEdgeTriple encUnary)) :=
    computableInPolyTime_congr
      ((hN.comp (ComputableInPolyTime.fst encSpecial3SCInput
        (encPair encEdgeTriple encUnary))).prod
        (ComputableInPolyTime.snd encSpecial3SCInput (encPair encEdgeTriple encUnary)))
      (fun _ => rfl)
  exact ComputableInPolyTime.flatMapWithInput hzip
    (computableInPolyTime_congr (computableInPolyTime_vertexPairs.comp hpairN) (fun _ => rfl))

private theorem computableInPolyTime_filterMapPairs :
    ComputableInPolyTime
      (fun p : List (Special3SCSetId × DiscretePt) × List DiscretePt =>
        (p.1.filter fun pair => decide (pair.2 ∈ p.2)).map Prod.fst)
      (encPair (encList (encPair encSpecial3SCSetId encDiscretePt)) (encList encDiscretePt))
      (encList encSpecial3SCSetId) := by
  let encItem := encPair encSpecial3SCSetId encDiscretePt
  let encP := encPair (encList encItem) (encList encDiscretePt)
  have h1 := ComputableInPolyTime.fst (encList encItem) (encList encDiscretePt)
  have h2 := ComputableInPolyTime.snd (encList encItem) (encList encDiscretePt)
  have hpred : ComputableInPolyTime
      (fun x : (List (Special3SCSetId × DiscretePt) × List DiscretePt) ×
          (Special3SCSetId × DiscretePt) => decide (x.2.2 ∈ x.1.2))
      (encPair encP encItem) encBool :=
    computableInPolyTime_congr
      (ComputableInPolyTime.decide_mem
        (h2.comp (ComputableInPolyTime.fst encP encItem))
        (ComputableInPolyTime.snd encP encItem).snd')
      (fun _ => rfl)
  have hfilt := ComputableInPolyTime.filterWithInput
    (test := fun p pair => decide (pair.2 ∈ p.2)) h1 hpred
  exact computableInPolyTime_congr
    (ComputableInPolyTime.mapWithInput hfilt (ComputableInPolyTime.snd encP encItem).fst')
    (fun _ => rfl)

private theorem computableInPolyTime_recover3SC :
    ComputableInPolyTime (fun p : Special3SCInput × List DiscretePt => recover3SCRaw p.1.1 p.2)
      (encPair encSpecial3SCInput (encList encDiscretePt)) (encList encSpecial3SCSetId) :=
  computableInPolyTime_congr
    (computableInPolyTime_filterMapPairs.comp
      ((computableInPolyTime_recoverPairs.comp
        (ComputableInPolyTime.fst encSpecial3SCInput (encList encDiscretePt))).prod
        (ComputableInPolyTime.snd encSpecial3SCInput (encList encDiscretePt))))
    (fun _ => rfl)

/-! ### Theorem `thm:threeline`: L-reduction and APX-hardness -/

/-- Explicit polynomial-time L-reduction from `Special-3SC` to `Discrete 3-Slope Line Cover`
with `optimumFactor = 1` and `errorFactor = 1`. -/
noncomputable def special3SC_to_3SLC_lReduction :
    LReduction special3SCProblem discrete3SlopeLineCoverProblem where
  mapInstance := special3SCTo3SLC
  recover p := recover3SCRaw p.1.1 p.2
  computableInPolyTime_mapInstance := computableInPolyTime_special3SCTo3SLC
  computableInPolyTime_recover := computableInPolyTime_recover3SC
  optimumFactor := 1
  optimumFactor_pos := Nat.one_pos
  errorFactor := 1
  errorFactor_pos := Nat.one_pos
  feasible_recover a sol hsol := (recover3SCRaw_spec a sol hsol).1
  optimum_bound a := by
    rw [one_mul, special3SC_to_3SLC_optimum_eq]
  error_bound a sol hsol := by
    obtain ⟨_, hlen⟩ := recover3SCRaw_spec a sol hsol
    have hopt := special3SC_to_3SLC_optimum_eq a
    change Nat.dist (recover3SCRaw a.1 sol).length (special3SCProblem.optimum a) ≤
      1 * Nat.dist sol.length (discrete3SlopeLineCoverProblem.optimum (special3SCTo3SLC a))
    rw [one_mul, hlen, hopt]

/-- **Theorem `thm:threeline` (Appendix D)**: Any PTAS for `Discrete 3-Slope Line Cover`
(three parallel slope families with a finite candidate point set) implies a PTAS for
`Special-3SC`. -/
theorem discrete3SlopeLineCover_ptas_implies_special3SC_ptas :
    discrete3SlopeLineCoverProblem.PTAS → special3SCProblem.PTAS :=
  special3SC_to_3SLC_lReduction.ptas

end Papers.arxiv_2605_14499
