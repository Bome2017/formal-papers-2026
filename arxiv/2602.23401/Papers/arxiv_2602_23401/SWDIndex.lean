module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faruk Alpay, Levent Sarioglu,
   "Grammar-Constrained (CFL) Reachability: Subcubic Preprocessing, Indexing Trade-offs, and
   Structured Decoding Semantics", arXiv:2602.23401, https://arxiv.org/abs/2602.23401. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_23401.Defs
public import Papers.arxiv_2602_23401.SatIndex
public import Papers.arxiv_2602_23401.LinIndex
public import Papers.arxiv_2602_23401.WitnessDAG

import CslibFrontier.Foundations.Computability.ContextFreeGrammar
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Prod

/-!
# Shared Witness DAG Index (`SWDIndex`, Theorem 4.1)

This module formalizes Definition 4.2 and Theorem 4.1 (`thm:swd`, `main.tex:492-526`) of Alpay
& Sarioglu (`arXiv:2602.23401`), constructing an `SWDIndex` over a hash-consed `WitnessDAG`
from either `SatIndex` (`W ≤ T`) or `LinIndex` (`W ≤ 2 * T`).

- `SWDIndex`, `SWDIndex.Valid`: global shared witness DAG with per-entry root pointers.
- `swdFromSatIndex`, `swdIndex_from_satIndex_theorem`: Theorem 4.1 for `SatIndex` (`W ≤ T`).
- `swdFromLinIndex`, `swdIndex_from_linIndex_theorem`: Theorem 4.1 for `LinIndex` (`W ≤ 2 * T`).
-/

namespace Papers.arxiv_2602_23401

public section

/-- The Shared Witness DAG index (`SWDIndex`, `main.tex:492-495`): stores Boolean reachability
matrices, a single hash-consed global witness DAG, and per-entry DAG root pointers. -/
@[ext]
structure SWDIndex (N V : Type*) : Type _ where
  /-- Reachability bit matrix `M_A[u, v]`. -/
  matrix : N → V → V → Bool
  /-- Global hash-consed shared witness DAG. -/
  dag : WitnessDAG V
  /-- Root pointer into `dag` for each true entry `M_A[u, v] = true`. -/
  root : N → V → V → Option ℕ

namespace SWDIndex

/-- `O(1)` root-pointer query returning `root S s t`. -/
def queryRoot {N V : Type*} (swd : SWDIndex N V) (S : N) (s t : V) : Option ℕ :=
  swd.root S s t

/-- Elementary step count of `SWDIndex.queryRoot` (`O(1)`). -/
@[expose] def querySteps : ℕ := 1

/-- Number of true entries `T` storing root pointers. -/
noncomputable def rootPointerCount {N V : Type*} [Fintype N] [Fintype V]
    (swd : SWDIndex N V) : ℕ := by
  classical
  exact (Finset.univ.filter fun p : N × V × V ↦ (swd.root p.1 p.2.1 p.2.2).isSome = true).card

/-- Validity invariant for an `SWDIndex`: valid `NoEpsChild` hash-consed DAG, root pointers
aligned with `matrix`, endpoints `(u, v)`, and extracted traces in `L_G(A)`. -/
structure Valid {V T : Type*} (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (swd : SWDIndex g.NT V) : Prop where
  /-- The shared witness DAG is graph-valid. -/
  dag_valid : swd.dag.Valid G
  /-- No `concat` node has an `eps` child (guarantees `≤ 2 * |π| + 1` extraction). -/
  dag_noEps : swd.dag.NoEpsChild
  /-- Root pointer exists iff `M_A[u, v] = true`. -/
  root_isSome_iff : ∀ A u v, (swd.root A u v).isSome = true ↔ swd.matrix A u v = true
  /-- Every root pointer `r` is in bounds with endpoints `(u, v)` and trace in `L_G(A)`. -/
  root_valid : ∀ A u v r, swd.root A u v = some r →
    ∃ hr : r < swd.dag.nodes.length,
      swd.dag.src r hr = u ∧ swd.dag.dst r hr = v ∧
      (swd.dag.extractPath dag_valid r hr).trace ∈ nonterminalLanguage g A

end SWDIndex

/-! ### Helper: insertion sort by `ℕ` key (timestamp order) -/

private def insertByKey {α : Type*} (key : α → ℕ) (x : α) : List α → List α
  | [] => [x]
  | y :: ys => if key x ≤ key y then x :: y :: ys else y :: insertByKey key x ys

private def sortByKey {α : Type*} (key : α → ℕ) : List α → List α
  | [] => []
  | x :: xs => insertByKey key x (sortByKey key xs)

private theorem length_insertByKey {α : Type*} (key : α → ℕ) (x : α) :
    ∀ l : List α, (insertByKey key x l).length = l.length + 1
  | [] => rfl
  | y :: ys => by
    unfold insertByKey; split_ifs
    · rfl
    · simp [length_insertByKey key x ys]

private theorem length_sortByKey {α : Type*} (key : α → ℕ) :
    ∀ l : List α, (sortByKey key l).length = l.length
  | [] => rfl
  | x :: xs => by
    unfold sortByKey
    rw [length_insertByKey, length_sortByKey key xs, List.length_cons]

private theorem mem_insertByKey {α : Type*} (key : α → ℕ) (x z : α) :
    ∀ l : List α, z ∈ insertByKey key x l ↔ z = x ∨ z ∈ l
  | [] => by simp [insertByKey]
  | y :: ys => by
    unfold insertByKey; split_ifs
    · simp [List.mem_cons]
    · simp [List.mem_cons, mem_insertByKey key x z ys]; tauto

private theorem mem_sortByKey {α : Type*} (key : α → ℕ) (z : α) :
    ∀ l : List α, z ∈ sortByKey key l ↔ z ∈ l
  | [] => by simp [sortByKey]
  | x :: xs => by
    unfold sortByKey
    rw [mem_insertByKey, mem_sortByKey key z xs, List.mem_cons]

private theorem pairwise_insertByKey {α : Type*} (key : α → ℕ) (x : α) :
    ∀ {l : List α}, l.Pairwise (fun a b ↦ key a ≤ key b) →
      (insertByKey key x l).Pairwise (fun a b ↦ key a ≤ key b)
  | [], _ => List.pairwise_singleton _ _
  | y :: ys, hp => by
    unfold insertByKey
    split_ifs with hxy
    · rw [List.pairwise_cons] at hp ⊢
      refine ⟨fun z hz ↦ ?_, List.pairwise_cons.mpr hp⟩
      rcases List.mem_cons.mp hz with rfl | hys
      · exact hxy
      · exact le_trans hxy (hp.1 z hys)
    · rw [List.pairwise_cons] at hp ⊢
      refine ⟨fun z hz ↦ ?_, pairwise_insertByKey key x hp.2⟩
      rcases (mem_insertByKey key x z ys).mp hz with rfl | hys
      · omega
      · exact hp.1 z hys

private theorem pairwise_sortByKey {α : Type*} (key : α → ℕ) :
    ∀ l : List α, (sortByKey key l).Pairwise (fun a b ↦ key a ≤ key b)
  | [] => List.Pairwise.nil
  | x :: xs => pairwise_insertByKey key x (pairwise_sortByKey key xs)

/-! ### Theorem 4.1 (`thm:swd`) for `SatIndex` (`W ≤ T`) -/

private def swdSatStep {V : Type*} [DecidableEq V] {N : Type*} [DecidableEq N]
    (idx : SatIndex N V) (st : WitnessDAG V × (N → V → V → Option ℕ))
    (entry : N × V × V) : WitnessDAG V × (N → V → V → Option ℕ) :=
  let (dag, root) := st
  let (A, u, v) := entry
  match idx.witness A u v with
  | none => st
  | some (.term u' v') =>
    let res := dag.intern (.edge u' v') (fun _ _ h ↦ by cases h)
    (res.1, fun X x y ↦ if X = A ∧ x = u ∧ y = v then some res.2 else root X x y)
  | some .eps =>
    let res := dag.intern (.eps u) (fun _ _ h ↦ by cases h)
    (res.1, fun X x y ↦ if X = A ∧ x = u ∧ y = v then some res.2 else root X x y)
  | some (.bin B C m) =>
    match root B u m, root C m v with
    | some rB, some rC =>
      if h : rB < dag.nodes.length ∧ rC < dag.nodes.length then
        let res := dag.smartConcat rB rC h.1 h.2
        (res.1, fun X x y ↦ if X = A ∧ x = u ∧ y = v then some res.2 else root X x y)
      else st
    | _, _ => st

/-- Build an `SWDIndex` from any valid `SatIndex` by interning witnesses in timestamp order
(`main.tex:508-513`), creating at most `1` DAG node per true entry (`W ≤ T`). -/
noncomputable def swdFromSatIndex {V : Type*} [Fintype V] [DecidableEq V]
    {N : Type*} [Fintype N] [DecidableEq N] (idx : SatIndex N V) : SWDIndex N V := by
  classical
  let trueEntries : List (N × V × V) :=
    (Finset.univ.filter fun p : N × V × V ↦ idx.matrix p.1 p.2.1 p.2.2 = true).toList
  let sorted := sortByKey (fun p : N × V × V ↦ (idx.timestamp p.1 p.2.1 p.2.2).getD 0) trueEntries
  let final := sorted.foldl (swdSatStep idx) (WitnessDAG.empty V, fun _ _ _ ↦ none)
  exact { matrix := idx.matrix, dag := final.1, root := final.2 }

private structure FoldInv {V T : Type*} (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    (done : List (g.NT × V × V))
    (st : WitnessDAG V × (g.NT → V → V → Option ℕ)) : Prop where
  dag_valid : st.1.Valid G
  dag_noEps : st.1.NoEpsChild
  root_dom : ∀ A u v, (st.2 A u v).isSome = true ↔ (A, u, v) ∈ done
  root_ok : ∀ A u v r, st.2 A u v = some r →
    ∃ hr : r < st.1.nodes.length,
      st.1.src r hr = u ∧ st.1.dst r hr = v ∧
      (st.1.extractPath dag_valid r hr).trace ∈ nonterminalLanguage g A

private theorem swdSatFold_inv {V T : Type*} [DecidableEq V] {G : LabeledDigraph V T}
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {idx : SatIndex g.NT V}
    (hval : SatIndexValid G g idx) :
    ∀ (rem done : List (g.NT × V × V)) (st : WitnessDAG V × (g.NT → V → V → Option ℕ)),
      (∀ p ∈ rem, idx.matrix p.1 p.2.1 p.2.2 = true) →
      (∀ p, idx.matrix p.1 p.2.1 p.2.2 = true → p ∈ done ∨ p ∈ rem) →
      rem.Pairwise (fun p q ↦
        (idx.timestamp p.1 p.2.1 p.2.2).getD 0 ≤ (idx.timestamp q.1 q.2.1 q.2.2).getD 0) →
      (∀ p ∈ done, ∀ q ∈ rem,
        (idx.timestamp p.1 p.2.1 p.2.2).getD 0 ≤ (idx.timestamp q.1 q.2.1 q.2.2).getD 0) →
      FoldInv G g done st →
      let fin := rem.foldl (swdSatStep idx) st
      FoldInv G g (rem ++ done) fin ∧ fin.1.size ≤ st.1.size + rem.length
  | [], done, st, _, _, _, _, hinv => ⟨hinv, by simp⟩
  | p :: rest, done, st, hrem_t, hcov, hpair, hdone_le, hinv => by
    rcases p with ⟨A, u, v⟩
    have hA_true : idx.matrix A u v = true := hrem_t (A, u, v) List.mem_cons_self
    have hw_some : (idx.witness A u v).isSome = true := (hval.witness_isSome_iff A u v).mpr hA_true
    have ht_some : (idx.timestamp A u v).isSome = true :=
      (hval.timestamp_isSome_iff A u v).mpr hA_true
    have hpair_hd : ∀ q ∈ rest,
        (idx.timestamp A u v).getD 0 ≤ (idx.timestamp q.1 q.2.1 q.2.2).getD 0 :=
      (List.pairwise_cons.mp hpair).1
    have hpair_tl := (List.pairwise_cons.mp hpair).2
    have hstep_ok : FoldInv G g ((A, u, v) :: done) (swdSatStep idx st (A, u, v)) ∧
        (swdSatStep idx st (A, u, v)).1.size ≤ st.1.size + 1 := by
      unfold swdSatStep
      dsimp only
      cases hw : idx.witness A u v with
      | none => exact absurd hw (by simp [hw] at hw_some)
      | some w =>
        have hvw := hval.witness_valid A u v w hw
        cases w with
        | term u' v' =>
          dsimp only
          rcases hvw with ⟨hu', hv', a, he, hr_rule⟩
          subst hu' hv'
          obtain ⟨hval', hneps', hpre, hsz, hri, hsrc, hdst, htr⟩ :=
            WitnessDAG.intern_edge_valid hinv.dag_valid hinv.dag_noEps he
          refine ⟨⟨hval', hneps', ?_, ?_⟩, hsz⟩
          · intro X x y; dsimp only
            by_cases h : X = A ∧ x = u' ∧ y = v'
            · rcases h with ⟨rfl, rfl, rfl⟩; simp
            · simp only [h, ↓reduceIte, List.mem_cons, Prod.mk.injEq, false_or]
              exact hinv.root_dom X x y
          · intro X x y r hr_eq; dsimp only at hr_eq
            split_ifs at hr_eq with heq
            · rcases heq with ⟨rfl, rfl, rfl⟩
              have hr_val := Option.some.inj hr_eq; subst hr_val
              refine ⟨hri, hsrc, hdst, ?_⟩
              rw [htr, mem_nonterminalLanguage_iff]
              exact ContextFreeGrammar.Produces.single
                (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr_rule, rfl, rfl⟩)
            · obtain ⟨hr0, hs0, hd0, htr0⟩ := hinv.root_ok X x y r hr_eq
              refine ⟨Nat.lt_of_lt_of_le hr0 hpre.length_le,
                (WitnessDAG.src_prefix hpre r hr0).trans hs0,
                (WitnessDAG.dst_prefix hpre r hr0).trans hd0, ?_⟩
              rwa [WitnessDAG.trace_extractPath_prefix hinv.dag_valid hval' hpre r hr0]
        | eps =>
          dsimp only
          rcases hvw with ⟨hA, huv, hr_rule⟩
          subst hA huv
          obtain ⟨hval', hneps', hpre, hsz, hri, hsrc, hdst, htr⟩ :=
            WitnessDAG.intern_eps_valid hinv.dag_valid hinv.dag_noEps u
          refine ⟨⟨hval', hneps', ?_, ?_⟩, hsz⟩
          · intro X x y; dsimp only
            by_cases h : X = g.initial ∧ x = u ∧ y = u
            · rcases h with ⟨rfl, rfl, rfl⟩; simp
            · simp only [h, ↓reduceIte, List.mem_cons, Prod.mk.injEq, false_or]
              exact hinv.root_dom X x y
          · intro X x y r hr_eq; dsimp only at hr_eq
            split_ifs at hr_eq with heq
            · rcases heq with ⟨rfl, rfl, rfl⟩
              have hr_val := Option.some.inj hr_eq; subst hr_val
              refine ⟨hri, hsrc, hdst, ?_⟩
              rw [htr, mem_nonterminalLanguage_iff]
              exact ContextFreeGrammar.Produces.single
                (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr_rule, rfl, rfl⟩)
            · obtain ⟨hr0, hs0, hd0, htr0⟩ := hinv.root_ok X x y r hr_eq
              refine ⟨Nat.lt_of_lt_of_le hr0 hpre.length_le,
                (WitnessDAG.src_prefix hpre r hr0).trans hs0,
                (WitnessDAG.dst_prefix hpre r hr0).trans hd0, ?_⟩
              rwa [WitnessDAG.trace_extractPath_prefix hinv.dag_valid hval' hpre r hr0]
        | bin B C m =>
          dsimp only
          rcases hvw with ⟨hr_rule, hB, hC, hts⟩
          have htB_some := (hval.timestamp_isSome_iff B u m).mpr hB
          have htC_some := (hval.timestamp_isSome_iff C m v).mpr hC
          cases htA : idx.timestamp A u v with
          | none => exact absurd htA (by simp [htA] at ht_some)
          | some tA =>
            cases htB : idx.timestamp B u m with
            | none => exact absurd htB (by simp [htB] at htB_some)
            | some tB =>
              cases htC : idx.timestamp C m v with
              | none => exact absurd htC (by simp [htC] at htC_some)
              | some tC =>
                have hlt := hts tA tB tC htA htB htC
                have hB_done : (B, u, m) ∈ done := by
                  rcases hcov (B, u, m) hB with hd | hr_in
                  · exact hd
                  · exfalso
                    rcases List.mem_cons.mp hr_in with heq | hrest
                    · cases heq; rw [htA] at htB; cases htB; omega
                    · have hle := hpair_hd (B, u, m) hrest
                      simp only [htA, htB, Option.getD_some] at hle; omega
                have hC_done : (C, m, v) ∈ done := by
                  rcases hcov (C, m, v) hC with hd | hr_in
                  · exact hd
                  · exfalso
                    rcases List.mem_cons.mp hr_in with heq | hrest
                    · cases heq; rw [htA] at htC; cases htC; omega
                    · have hle := hpair_hd (C, m, v) hrest
                      simp only [htA, htC, Option.getD_some] at hle; omega
                have hrB_some := (hinv.root_dom B u m).mpr hB_done
                have hrC_some := (hinv.root_dom C m v).mpr hC_done
                cases hrB : st.2 B u m with
                | none => exact absurd hrB (by simp [hrB] at hrB_some)
                | some rB =>
                  cases hrC : st.2 C m v with
                  | none => exact absurd hrC (by simp [hrC] at hrC_some)
                  | some rC =>
                    dsimp only
                    obtain ⟨hrB_lt, hB_src, hB_dst, hB_tr⟩ := hinv.root_ok B u m rB hrB
                    obtain ⟨hrC_lt, hC_src, hC_dst, hC_tr⟩ := hinv.root_ok C m v rC hrC
                    have hcond : rB < st.1.nodes.length ∧ rC < st.1.nodes.length :=
                      ⟨hrB_lt, hrC_lt⟩
                    rw [dite_eq_left_of_eq_true (eq_true hcond)]
                    obtain ⟨hval', hneps', hpre, hsz, hri, hsrc, hdst, htr⟩ :=
                      WitnessDAG.smartConcat_valid hinv.dag_valid hinv.dag_noEps hrB_lt hrC_lt
                        (hB_dst.trans hC_src.symm)
                    refine ⟨⟨hval', hneps', ?_, ?_⟩, hsz⟩
                    · intro X x y; dsimp only
                      by_cases h : X = A ∧ x = u ∧ y = v
                      · rcases h with ⟨rfl, rfl, rfl⟩; simp
                      · simp only [h, ↓reduceIte, List.mem_cons, Prod.mk.injEq, false_or]
                        exact hinv.root_dom X x y
                    · intro X x y r hr_eq; dsimp only at hr_eq
                      split_ifs at hr_eq with heq
                      · rcases heq with ⟨rfl, rfl, rfl⟩
                        have hr_val := Option.some.inj hr_eq; subst hr_val
                        refine ⟨hri, hsrc.trans hB_src, hdst.trans hC_dst, ?_⟩
                        rw [htr, mem_nonterminalLanguage_iff, List.map_append]
                        have hprod : g.Produces [.nonterminal X]
                            ([.nonterminal B] ++ [.nonterminal C]) :=
                          ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr_rule, rfl, rfl⟩
                        exact hprod.trans_derives (ContextFreeGrammar.Derives.append
                          ((mem_nonterminalLanguage_iff g B _).mp hB_tr)
                          ((mem_nonterminalLanguage_iff g C _).mp hC_tr))
                      · obtain ⟨hr0, hs0, hd0, htr0⟩ := hinv.root_ok X x y r hr_eq
                        refine ⟨Nat.lt_of_lt_of_le hr0 hpre.length_le,
                          (WitnessDAG.src_prefix hpre r hr0).trans hs0,
                          (WitnessDAG.dst_prefix hpre r hr0).trans hd0, ?_⟩
                        rwa [WitnessDAG.trace_extractPath_prefix hinv.dag_valid hval' hpre r hr0]
    obtain ⟨hinv1, hsz1⟩ := hstep_ok
    have hrec := swdSatFold_inv hval rest ((A, u, v) :: done) (swdSatStep idx st (A, u, v))
      (fun q hq ↦ hrem_t q (List.mem_cons_of_mem _ hq))
      (fun q hq ↦ by
        rcases hcov q hq with hd | hrm
        · exact Or.inl (List.mem_cons_of_mem _ hd)
        · rcases List.mem_cons.mp hrm with rfl | hrest
          · exact Or.inl List.mem_cons_self
          · exact Or.inr hrest)
      hpair_tl
      (fun p hp q hq ↦ by
        rcases List.mem_cons.mp hp with rfl | hdone
        · exact hpair_hd q hq
        · exact hdone_le p hdone q (List.mem_cons_of_mem _ hq))
      hinv1
    refine ⟨?_, ?_⟩
    · have hdom' : ∀ X x y,
          ((rest.foldl (swdSatStep idx) (swdSatStep idx st (A, u, v))).2 X x y).isSome = true ↔
            (X, x, y) ∈ (A, u, v) :: rest ++ done := by
        intro X x y
        rw [hrec.1.root_dom X x y]
        simp only [List.mem_append, List.mem_cons]; tauto
      exact ⟨hrec.1.dag_valid, hrec.1.dag_noEps, hdom', hrec.1.root_ok⟩
    · simp only [List.foldl_cons, List.length_cons]
      omega

/-- **Theorem 4.1 (`thm:swd`, `main.tex:497-526`) for `SatIndex`**: `swdFromSatIndex` produces
a valid `SWDIndex` with `T` root pointers, hash-consed witness DAG of size `W ≤ T`, `O(1)`
root-pointer query, explicit path extraction in `≤ 2 * |π| + 1` steps, and compressed SLP
emission of size `|D_r|` generating `{(extractPath r).trace}` in `|D_r|` steps. -/
theorem swdIndex_from_satIndex_theorem {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] {idx : SatIndex g.NT V}
    (hval : SatIndexValid G g idx) :
    let swd := swdFromSatIndex idx
    ∃ (hswd : swd.Valid G g),
      swd.matrix = idx.matrix ∧
      swd.rootPointerCount = idx.trueCount ∧
      swd.dag.size ≤ idx.trueCount ∧
      swd.dag.nodes.Nodup ∧
      SWDIndex.querySteps = 1 ∧
      (∀ A u v r, swd.root A u v = some r →
        ∃ hr : r < swd.dag.nodes.length,
          swd.dag.src r hr = u ∧ swd.dag.dst r hr = v ∧
          (swd.dag.extractPath hswd.dag_valid r hr).trace ∈ nonterminalLanguage g A ∧
          swd.dag.extractSteps hswd.dag_valid r hr ≤
            2 * (swd.dag.extractPath hswd.dag_valid r hr).length + 1 ∧
          numProductions (swd.dag.emitSLP G hswd.dag_valid r hr) =
            (swd.dag.reachableNodes r hr).card ∧
          swd.dag.emitSLPSteps r hr = (swd.dag.reachableNodes r hr).card ∧
          (swd.dag.emitSLP G hswd.dag_valid r hr).language =
            {(swd.dag.extractPath hswd.dag_valid r hr).trace}) := by
  classical
  unfold swdFromSatIndex
  dsimp only
  set trueEntries : List (g.NT × V × V) :=
    (Finset.univ.filter fun p : g.NT × V × V ↦ idx.matrix p.1 p.2.1 p.2.2 = true).toList
  set key : g.NT × V × V → ℕ := fun p ↦ (idx.timestamp p.1 p.2.1 p.2.2).getD 0
  set sorted := sortByKey key trueEntries
  have hinv0 : FoldInv G g [] (WitnessDAG.empty V, fun _ _ _ ↦ none) :=
    ⟨WitnessDAG.empty_valid G, WitnessDAG.empty_noEpsChild V,
     by simp, fun _ _ _ _ h ↦ by cases h⟩
  obtain ⟨hinvf, hszf⟩ := swdSatFold_inv hval sorted [] (WitnessDAG.empty V, fun _ _ _ ↦ none)
    (fun p hp ↦ by
      have hm := (mem_sortByKey key p trueEntries).mp hp
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hm)).2)
    (fun p hp ↦ Or.inr ((mem_sortByKey key p trueEntries).mpr
      (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))))
    (pairwise_sortByKey key trueEntries)
    (fun _ h ↦ by cases h)
    hinv0
  have hdom : ∀ A u v,
      ((sorted.foldl (swdSatStep idx) (WitnessDAG.empty V, fun _ _ _ ↦ none)).2 A u v).isSome =
        true ↔ idx.matrix A u v = true := by
    intro A u v
    rw [hinvf.root_dom A u v, List.append_nil, mem_sortByKey, Finset.mem_toList,
      Finset.mem_filter]
    simp
  have hswd : SWDIndex.Valid G g
      { matrix := idx.matrix
        dag := (sorted.foldl (swdSatStep idx) (WitnessDAG.empty V, fun _ _ _ ↦ none)).1
        root := (sorted.foldl (swdSatStep idx) (WitnessDAG.empty V, fun _ _ _ ↦ none)).2 } :=
    ⟨hinvf.dag_valid, hinvf.dag_noEps, hdom, hinvf.root_ok⟩
  have htrue_card :
      (Finset.univ.filter fun p : g.NT × V × V ↦ idx.matrix p.1 p.2.1 p.2.2 = true).card =
        idx.trueCount := by
    rw [← Finset.card_range idx.trueCount]
    refine Finset.card_bij (fun p _ ↦ (idx.timestamp p.1 p.2.1 p.2.2).getD 0) ?_ ?_ ?_
    · intro p hp
      have hm := (Finset.mem_filter.mp hp).2
      have hts := (hval.timestamp_isSome_iff p.1 p.2.1 p.2.2).mpr hm
      cases ht : idx.timestamp p.1 p.2.1 p.2.2 with
      | none => simp [ht] at hts
      | some t =>
        simp only [Option.getD_some, Finset.mem_range]
        exact hval.timestamp_lt p.1 p.2.1 p.2.2 t ht
    · intro p₁ hp₁ p₂ hp₂ heq
      have hts₁ := (hval.timestamp_isSome_iff p₁.1 p₁.2.1 p₁.2.2).mpr (Finset.mem_filter.mp hp₁).2
      have hts₂ := (hval.timestamp_isSome_iff p₂.1 p₂.2.1 p₂.2.2).mpr (Finset.mem_filter.mp hp₂).2
      cases ht₁ : idx.timestamp p₁.1 p₁.2.1 p₁.2.2 with
      | none => simp [ht₁] at hts₁
      | some t₁ =>
        cases ht₂ : idx.timestamp p₂.1 p₂.2.1 p₂.2.2 with
        | none => simp [ht₂] at hts₂
        | some t₂ =>
          simp only [ht₁, ht₂, Option.getD_some] at heq
          subst heq
          obtain ⟨h1, h2, h3⟩ := hval.timestamp_inj _ _ _ _ _ _ t₁ ht₁ ht₂
          rcases p₁ with ⟨A₁, u₁, v₁⟩; rcases p₂ with ⟨A₂, u₂, v₂⟩
          dsimp only at h1 h2 h3; subst h1 h2 h3; rfl
    · intro t ht
      obtain ⟨A, u, v, hts⟩ := hval.exists_of_lt_trueCount t (Finset.mem_range.mp ht)
      have hm : idx.matrix A u v = true :=
        (hval.timestamp_isSome_iff A u v).mp (by simp [hts])
      exact ⟨(A, u, v), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩, by simp [hts]⟩
  refine ⟨hswd, rfl, ?_, ?_, WitnessDAG.nodup _, rfl, ?_⟩
  · unfold SWDIndex.rootPointerCount
    dsimp only
    rw [← htrue_card]
    congr 1; ext p; simp [hdom]
  · have hlen : sorted.length = idx.trueCount := by
      dsimp only [sorted, trueEntries]; rw [length_sortByKey, Finset.length_toList, htrue_card]
    dsimp only at hszf
    rw [WitnessDAG.size_empty] at hszf
    omega
  · intro A u v r hr_eq
    obtain ⟨hr, hsrc, hdst, htr⟩ := hswd.root_valid A u v r hr_eq
    exact ⟨hr, hsrc, hdst, htr,
      WitnessDAG.extractSteps_le hswd.dag_valid hswd.dag_noEps r hr,
      WitnessDAG.emitSLP_numProductions G _ hswd.dag_valid r hr,
      rfl,
      WitnessDAG.emitSLP_language G _ hswd.dag_valid r hr⟩

/-! ### Theorem 4.1 (`thm:swd`) for `LinIndex` (`W ≤ 2 * T`) -/

private def swdLinStep {V T : Type*} [DecidableEq V] {N : Type*} [DecidableEq N]
    (idx : LinIndex N T V) (st : WitnessDAG V × (N → V → V → Option ℕ))
    (entry : N × V × V) : WitnessDAG V × (N → V → V → Option ℕ) :=
  let (dag, root) := st
  let (A, u, v) := entry
  match idx.witness A u v with
  | none => st
  | some (.term u' v') =>
    let res := dag.intern (.edge u' v') (fun _ _ h ↦ by cases h)
    (res.1, fun X x y ↦ if X = A ∧ x = u ∧ y = v then some res.2 else root X x y)
  | some .eps =>
    let res := dag.intern (.eps u) (fun _ _ h ↦ by cases h)
    (res.1, fun X x y ↦ if X = A ∧ x = u ∧ y = v then some res.2 else root X x y)
  | some (.linL _ u' x B) =>
    match root B x v with
    | some rB =>
      let resE := dag.intern (.edge u' x) (fun _ _ h ↦ by cases h)
      if h : resE.2 < resE.1.nodes.length ∧ rB < resE.1.nodes.length then
        let res := resE.1.smartConcat resE.2 rB h.1 h.2
        (res.1, fun X x y ↦ if X = A ∧ x = u ∧ y = v then some res.2 else root X x y)
      else st
    | none => st
  | some (.linR B _ x w') =>
    match root B u x with
    | some rB =>
      let resE := dag.intern (.edge x w') (fun _ _ h ↦ by cases h)
      if h : rB < resE.1.nodes.length ∧ resE.2 < resE.1.nodes.length then
        let res := resE.1.smartConcat rB resE.2 h.1 h.2
        (res.1, fun X x y ↦ if X = A ∧ x = u ∧ y = v then some res.2 else root X x y)
      else st
    | none => st

/-- Build an `SWDIndex` from any valid `LinIndex` by interning witnesses in timestamp order
(`main.tex:508-513`), creating at most `2` DAG nodes per true entry (`W ≤ 2 * T`). -/
noncomputable def swdFromLinIndex {V T : Type*} [Fintype V] [DecidableEq V]
    {N : Type*} [Fintype N] [DecidableEq N] (idx : LinIndex N T V) : SWDIndex N V := by
  classical
  let trueEntries : List (N × V × V) :=
    (Finset.univ.filter fun p : N × V × V ↦ idx.matrix p.1 p.2.1 p.2.2 = true).toList
  let sorted := sortByKey (fun p : N × V × V ↦ (idx.timestamp p.1 p.2.1 p.2.2).getD 0) trueEntries
  let final := sorted.foldl (swdLinStep idx) (WitnessDAG.empty V, fun _ _ _ ↦ none)
  exact { matrix := idx.matrix, dag := final.1, root := final.2 }

private theorem swdLinFold_inv {V T : Type*} [DecidableEq V] {G : LabeledDigraph V T}
    {g : ContextFreeGrammar T} [DecidableEq g.NT] {idx : LinIndex g.NT T V}
    (hval : LinIndexValid G g idx) :
    ∀ (rem done : List (g.NT × V × V)) (st : WitnessDAG V × (g.NT → V → V → Option ℕ)),
      (∀ p ∈ rem, idx.matrix p.1 p.2.1 p.2.2 = true) →
      (∀ p, idx.matrix p.1 p.2.1 p.2.2 = true → p ∈ done ∨ p ∈ rem) →
      rem.Pairwise (fun p q ↦
        (idx.timestamp p.1 p.2.1 p.2.2).getD 0 ≤ (idx.timestamp q.1 q.2.1 q.2.2).getD 0) →
      (∀ p ∈ done, ∀ q ∈ rem,
        (idx.timestamp p.1 p.2.1 p.2.2).getD 0 ≤ (idx.timestamp q.1 q.2.1 q.2.2).getD 0) →
      FoldInv G g done st →
      let fin := rem.foldl (swdLinStep idx) st
      FoldInv G g (rem ++ done) fin ∧ fin.1.size ≤ st.1.size + 2 * rem.length
  | [], done, st, _, _, _, _, hinv => ⟨hinv, by simp⟩
  | p :: rest, done, st, hrem_t, hcov, hpair, hdone_le, hinv => by
    rcases p with ⟨A, u, v⟩
    have hA_true : idx.matrix A u v = true := hrem_t (A, u, v) List.mem_cons_self
    have hw_some : (idx.witness A u v).isSome = true := (hval.witness_isSome_iff A u v).mpr hA_true
    have ht_some : (idx.timestamp A u v).isSome = true :=
      (hval.timestamp_isSome_iff A u v).mpr hA_true
    have hpair_hd : ∀ q ∈ rest,
        (idx.timestamp A u v).getD 0 ≤ (idx.timestamp q.1 q.2.1 q.2.2).getD 0 :=
      (List.pairwise_cons.mp hpair).1
    have hpair_tl := (List.pairwise_cons.mp hpair).2
    have hstep_ok : FoldInv G g ((A, u, v) :: done) (swdLinStep idx st (A, u, v)) ∧
        (swdLinStep idx st (A, u, v)).1.size ≤ st.1.size + 2 := by
      unfold swdLinStep
      dsimp only
      cases hw : idx.witness A u v with
      | none => exact absurd hw (by simp [hw] at hw_some)
      | some w =>
        have hvw := hval.witness_valid A u v w hw
        cases w with
        | term u' v' =>
          dsimp only
          rcases hvw with ⟨hu', hv', a, he, hr_rule⟩
          subst hu' hv'
          obtain ⟨hval', hneps', hpre, hsz, hri, hsrc, hdst, htr⟩ :=
            WitnessDAG.intern_edge_valid hinv.dag_valid hinv.dag_noEps he
          refine ⟨⟨hval', hneps', ?_, ?_⟩, by omega⟩
          · intro X x y; dsimp only
            by_cases h : X = A ∧ x = u' ∧ y = v'
            · rcases h with ⟨rfl, rfl, rfl⟩; simp
            · simp only [h, ↓reduceIte, List.mem_cons, Prod.mk.injEq, false_or]
              exact hinv.root_dom X x y
          · intro X x y r hr_eq; dsimp only at hr_eq
            split_ifs at hr_eq with heq
            · rcases heq with ⟨rfl, rfl, rfl⟩
              have hr_val := Option.some.inj hr_eq; subst hr_val
              refine ⟨hri, hsrc, hdst, ?_⟩
              rw [htr, mem_nonterminalLanguage_iff]
              exact ContextFreeGrammar.Produces.single
                (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr_rule, rfl, rfl⟩)
            · obtain ⟨hr0, hs0, hd0, htr0⟩ := hinv.root_ok X x y r hr_eq
              refine ⟨Nat.lt_of_lt_of_le hr0 hpre.length_le,
                (WitnessDAG.src_prefix hpre r hr0).trans hs0,
                (WitnessDAG.dst_prefix hpre r hr0).trans hd0, ?_⟩
              rwa [WitnessDAG.trace_extractPath_prefix hinv.dag_valid hval' hpre r hr0]
        | eps =>
          dsimp only
          rcases hvw with ⟨hA, huv, hr_rule⟩
          subst hA huv
          obtain ⟨hval', hneps', hpre, hsz, hri, hsrc, hdst, htr⟩ :=
            WitnessDAG.intern_eps_valid hinv.dag_valid hinv.dag_noEps u
          refine ⟨⟨hval', hneps', ?_, ?_⟩, by omega⟩
          · intro X x y; dsimp only
            by_cases h : X = g.initial ∧ x = u ∧ y = u
            · rcases h with ⟨rfl, rfl, rfl⟩; simp
            · simp only [h, ↓reduceIte, List.mem_cons, Prod.mk.injEq, false_or]
              exact hinv.root_dom X x y
          · intro X x y r hr_eq; dsimp only at hr_eq
            split_ifs at hr_eq with heq
            · rcases heq with ⟨rfl, rfl, rfl⟩
              have hr_val := Option.some.inj hr_eq; subst hr_val
              refine ⟨hri, hsrc, hdst, ?_⟩
              rw [htr, mem_nonterminalLanguage_iff]
              exact ContextFreeGrammar.Produces.single
                (ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr_rule, rfl, rfl⟩)
            · obtain ⟨hr0, hs0, hd0, htr0⟩ := hinv.root_ok X x y r hr_eq
              refine ⟨Nat.lt_of_lt_of_le hr0 hpre.length_le,
                (WitnessDAG.src_prefix hpre r hr0).trans hs0,
                (WitnessDAG.dst_prefix hpre r hr0).trans hd0, ?_⟩
              rwa [WitnessDAG.trace_extractPath_prefix hinv.dag_valid hval' hpre r hr0]
        | linL a u' x B =>
          dsimp only
          rcases hvw with ⟨hu', he, hr_rule, hB, hts⟩
          subst hu'
          have htB_some := (hval.timestamp_isSome_iff B x v).mpr hB
          cases htA : idx.timestamp A u' v with
          | none => exact absurd htA (by simp [htA] at ht_some)
          | some tA =>
            cases htB : idx.timestamp B x v with
            | none => exact absurd htB (by simp [htB] at htB_some)
            | some tB =>
              have hlt := hts tA tB htA htB
              have hB_done : (B, x, v) ∈ done := by
                rcases hcov (B, x, v) hB with hd | hr_in
                · exact hd
                · exfalso
                  rcases List.mem_cons.mp hr_in with heq | hrest
                  · cases heq; rw [htA] at htB; cases htB; omega
                  · have hle := hpair_hd (B, x, v) hrest
                    simp only [htA, htB, Option.getD_some] at hle; omega
              have hrB_some := (hinv.root_dom B x v).mpr hB_done
              cases hrB : st.2 B x v with
              | none => exact absurd hrB (by simp [hrB] at hrB_some)
              | some rB =>
                dsimp only
                obtain ⟨hrB_lt, hB_src, hB_dst, hB_tr⟩ := hinv.root_ok B x v rB hrB
                obtain ⟨hvalE, hnepsE, hpreE, hszE, hrE_lt, hE_src, hE_dst, hE_tr⟩ :=
                  WitnessDAG.intern_edge_valid hinv.dag_valid hinv.dag_noEps he
                have hrB_ltE : rB < (st.1.intern (.edge u' x) _).1.nodes.length :=
                  Nat.lt_of_lt_of_le hrB_lt hpreE.length_le
                have hcond : (st.1.intern (.edge u' x) _).2 <
                    (st.1.intern (.edge u' x) _).1.nodes.length ∧
                    rB < (st.1.intern (.edge u' x) _).1.nodes.length := ⟨hrE_lt, hrB_ltE⟩
                rw [dite_eq_left_of_eq_true (eq_true hcond)]
                have hmid : (st.1.intern (.edge u' x) _).1.dst _ hrE_lt =
                    (st.1.intern (.edge u' x) _).1.src rB hrB_ltE := by
                  rw [hE_dst, WitnessDAG.src_prefix hpreE rB hrB_lt, hB_src]
                obtain ⟨hval', hneps', hpre', hsz', hri, hsrc, hdst, htr⟩ :=
                  WitnessDAG.smartConcat_valid hvalE hnepsE hrE_lt hrB_ltE hmid
                have hpreTot := hpreE.trans hpre'
                refine ⟨⟨hval', hneps', ?_, ?_⟩, by dsimp only; omega⟩
                · intro X y z; dsimp only
                  by_cases h : X = A ∧ y = u' ∧ z = v
                  · rcases h with ⟨rfl, rfl, rfl⟩; simp
                  · simp only [h, ↓reduceIte, List.mem_cons, Prod.mk.injEq, false_or]
                    exact hinv.root_dom X y z
                · intro X y z r hr_eq; dsimp only at hr_eq
                  split_ifs at hr_eq with heq
                  · rcases heq with ⟨rfl, rfl, rfl⟩
                    have hr_val := Option.some.inj hr_eq; subst hr_val
                    refine ⟨hri, hsrc.trans hE_src,
                      hdst.trans ((WitnessDAG.dst_prefix hpreE rB hrB_lt).trans hB_dst), ?_⟩
                    rw [htr, hE_tr,
                      WitnessDAG.trace_extractPath_prefix hinv.dag_valid hvalE hpreE rB hrB_lt,
                      mem_nonterminalLanguage_iff, List.map_append]
                    have hprod : g.Produces [.nonterminal X] ([.terminal a] ++ [.nonterminal B]) :=
                      ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr_rule, rfl, rfl⟩
                    exact hprod.trans_derives (ContextFreeGrammar.Derives.append (.refl _)
                      ((mem_nonterminalLanguage_iff g B _).mp hB_tr))
                  · obtain ⟨hr0, hs0, hd0, htr0⟩ := hinv.root_ok X y z r hr_eq
                    refine ⟨Nat.lt_of_lt_of_le hr0 hpreTot.length_le,
                      (WitnessDAG.src_prefix hpreTot r hr0).trans hs0,
                      (WitnessDAG.dst_prefix hpreTot r hr0).trans hd0, ?_⟩
                    rwa [WitnessDAG.trace_extractPath_prefix hinv.dag_valid hval' hpreTot r hr0]
        | linR B a x w' =>
          dsimp only
          rcases hvw with ⟨hw', he, hr_rule, hB, hts⟩
          subst hw'
          have htB_some := (hval.timestamp_isSome_iff B u x).mpr hB
          cases htA : idx.timestamp A u w' with
          | none => exact absurd htA (by simp [htA] at ht_some)
          | some tA =>
            cases htB : idx.timestamp B u x with
            | none => exact absurd htB (by simp [htB] at htB_some)
            | some tB =>
              have hlt := hts tA tB htA htB
              have hB_done : (B, u, x) ∈ done := by
                rcases hcov (B, u, x) hB with hd | hr_in
                · exact hd
                · exfalso
                  rcases List.mem_cons.mp hr_in with heq | hrest
                  · cases heq; rw [htA] at htB; cases htB; omega
                  · have hle := hpair_hd (B, u, x) hrest
                    simp only [htA, htB, Option.getD_some] at hle; omega
              have hrB_some := (hinv.root_dom B u x).mpr hB_done
              cases hrB : st.2 B u x with
              | none => exact absurd hrB (by simp [hrB] at hrB_some)
              | some rB =>
                dsimp only
                obtain ⟨hrB_lt, hB_src, hB_dst, hB_tr⟩ := hinv.root_ok B u x rB hrB
                obtain ⟨hvalE, hnepsE, hpreE, hszE, hrE_lt, hE_src, hE_dst, hE_tr⟩ :=
                  WitnessDAG.intern_edge_valid hinv.dag_valid hinv.dag_noEps he
                have hrB_ltE : rB < (st.1.intern (.edge x w') _).1.nodes.length :=
                  Nat.lt_of_lt_of_le hrB_lt hpreE.length_le
                have hcond : rB < (st.1.intern (.edge x w') _).1.nodes.length ∧
                    (st.1.intern (.edge x w') _).2 <
                    (st.1.intern (.edge x w') _).1.nodes.length := ⟨hrB_ltE, hrE_lt⟩
                rw [dite_eq_left_of_eq_true (eq_true hcond)]
                have hmid : (st.1.intern (.edge x w') _).1.dst rB hrB_ltE =
                    (st.1.intern (.edge x w') _).1.src _ hrE_lt := by
                  rw [WitnessDAG.dst_prefix hpreE rB hrB_lt, hB_dst, hE_src]
                obtain ⟨hval', hneps', hpre', hsz', hri, hsrc, hdst, htr⟩ :=
                  WitnessDAG.smartConcat_valid hvalE hnepsE hrB_ltE hrE_lt hmid
                have hpreTot := hpreE.trans hpre'
                refine ⟨⟨hval', hneps', ?_, ?_⟩, by dsimp only; omega⟩
                · intro X y z; dsimp only
                  by_cases h : X = A ∧ y = u ∧ z = w'
                  · rcases h with ⟨rfl, rfl, rfl⟩; simp
                  · simp only [h, ↓reduceIte, List.mem_cons, Prod.mk.injEq, false_or]
                    exact hinv.root_dom X y z
                · intro X y z r hr_eq; dsimp only at hr_eq
                  split_ifs at hr_eq with heq
                  · rcases heq with ⟨rfl, rfl, rfl⟩
                    have hr_val := Option.some.inj hr_eq; subst hr_val
                    refine ⟨hri,
                      hsrc.trans ((WitnessDAG.src_prefix hpreE rB hrB_lt).trans hB_src),
                      hdst.trans hE_dst, ?_⟩
                    rw [htr, hE_tr,
                      WitnessDAG.trace_extractPath_prefix hinv.dag_valid hvalE hpreE rB hrB_lt,
                      mem_nonterminalLanguage_iff, List.map_append]
                    have hprod : g.Produces [.nonterminal X] ([.nonterminal B] ++ [.terminal a]) :=
                      ContextFreeGrammar.produces_nonterminal_iff.mpr ⟨_, hr_rule, rfl, rfl⟩
                    exact hprod.trans_derives (ContextFreeGrammar.Derives.append
                      ((mem_nonterminalLanguage_iff g B _).mp hB_tr) (.refl _))
                  · obtain ⟨hr0, hs0, hd0, htr0⟩ := hinv.root_ok X y z r hr_eq
                    refine ⟨Nat.lt_of_lt_of_le hr0 hpreTot.length_le,
                      (WitnessDAG.src_prefix hpreTot r hr0).trans hs0,
                      (WitnessDAG.dst_prefix hpreTot r hr0).trans hd0, ?_⟩
                    rwa [WitnessDAG.trace_extractPath_prefix hinv.dag_valid hval' hpreTot r hr0]
    obtain ⟨hinv1, hsz1⟩ := hstep_ok
    have hrec := swdLinFold_inv hval rest ((A, u, v) :: done) (swdLinStep idx st (A, u, v))
      (fun q hq ↦ hrem_t q (List.mem_cons_of_mem _ hq))
      (fun q hq ↦ by
        rcases hcov q hq with hd | hrm
        · exact Or.inl (List.mem_cons_of_mem _ hd)
        · rcases List.mem_cons.mp hrm with rfl | hrest
          · exact Or.inl List.mem_cons_self
          · exact Or.inr hrest)
      hpair_tl
      (fun p hp q hq ↦ by
        rcases List.mem_cons.mp hp with rfl | hdone
        · exact hpair_hd q hq
        · exact hdone_le p hdone q (List.mem_cons_of_mem _ hq))
      hinv1
    refine ⟨?_, ?_⟩
    · have hdom' : ∀ X x y,
          ((rest.foldl (swdLinStep idx) (swdLinStep idx st (A, u, v))).2 X x y).isSome = true ↔
            (X, x, y) ∈ (A, u, v) :: rest ++ done := by
        intro X x y
        rw [hrec.1.root_dom X x y]
        simp only [List.mem_append, List.mem_cons]; tauto
      exact ⟨hrec.1.dag_valid, hrec.1.dag_noEps, hdom', hrec.1.root_ok⟩
    · simp only [List.foldl_cons, List.length_cons]
      omega

/-- **Theorem 4.1 (`thm:swd`, `main.tex:497-526`) for `LinIndex`**: `swdFromLinIndex` produces
a valid `SWDIndex` with `T` root pointers, hash-consed witness DAG of size `W ≤ 2 * T`, `O(1)`
root-pointer query, explicit path extraction in `≤ 2 * |π| + 1` steps, and compressed SLP
emission of size `|D_r|` generating `{(extractPath r).trace}` in `|D_r|` steps. -/
theorem swdIndex_from_linIndex_theorem {V T : Type*} [Fintype V] [DecidableEq V] [DecidableEq T]
    (G : LabeledDigraph V T) (g : ContextFreeGrammar T)
    [Fintype g.NT] [DecidableEq g.NT] {idx : LinIndex g.NT T V}
    (hval : LinIndexValid G g idx) :
    let swd := swdFromLinIndex idx
    ∃ (hswd : swd.Valid G g),
      swd.matrix = idx.matrix ∧
      swd.rootPointerCount = idx.trueCount ∧
      swd.dag.size ≤ 2 * idx.trueCount ∧
      swd.dag.nodes.Nodup ∧
      SWDIndex.querySteps = 1 ∧
      (∀ A u v r, swd.root A u v = some r →
        ∃ hr : r < swd.dag.nodes.length,
          swd.dag.src r hr = u ∧ swd.dag.dst r hr = v ∧
          (swd.dag.extractPath hswd.dag_valid r hr).trace ∈ nonterminalLanguage g A ∧
          swd.dag.extractSteps hswd.dag_valid r hr ≤
            2 * (swd.dag.extractPath hswd.dag_valid r hr).length + 1 ∧
          numProductions (swd.dag.emitSLP G hswd.dag_valid r hr) =
            (swd.dag.reachableNodes r hr).card ∧
          swd.dag.emitSLPSteps r hr = (swd.dag.reachableNodes r hr).card ∧
          (swd.dag.emitSLP G hswd.dag_valid r hr).language =
            {(swd.dag.extractPath hswd.dag_valid r hr).trace}) := by
  classical
  unfold swdFromLinIndex
  dsimp only
  set trueEntries : List (g.NT × V × V) :=
    (Finset.univ.filter fun p : g.NT × V × V ↦ idx.matrix p.1 p.2.1 p.2.2 = true).toList
  set key : g.NT × V × V → ℕ := fun p ↦ (idx.timestamp p.1 p.2.1 p.2.2).getD 0
  set sorted := sortByKey key trueEntries
  have hinv0 : FoldInv G g [] (WitnessDAG.empty V, fun _ _ _ ↦ none) :=
    ⟨WitnessDAG.empty_valid G, WitnessDAG.empty_noEpsChild V,
     by simp, fun _ _ _ _ h ↦ by cases h⟩
  obtain ⟨hinvf, hszf⟩ := swdLinFold_inv hval sorted [] (WitnessDAG.empty V, fun _ _ _ ↦ none)
    (fun p hp ↦ by
      have hm := (mem_sortByKey key p trueEntries).mp hp
      exact (Finset.mem_filter.mp (Finset.mem_toList.mp hm)).2)
    (fun p hp ↦ Or.inr ((mem_sortByKey key p trueEntries).mpr
      (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp⟩))))
    (pairwise_sortByKey key trueEntries)
    (fun _ h ↦ by cases h)
    hinv0
  have hdom : ∀ A u v,
      ((sorted.foldl (swdLinStep idx) (WitnessDAG.empty V, fun _ _ _ ↦ none)).2 A u v).isSome =
        true ↔ idx.matrix A u v = true := by
    intro A u v
    rw [hinvf.root_dom A u v, List.append_nil, mem_sortByKey, Finset.mem_toList,
      Finset.mem_filter]
    simp
  have hswd : SWDIndex.Valid G g
      { matrix := idx.matrix
        dag := (sorted.foldl (swdLinStep idx) (WitnessDAG.empty V, fun _ _ _ ↦ none)).1
        root := (sorted.foldl (swdLinStep idx) (WitnessDAG.empty V, fun _ _ _ ↦ none)).2 } :=
    ⟨hinvf.dag_valid, hinvf.dag_noEps, hdom, hinvf.root_ok⟩
  refine ⟨hswd, rfl, ?_, ?_, WitnessDAG.nodup _, rfl, ?_⟩
  · unfold SWDIndex.rootPointerCount
    dsimp only
    rw [LinIndex.trueCount_eq]
    congr 1; ext p; simp [hdom]
  · have hlen : sorted.length = idx.trueCount := by
      dsimp only [sorted, trueEntries]
      rw [length_sortByKey, Finset.length_toList, LinIndex.trueCount_eq]
    dsimp only at hszf
    rw [WitnessDAG.size_empty] at hszf
    omega
  · intro A u v r hr_eq
    obtain ⟨hr, hsrc, hdst, htr⟩ := hswd.root_valid A u v r hr_eq
    exact ⟨hr, hsrc, hdst, htr,
      WitnessDAG.extractSteps_le hswd.dag_valid hswd.dag_noEps r hr,
      WitnessDAG.emitSLP_numProductions G _ hswd.dag_valid r hr,
      rfl,
      WitnessDAG.emitSLP_language G _ hswd.dag_valid r hr⟩

end

end Papers.arxiv_2602_23401
