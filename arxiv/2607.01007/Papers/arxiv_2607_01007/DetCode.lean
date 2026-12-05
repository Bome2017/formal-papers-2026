module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philip Bille, Inge Li Gørtz, Máximo
   Pérez-López, Simon R. Tarnow, "Tighter Bounds for Wheeler Determinization", arXiv:2607.01007,
   https://arxiv.org/abs/2607.01007. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_01007.DynamicSet
public import Papers.arxiv_2607_01007.EdgeDiscovery
public import CslibFrontier.Computability.WordRAM.ListOutput
import CslibFrontier.Computability.WordRAM.CountingLoop
import CslibFrontier.Computability.WordRAM.SymbolicExec

/-!
# Word-RAM Wheeler Determinization Program, Encodings, and Init/Output Phases

This module defines the input/output list encodings, workspace layout, register bank (`Fin 84`),
complete structured Word-RAM program `wheelerDetCode` (and list-output program
`wheelerDetProgram`), and proves the linear-time specifications for Phase 1 (`detInitPhaseCode`,
`O(|A|)` preprocessing of the edge-discovery structure, Appendix B final-state prefix sums,
dynamic set bitvector, and start interval `[s, s]`) and Phase 4 (`detWriteOutCode`, `O(|D|)`
serialization of the output WDFA list including Appendix B final-state indicators).

## Main definitions

* `Papers.arxiv_2607_01007.WNFAInputEncodes` and `Papers.arxiv_2607_01007.encodeWNFA`: flat
  Word-RAM input list encoding of a sorted WNFA `A`.
* `Papers.arxiv_2607_01007.WDFAOutputDecodes`: exact graph isomorphism between the output list
  of `wheelerDetProgram` and the mathematical Wheeler determinization `wheelerDet A`.
* `Papers.arxiv_2607_01007.wheelerDetCode` and `Papers.arxiv_2607_01007.wheelerDetProgram`:
  complete `O(|A| + |D|)` Word-RAM determinization program.

## Main results

* `Papers.arxiv_2607_01007.detInitPhaseCode_spec`: Phase 1 runs in `O(|A|)` instructions and
  establishes the initial BFS invariant.
* `Papers.arxiv_2607_01007.detWriteOutCode_spec`: Phase 4 runs in `O(|D|)` instructions and
  serializes the exact length-prefixed WDFA output list (with Appendix B final states).
-/

public section

namespace Papers.arxiv_2607_01007

open Cslib.WordRAM

/-! ### Input/output list encodings and workspace layout -/

/-- Flat input memory corresponding to `Data.init input` (independent of register count). -/
@[expose]
def initListMem (input : List ℕ) (a : ℕ) : ℕ :=
  if a = 0 then input.length else input.getD (a - 1) 0

theorem data_init_mem_eq {r : ℕ} (input : List ℕ) :
    (Data.init (r := r) input).mem = initListMem input := by
  funext a
  cases a with
  | zero => simp [initListMem, Data.init]
  | succ k => simp [initListMem, Data.init]

theorem initListMem_of_pos (input : List ℕ) {a : ℕ} (ha : a ≠ 0) :
    initListMem input a = input.getD (a - 1) 0 := by simp [initListMem, ha]

/-- Input list `input : List ℕ` faithfully encodes a sorted WNFA `A : Automaton (Fin n) α` via
order embedding `code : α ↪o ℕ`: `[n, m, start, F_0, ..., F_{n-1}, u_0, v_0, code a_0, ...]`. -/
structure WNFAInputEncodes {n : ℕ} {α : Type*} [LinearOrder α]
    (A : Automaton (Fin n) α) (code : α ↪o ℕ) (input : List ℕ) : Prop where
  /-- Exact list length `3 + n + 3 * m`. -/
  len_eq : input.length = 3 + n + 3 * A.numEdges
  /-- Header entries: vertex count `n`, edge count `m`, start vertex `A.start`. -/
  n_eq : input.getD 0 0 = n
  m_eq : input.getD 1 0 = A.numEdges
  start_eq : input.getD 2 0 = A.start.val
  /-- Accepting-state bitvector `F_0 .. F_{n-1}`. -/
  accept_eq : ∀ v : Fin n, input.getD (3 + v.val) 0 = if v ∈ A.accept then 1 else 0
  /-- Flat edge list `(u_k, v_k, code a_k)` at addresses `4 + n .. 4 + n + 3*m - 1`. -/
  edges_ok : EdgeListEncodes A code A.numEdges (4 + n) (initListMem input)

/-- Constructive flat list encoder for a WNFA `A` given any duplicate-free list `edgeList` of its
edges. -/
@[expose]
def encodeWNFA {n : ℕ} {α : Type*} [LinearOrder α] [DecidableEq (Fin n)]
    (A : Automaton (Fin n) α) (code : α ↪o ℕ)
    (edgeList : List (Fin n × Fin n × α)) : List ℕ :=
  [n, edgeList.length, A.start.val] ++
  (List.finRange n).map (fun v ↦ if v ∈ A.accept then 1 else 0) ++
  edgeList.flatMap (fun e ↦ [e.1.val, e.2.1.val, code e.2.2])

private theorem flatMap_triple_length {β : Type*} (f : β → ℕ × ℕ × ℕ) (l : List β) :
    (l.flatMap fun e ↦ [(f e).1, (f e).2.1, (f e).2.2]).length = 3 * l.length := by
  induction l with
  | nil => simp
  | cons x xs ih => simp [ih]; omega

private theorem flatMap_triple_getD {β : Type*} (f : β → ℕ × ℕ × ℕ) (l : List β) (k : ℕ)
    (hk : k < l.length) :
    (l.flatMap fun e ↦ [(f e).1, (f e).2.1, (f e).2.2]).getD (3 * k) 0 = (f l[k]).1 ∧
    (l.flatMap fun e ↦ [(f e).1, (f e).2.1, (f e).2.2]).getD (3 * k + 1) 0 = (f l[k]).2.1 ∧
    (l.flatMap fun e ↦ [(f e).1, (f e).2.1, (f e).2.2]).getD (3 * k + 2) 0 = (f l[k]).2.2 := by
  induction l generalizing k with
  | nil => simp at hk
  | cons x xs ih =>
    cases k with
    | zero => simp
    | succ k' =>
      have hk' : k' < xs.length := by simp at hk; omega
      have hsub := ih k' hk'
      have h0 : 3 * (k' + 1) = 3 * k' + 1 + 1 + 1 := by omega
      have h1 : 3 * (k' + 1) + 1 = (3 * k' + 1) + 1 + 1 + 1 := by omega
      have h2 : 3 * (k' + 1) + 2 = (3 * k' + 2) + 1 + 1 + 1 := by omega
      simp only [List.flatMap_cons, List.cons_append, List.nil_append, List.getElem_cons_succ,
        List.getD_eq_getElem?_getD] at hsub ⊢
      exact ⟨by rw [h0]; simpa only [List.getElem?_cons_succ] using hsub.1,
        by rw [h1]; simpa only [List.getElem?_cons_succ] using hsub.2.1,
        by rw [h2]; simpa only [List.getElem?_cons_succ] using hsub.2.2⟩

theorem encodeWNFA_spec {n : ℕ} {α : Type*} [LinearOrder α]
    (A : Automaton (Fin n) α) (code : α ↪o ℕ)
    (edgeList : List (Fin n × Fin n × α))
    (hnodup : edgeList.Nodup) (hmem : ∀ e, e ∈ edgeList ↔ e ∈ A.edges) :
    WNFAInputEncodes A code (encodeWNFA A code edgeList) := by
  have hlenE : edgeList.length = A.numEdges := by
    rw [Automaton.numEdges_eq]
    have hto : edgeList.toFinset = A.edges := by ext e; simp [hmem]
    rw [← hto, List.toFinset_card_of_nodup hnodup]
  set f : Fin n × Fin n × α → ℕ × ℕ × ℕ := fun e ↦ (e.1.val, e.2.1.val, code e.2.2)
  set finL : List ℕ := (List.finRange n).map (fun v ↦ if v ∈ A.accept then 1 else 0)
  set edgeFlat : List ℕ := edgeList.flatMap (fun e ↦ [(f e).1, (f e).2.1, (f e).2.2])
  have hfin_len : finL.length = n := by simp [finL]
  have hedge_len : edgeFlat.length = 3 * edgeList.length := flatMap_triple_length f edgeList
  have henc_eq : encodeWNFA A code edgeList =
      [n, edgeList.length, A.start.val] ++ (finL ++ edgeFlat) := by
    simp only [encodeWNFA, finL, edgeFlat, f, List.append_assoc]
  have hget_edge : ∀ j < edgeFlat.length,
      (encodeWNFA A code edgeList).getD (3 + n + j) 0 = edgeFlat.getD j 0 := fun j hj ↦ by
    rw [henc_eq]
    simp only [List.getD_eq_getElem?_getD, List.cons_append, List.nil_append]
    have h1 : ([n, edgeList.length, A.start.val] ++ (finL ++ edgeFlat))[3 + n + j]? =
        edgeFlat[j]? := by
      have hl1 : ([n, edgeList.length, A.start.val] : List ℕ).length = 3 := rfl
      rw [List.getElem?_append_right (by rw [hl1]; omega), hl1, show 3 + n + j - 3 = n + j by omega,
        List.getElem?_append_right (by rw [hfin_len]; omega), hfin_len,
        show n + j - n = j by omega]
    simpa [List.cons_append] using congrArg (fun o ↦ o.getD 0) h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [henc_eq, List.length_append, List.length_append, hfin_len, hedge_len, hlenE]; simp; omega
  · rw [henc_eq]; rfl
  · rw [henc_eq, hlenE]; rfl
  · rw [henc_eq]; rfl
  · intro v
    rw [henc_eq]
    simp only [List.getD_eq_getElem?_getD]
    have hl1 : ([n, edgeList.length, A.start.val] : List ℕ).length = 3 := rfl
    rw [List.getElem?_append_right (by rw [hl1]; omega), hl1, show 3 + v.val - 3 = v.val by omega,
      List.getElem?_append_left (by rw [hfin_len]; exact v.isLt)]
    simp [finL]
  · refine ⟨?_, ?_, ?_⟩
    · intro k hk
      have hk' : k < edgeList.length := by omega
      have htri := flatMap_triple_getD f edgeList k hk'
      have h0 : initListMem (encodeWNFA A code edgeList) (4 + n + 3 * k) = (f edgeList[k]).1 := by
        simp only [initListMem, show 4 + n + 3 * k ≠ 0 by omega, ↓reduceIte,
          show 4 + n + 3 * k - 1 = 3 + n + 3 * k by omega]
        rw [hget_edge _ (by omega)]; exact htri.1
      have h1 : initListMem (encodeWNFA A code edgeList) (4 + n + 3 * k + 1) =
          (f edgeList[k]).2.1 := by
        simp only [initListMem, show 4 + n + 3 * k + 1 ≠ 0 by omega, ↓reduceIte,
          show 4 + n + 3 * k + 1 - 1 = 3 + n + (3 * k + 1) by omega]
        rw [hget_edge _ (by omega)]; exact htri.2.1
      have h2 : initListMem (encodeWNFA A code edgeList) (4 + n + 3 * k + 2) =
          (f edgeList[k]).2.2 := by
        simp only [initListMem, show 4 + n + 3 * k + 2 ≠ 0 by omega, ↓reduceIte,
          show 4 + n + 3 * k + 2 - 1 = 3 + n + (3 * k + 2) by omega]
        rw [hget_edge _ (by omega)]; exact htri.2.2
      exact ⟨edgeList[k].1, edgeList[k].2.1, edgeList[k].2.2, h0, h1, h2,
        (hmem _).1 (List.getElem_mem hk')⟩
    · intro k₁ k₂ hk₁ hk₂ e0 e1 e2
      have hk₁' : k₁ < edgeList.length := by omega
      have hk₂' : k₂ < edgeList.length := by omega
      have ht₁ := flatMap_triple_getD f edgeList k₁ hk₁'
      have ht₂ := flatMap_triple_getD f edgeList k₂ hk₂'
      have h0₁ : initListMem (encodeWNFA A code edgeList) (4 + n + 3 * k₁) =
          edgeList[k₁].1.val := by
        simp only [initListMem, show 4 + n + 3 * k₁ ≠ 0 by omega, ↓reduceIte,
          show 4 + n + 3 * k₁ - 1 = 3 + n + 3 * k₁ by omega]
        rw [hget_edge _ (by omega)]; exact ht₁.1
      have h0₂ : initListMem (encodeWNFA A code edgeList) (4 + n + 3 * k₂) =
          edgeList[k₂].1.val := by
        simp only [initListMem, show 4 + n + 3 * k₂ ≠ 0 by omega, ↓reduceIte,
          show 4 + n + 3 * k₂ - 1 = 3 + n + 3 * k₂ by omega]
        rw [hget_edge _ (by omega)]; exact ht₂.1
      have h1₁ : initListMem (encodeWNFA A code edgeList) (4 + n + 3 * k₁ + 1) =
          edgeList[k₁].2.1.val := by
        simp only [initListMem, show 4 + n + 3 * k₁ + 1 ≠ 0 by omega, ↓reduceIte,
          show 4 + n + 3 * k₁ + 1 - 1 = 3 + n + (3 * k₁ + 1) by omega]
        rw [hget_edge _ (by omega)]; exact ht₁.2.1
      have h1₂ : initListMem (encodeWNFA A code edgeList) (4 + n + 3 * k₂ + 1) =
          edgeList[k₂].2.1.val := by
        simp only [initListMem, show 4 + n + 3 * k₂ + 1 ≠ 0 by omega, ↓reduceIte,
          show 4 + n + 3 * k₂ + 1 - 1 = 3 + n + (3 * k₂ + 1) by omega]
        rw [hget_edge _ (by omega)]; exact ht₂.2.1
      have h2₁ : initListMem (encodeWNFA A code edgeList) (4 + n + 3 * k₁ + 2) =
          code edgeList[k₁].2.2 := by
        simp only [initListMem, show 4 + n + 3 * k₁ + 2 ≠ 0 by omega, ↓reduceIte,
          show 4 + n + 3 * k₁ + 2 - 1 = 3 + n + (3 * k₁ + 2) by omega]
        rw [hget_edge _ (by omega)]; exact ht₁.2.2
      have h2₂ : initListMem (encodeWNFA A code edgeList) (4 + n + 3 * k₂ + 2) =
          code edgeList[k₂].2.2 := by
        simp only [initListMem, show 4 + n + 3 * k₂ + 2 ≠ 0 by omega, ↓reduceIte,
          show 4 + n + 3 * k₂ + 2 - 1 = 3 + n + (3 * k₂ + 2) by omega]
        rw [hget_edge _ (by omega)]; exact ht₂.2.2
      rw [h0₁, h0₂] at e0; rw [h1₁, h1₂] at e1; rw [h2₁, h2₂] at e2
      have heq : edgeList[k₁] = edgeList[k₂] :=
        Prod.ext (Fin.ext e0) (Prod.ext (Fin.ext e1) (code.injective e2))
      exact (List.Nodup.getElem_inj_iff hnodup).1 heq
    · intro u v a hedge
      obtain ⟨k, hk, hkeq⟩ := List.getElem_of_mem ((hmem _).2 hedge)
      have htri := flatMap_triple_getD f edgeList k hk
      refine ⟨k, by
      omega, ?_, ?_, ?_⟩
      · simp only [initListMem, show 4 + n + 3 * k ≠ 0 by omega, ↓reduceIte,
          show 4 + n + 3 * k - 1 = 3 + n + 3 * k by omega]
        rw [hget_edge _ (by omega), htri.1]; simp [f, hkeq]
      · simp only [initListMem, show 4 + n + 3 * k + 1 ≠ 0 by omega, ↓reduceIte,
          show 4 + n + 3 * k + 1 - 1 = 3 + n + (3 * k + 1) by omega]
        rw [hget_edge _ (by omega), htri.2.1]; simp [f, hkeq]
      · simp only [initListMem, show 4 + n + 3 * k + 2 ≠ 0 by omega, ↓reduceIte,
          show 4 + n + 3 * k + 2 - 1 = 3 + n + (3 * k + 2) by omega]
        rw [hget_edge _ (by omega), htri.2.2]; simp [f, hkeq]

/-- Concrete decoding witness from `outList : List ℕ` to a deterministic automaton `D_out` on
`Fin nD` isomorphic to `wheelerDet A` (preserving start state, accepting states per Appendix B,
and exact duplicate-free edge set). -/
structure WDFAOutputDecoding {n : ℕ} {α : Type*} [LinearOrder α] [Fintype α]
    (A : Automaton (Fin n) α) (code : α ↪o ℕ) (outList : List ℕ) where
  /-- Exact vertex count `nD = detNumVertices A`. -/
  nD : ℕ
  /-- Exact edge count `mD = (wheelerDet A).numEdges`. -/
  mD : ℕ
  nD_eq : nD = detNumVertices A
  mD_eq : mD = (wheelerDet A).numEdges
  /-- Exact output list length `2 + nD + 3 * mD` and header `[nD, mD, ...]`. -/
  len_eq : outList.length = 2 + nD + 3 * mD
  hdr_nD : outList.getD 0 0 = nD
  hdr_mD : outList.getD 1 0 = mD
  /-- Decoded deterministic automaton `D_out`. -/
  D_out : Automaton (Fin nD) α
  /-- State-set bijection `iso : Fin nD ≃ DetState A` witnessing isomorphism to `wheelerDet A`. -/
  iso : Fin nD ≃ DetState A
  start_zero : D_out.start.val = 0
  iso_start : iso D_out.start = (wheelerDet A).start
  accept_bits : ∀ i : Fin nD, outList.getD (2 + i.val) 0 = if i ∈ D_out.accept then 1 else 0
  iso_accept : ∀ i : Fin nD, i ∈ D_out.accept ↔ iso i ∈ (wheelerDet A).accept
  iso_edges : ∀ (i j : Fin nD) (a : α),
    (i, j, a) ∈ D_out.edges ↔ (iso i, iso j, a) ∈ (wheelerDet A).edges
  edges_encoded : EdgeListEncodes D_out code mD (3 + nD) (initListMem outList)

/-- Output list `outList : List ℕ` decodes to a deterministic automaton isomorphic to `wheelerDet A`
(hence preserving language, determinism, Wheeler order, and Appendix B accepting states). -/
@[expose]
def WDFAOutputDecodes {n : ℕ} {α : Type*} [LinearOrder α] [Fintype α]
    (A : Automaton (Fin n) α) (code : α ↪o ℕ) (outList : List ℕ) : Prop :=
  Nonempty (WDFAOutputDecoding A code outList)

/-- Input edge-triple array base address `4 + n`. -/
abbrev detEBase (n : ℕ) : ℕ := 4 + n
/-- Edge-discovery workspace base address. -/
abbrev detEdAddr (n m : ℕ) : ℕ := 4 + n + 3 * m
/-- Appendix B accepting-state prefix-sum array base address. -/
abbrev detFinPrefAddr (n m : ℕ) : ℕ := detEdAddr n m + edSpace n m
/-- Dynamic-set bitvector base address (`2n - 1` bits). -/
abbrev detDynAddr (n m : ℕ) : ℕ := detFinPrefAddr n m + n + 1
/-- Endpoint-sum to discovered-state-id map base address. -/
abbrev detVidAddr (n m : ℕ) : ℕ := detDynAddr n m + 2 * n
/-- BFS queue interval lower-endpoint array base address. -/
abbrev detVLoAddr (n m : ℕ) : ℕ := detVidAddr n m + 2 * n
/-- BFS queue interval upper-endpoint array base address. -/
abbrev detVHiAddr (n m : ℕ) : ℕ := detVLoAddr n m + 2 * n
/-- Emitted output-edge triple buffer base address. -/
abbrev detOutEAddr (n m : ℕ) : ℕ := detVHiAddr n m + 2 * n
/-- Final length-prefixed output-list base pointer. -/
abbrev detOutPtr (n m mD : ℕ) : ℕ := detOutEAddr n m + 3 * mD
/-- Sufficient word-size bound for all addresses and values in `wheelerDetProgram`. -/
abbrev detMaxWord (n m nD mD : ℕ) : ℕ := 13 * n + 38 * m + nD + 6 * mD + 40

/-- Number of accepting states of `A` with index `< k` (Appendix B prefix-sum array). -/
@[expose]
def detAcceptRank {n : ℕ} {α : Type*} (A : Automaton (Fin n) α) (k : ℕ) : ℕ :=
  (Finset.univ.filter fun v : Fin n ↦ v.val < k ∧ v ∈ A.accept).card

theorem detAcceptRank_zero {n : ℕ} {α : Type*} (A : Automaton (Fin n) α) :
    detAcceptRank A 0 = 0 := by simp [detAcceptRank]

theorem detAcceptRank_le {n : ℕ} {α : Type*} (A : Automaton (Fin n) α) (k : ℕ) :
    detAcceptRank A k ≤ n := (Finset.card_le_univ _).trans (by simp)

theorem detAcceptRank_succ {n : ℕ} {α : Type*} (A : Automaton (Fin n) α) {k : ℕ} (hk : k < n) :
    detAcceptRank A (k + 1) =
      detAcceptRank A k + if (⟨k, hk⟩ : Fin n) ∈ A.accept then 1 else 0 := by
  unfold detAcceptRank
  set S₁ := Finset.univ.filter fun v : Fin n ↦ v.val < k ∧ v ∈ A.accept
  set S₂ := Finset.univ.filter fun v : Fin n ↦ v.val < k + 1 ∧ v ∈ A.accept
  by_cases hmem : (⟨k, hk⟩ : Fin n) ∈ A.accept
  · simp only [hmem, ↓reduceIte]
    have hEq : S₂ = insert ⟨k, hk⟩ S₁ := by
      ext v
      simp only [S₁, S₂, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro ⟨hv, hacc⟩
        by_cases hvk : v.val = k
        · exact Or.inl (Fin.ext hvk)
        · exact Or.inr ⟨by omega, hacc⟩
      · rintro (rfl | ⟨hv, hacc⟩)
        · exact ⟨Nat.lt_succ_self k, hmem⟩
        · exact ⟨by omega, hacc⟩
    have hnot : (⟨k, hk⟩ : Fin n) ∉ S₁ := by simp [S₁]
    rw [hEq, Finset.card_insert_of_notMem hnot]
  · simp only [hmem, ↓reduceIte, Nat.add_zero]
    congr 1
    ext v
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro ⟨hv, hacc⟩
      refine ⟨?_, hacc⟩
      by_contra hge
      have hvk : v = ⟨k, hk⟩ := Fin.ext (show v.val = k by omega)
      exact hmem (hvk ▸ hacc)
    · intro ⟨hv, hacc⟩; exact ⟨by omega, hacc⟩

/-- Appendix B characterization: `detAcceptRank A I.lo < detAcceptRank A (I.hi + 1)` iff `I`
contains an accepting state of `A`. -/
theorem detAcceptRank_lt_iff {n : ℕ} {α : Type*} (A : Automaton (Fin n) α) (I : Interval n) :
    detAcceptRank A I.lo.val < detAcceptRank A (I.hi.val + 1) ↔ ∃ v ∈ I, v ∈ A.accept := by
  unfold detAcceptRank
  set S₁ := Finset.univ.filter fun v : Fin n ↦ v.val < I.lo.val ∧ v ∈ A.accept
  set S₂ := Finset.univ.filter fun v : Fin n ↦ v.val < I.hi.val + 1 ∧ v ∈ A.accept
  have hsub : S₁ ⊆ S₂ := fun v hv ↦ by
    simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
    exact ⟨lt_of_lt_of_le hv.1 (Nat.le_succ_of_le I.le), hv.2⟩
  constructor
  · intro hlt
    by_contra hnone
    push Not at hnone
    have hsub2 : S₂ ⊆ S₁ := fun v hv ↦ by
      simp only [S₁, S₂, Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
      refine ⟨?_, hv.2⟩
      by_contra hge
      have hvI : v ∈ I :=
        (Interval.mem_iff I v).2 ⟨Fin.le_def.2 (by omega), Fin.le_def.2 (by omega)⟩
      exact hnone v hvI hv.2
    exact Nat.not_lt.2 (Finset.card_le_card hsub2) hlt
  · rintro ⟨v, hvI, hvA⟩
    have hvI' := (Interval.mem_iff I v).1 hvI
    rw [Fin.le_def, Fin.le_def] at hvI'
    have hv2 : v ∈ S₂ := by
      simp only [S₂, Finset.mem_filter, Finset.mem_univ, true_and]; exact ⟨by omega, hvA⟩
    have hv1 : v ∉ S₁ := by simp only [S₁, Finset.mem_filter, Finset.mem_univ, true_and]; omega
    exact Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hsub, fun heq ↦ hv1 (heq ▸ hv2)⟩)

/-! ### Register bank (`Fin 84`) with disjoint embedded EdgeDiscovery (`28..83`) & DynSet (`28..37`)
-/

namespace DetReg

/-- Input vertex count `n`. -/ abbrev dN : Fin 84 := ⟨0, by decide⟩
/-- Input edge count `m`. -/ abbrev dM : Fin 84 := ⟨1, by decide⟩
/-- Input start vertex `A.start`. -/ abbrev dStart : Fin 84 := ⟨2, by decide⟩
/-- Base address `detEBase n`. -/ abbrev dEBase : Fin 84 := ⟨3, by decide⟩
/-- Base address `detEdAddr n m`. -/ abbrev dEdBase : Fin 84 := ⟨4, by decide⟩
/-- Base address `detFinPrefAddr n m`. -/ abbrev dFinPref : Fin 84 := ⟨5, by decide⟩
/-- Base address `detDynAddr n m`. -/ abbrev dDynBase : Fin 84 := ⟨6, by decide⟩
/-- Base address `detVidAddr n m`. -/ abbrev dVidBase : Fin 84 := ⟨7, by decide⟩
/-- Base address `detVLoAddr n m`. -/ abbrev dVLo : Fin 84 := ⟨8, by decide⟩
/-- Base address `detVHiAddr n m`. -/ abbrev dVHi : Fin 84 := ⟨9, by decide⟩
/-- Base address `detOutEAddr n m`. -/ abbrev dOutE : Fin 84 := ⟨10, by decide⟩
/-- BFS queue head pointer `qHead`. -/ abbrev dQHead : Fin 84 := ⟨11, by decide⟩
/-- BFS queue tail pointer `qTail`. -/ abbrev dQTail : Fin 84 := ⟨12, by decide⟩
/-- Emitted output-edge counter `mD`. -/ abbrev dMD : Fin 84 := ⟨13, by decide⟩
/-- Final output-list base pointer register. -/ abbrev dOutPtr : Fin 84 := ⟨14, by decide⟩
/-- Constant register `1`. -/ abbrev dOne : Fin 84 := ⟨15, by decide⟩
/-- Constant register `0`. -/ abbrev dZero : Fin 84 := ⟨16, by decide⟩
/-- Cached `edQAddr` base address. -/ abbrev dQBase : Fin 84 := ⟨17, by decide⟩
/-- Cached `edEloAddr` base address. -/ abbrev dEloBase : Fin 84 := ⟨18, by decide⟩
/-- Cached `edEhiAddr` base address. -/ abbrev dEhiBase : Fin 84 := ⟨19, by decide⟩
/-- Cached `edOrigAddr` base address. -/ abbrev dOrigBase : Fin 84 := ⟨20, by decide⟩
/-- Current step outgoing-label count `occ`. -/ abbrev dOcc : Fin 84 := ⟨21, by decide⟩
/-- Inner loop index `k`. -/ abbrev dK : Fin 84 := ⟨22, by decide⟩
/-- Scratch register `dS0`. -/ abbrev dS0 : Fin 84 := ⟨23, by decide⟩
/-- Scratch register `dS1`. -/ abbrev dS1 : Fin 84 := ⟨24, by decide⟩
/-- Scratch register `dS2`. -/ abbrev dS2 : Fin 84 := ⟨25, by decide⟩
/-- Scratch register `dS3`. -/ abbrev dS3 : Fin 84 := ⟨26, by decide⟩
/-- Scratch register `dS4`. -/ abbrev dS4 : Fin 84 := ⟨27, by decide⟩

/-- Disjoint embedding of `EdReg` (`Fin 56`) into registers `28..83`. -/
@[expose]
def detEdEmbed (i : Fin 56) : Fin 84 := ⟨28 + i.val, by omega⟩

/-- Disjoint embedding of `DynSetReg` (`Fin 10`) into registers `28..37`. -/
@[expose]
def detDynEmbed (i : Fin 10) : Fin 84 := ⟨28 + i.val, by omega⟩

theorem detEdEmbed_injective : Function.Injective detEdEmbed := fun i j h ↦ by
  apply Fin.ext; have := congrArg Fin.val h; simp only [detEdEmbed] at this; omega

theorem detDynEmbed_injective : Function.Injective detDynEmbed := fun i j h ↦ by
  apply Fin.ext; have := congrArg Fin.val h; simp only [detDynEmbed] at this; omega

/-- Embedded EdgeDiscovery `edN` register. -/ abbrev dEdN : Fin 84 := detEdEmbed EdReg.edN
/-- Embedded EdgeDiscovery `edM` register. -/ abbrev dEdM : Fin 84 := detEdEmbed EdReg.edM
/-- Embedded EdgeDiscovery `edEBase` reg. -/ abbrev dEdEBase : Fin 84 := detEdEmbed EdReg.edEBase
/-- Embedded EdgeDiscovery `edEb` register. -/ abbrev dEdEb : Fin 84 := detEdEmbed EdReg.edEb
/-- Embedded EdgeDiscovery `edI` register. -/ abbrev dEdI : Fin 84 := detEdEmbed EdReg.edI
/-- Embedded EdgeDiscovery `edJ` register. -/ abbrev dEdJ : Fin 84 := detEdEmbed EdReg.edJ
/-- Embedded EdgeDiscovery `edOcc` register. -/ abbrev dEdOcc : Fin 84 := detEdEmbed EdReg.edOcc
/-- Embedded DynSet `rBase` register. -/ abbrev dDynBaseR : Fin 84 := detDynEmbed DynSetReg.rBase
/-- Embedded DynSet `rLo` register. -/ abbrev dDynLoR : Fin 84 := detDynEmbed DynSetReg.rLo
/-- Embedded DynSet `rHi` register. -/ abbrev dDynHiR : Fin 84 := detDynEmbed DynSetReg.rHi
/-- Embedded DynSet `rRes` register. -/ abbrev dDynResR : Fin 84 := detDynEmbed DynSetReg.rRes

end DetReg

open DetReg

/-! ### Structured Word-RAM Programs for Wheeler Determinization -/

/-- Phase 1a: read input header `(n, m, start)` and compute primary workspace base addresses. -/
@[expose]
def detSetupAddrs1Code : Code .standard 84 :=
  ram[
    dOne ← #1;
    dZero ← #0;
    dN ← *dOne;
    dS0 ← #2;
    dM ← *dS0;
    dS0 ← #3;
    dStart ← *dS0;
    dS0 ← #4;
    dEBase ← dS0 + dN;
    dS1 ← #3;
    dS2 ← dS1 * dM;
    dEdBase ← dEBase + dS2;
    dS1 ← #3;
    dS2 ← dS1 * dN;
    dFinPref ← dEdBase + dS2;
    dS1 ← #35;
    dS2 ← dS1 * dM;
    dFinPref ← dFinPref + dS2;
    dS1 ← #32;
    dFinPref ← dFinPref + dS1
  ]

/-- Phase 1b: compute remaining workspace bases, CSR array bases, and load EdgeDiscovery args. -/
@[expose]
def detSetupAddrs2Code : Code .standard 84 :=
  ram[
    dDynBase ← dFinPref + dN;
    dDynBase ← dDynBase + dOne;
    dS0 ← dN + dN;
    dVidBase ← dDynBase + dS0;
    dVLo ← dVidBase + dS0;
    dVHi ← dVLo + dS0;
    dOutE ← dVHi + dS0;
    dS1 ← dEdBase + dN;
    dS2 ← #2;
    dS1 ← dS1 + dS2;
    dOrigBase ← dS1 + dM;
    dOrigBase ← dOrigBase + dM;
    dQBase ← dOrigBase + dM;
    dEloBase ← dQBase + dM;
    dEhiBase ← dEloBase + dM;
    dEdN ← dN;
    dEdM ← dM;
    dEdEBase ← dEBase;
    dEdEb ← dEdBase
  ]

/-- Phase 1c: build Appendix B prefix-sum array `finPref[0..n]` (`acceptRank A k`). -/
@[expose]
def detBuildFinPrefCode : Code .standard 84 :=
  (ram[
    *dFinPref ← dZero;
    dK ← #0;
    dS0 ← #0;
    dS1 ← #4
  ]).seq
  (Code.loop (.lt dK dN)
    (ram[
      dS2 ← dS1 + dK;
      dS3 ← *dS2;
      dS0 ← dS0 + dS3;
      dK ← dK + dOne;
      dS2 ← dFinPref + dK;
      *dS2 ← dS0
    ]))

/-- Phase 1d: zero the dynamic-set bitvector block `[detDynAddr n m, detDynAddr n m + 2*n)`. -/
@[expose]
def detZeroDynCode : Code .standard 84 :=
  (ram[
    dK ← #0;
    dS0 ← dN + dN
  ]).seq
  (Code.loop (.lt dK dS0)
    (ram[
      dS1 ← dDynBase + dK;
      *dS1 ← dZero;
      dK ← dK + dOne
    ]))

/-- Phase 1e: enqueue start interval `[start, start]` with ID `0` into queue `K` and set `H`. -/
@[expose]
def detEnqueueStartCode : Code .standard 84 :=
  (ram[
    *dVLo ← dStart;
    *dVHi ← dStart;
    dS0 ← dStart + dStart;
    dS1 ← dVidBase + dS0;
    *dS1 ← dZero;
    dDynBaseR ← dDynBase;
    dDynLoR ← dStart;
    dDynHiR ← dStart
  ]).seq ((dynSetInsertCode.rename detDynEmbed).seq
  (ram[
    dQHead ← #0;
    dQTail ← #1;
    dMD ← #0
  ]))

/-- Complete Phase 1 (`O(|A|)` preprocessing + initialization). -/
@[expose]
def detInitPhaseCode : Code .standard 84 :=
  detSetupAddrs1Code.seq (detSetupAddrs2Code.seq
  ((edgeDiscPreprocCode.rename detEdEmbed).seq
  (detBuildFinPrefCode.seq (detZeroDynCode.seq detEnqueueStartCode))))

/-- Phase 2 inner loop body: process outgoing rank label `r = Q[dK]` from current vertex `dQHead`,
looking up `[Elo[r], Ehi[r]]` in `H` (`dynSetSearchCode`), inserting & enqueuing if absent
(`dynSetInsertCode`), and appending edge `(dQHead, dstId, Orig[r])` to `outE`. -/
@[expose]
def detInnerEdgeCode : Code .standard 84 :=
  (ram[
    dS0 ← dQBase + dK;
    dS0 ← *dS0;
    dS1 ← dEloBase + dS0;
    dS1 ← *dS1;
    dS2 ← dEhiBase + dS0;
    dS2 ← *dS2;
    dS4 ← dOrigBase + dS0;
    dS4 ← *dS4;
    dDynBaseR ← dDynBase;
    dDynLoR ← dS1;
    dDynHiR ← dS2
  ]).seq ((dynSetSearchCode.rename detDynEmbed).seq
  ((Code.branch (.eq dDynResR dZero)
    ((ram[
      dS3 ← dQTail;
      dS0 ← dS1 + dS2;
      dS0 ← dVidBase + dS0;
      *dS0 ← dS3;
      dS0 ← dVLo + dS3;
      *dS0 ← dS1;
      dS0 ← dVHi + dS3;
      *dS0 ← dS2;
      dQTail ← dQTail + dOne;
      dDynBaseR ← dDynBase;
      dDynLoR ← dS1;
      dDynHiR ← dS2
    ]).seq (dynSetInsertCode.rename detDynEmbed))
    (ram[
      dS0 ← dS1 + dS2;
      dS0 ← dVidBase + dS0;
      dS3 ← *dS0
    ])).seq
  (ram[
    dS0 ← #3;
    dS0 ← dS0 * dMD;
    dS0 ← dOutE + dS0;
    *dS0 ← dQHead;
    dS0 ← dS0 + dOne;
    *dS0 ← dS3;
    dS0 ← dS0 + dOne;
    *dS0 ← dS4;
    dMD ← dMD + dOne;
    dK ← dK + dOne
  ])))

/-- Phase 2 outer BFS step: pop interval `[vLo[dQHead], vHi[dQHead]]`, discover all outgoing
labels & target intervals in `O(1 + occ)` via `edgeDiscQueryCode`, process each edge in `O(1)`
via `detInnerEdgeCode`, and advance `dQHead`. -/
@[expose]
def detBfsStepCode : Code .standard 84 :=
  (ram[
    dS0 ← dVLo + dQHead;
    dS1 ← *dS0;
    dS0 ← dVHi + dQHead;
    dS2 ← *dS0;
    dEdN ← dN;
    dEdM ← dM;
    dEdEb ← dEdBase;
    dEdI ← dS1;
    dEdJ ← dS2
  ]).seq ((edgeDiscQueryCode.rename detEdEmbed).seq
  ((ram[
    dOcc ← dEdOcc;
    dK ← #0
  ]).seq ((Code.loop (.lt dK dOcc) detInnerEdgeCode).seq
  (ram[ dQHead ← dQHead + dOne ]))))

/-- Phase 4: serialize length-prefixed output list `[nD, mD, finD_0..finD_{nD-1}, outE...]`
at `dOutPtr = detOutEAddr + 3 * dMD` using Appendix B `O(1)` prefix-rank final-state checks. -/
@[expose]
def detWriteOutCode : Code .standard 84 :=
  (ram[
    dS0 ← #3;
    dS1 ← dS0 * dMD;
    dOutPtr ← dOutE + dS1;
    dS2 ← #2;
    dS2 ← dS2 + dQTail;
    dS2 ← dS2 + dS1;
    *dOutPtr ← dS2;
    dS0 ← dOutPtr + dOne;
    *dS0 ← dQTail;
    dS0 ← dS0 + dOne;
    *dS0 ← dMD;
    dS1 ← dS0 + dOne;
    dK ← #0
  ]).seq ((Code.loop (.lt dK dQTail)
    ((ram[
      dS0 ← dVLo + dK;
      dS2 ← *dS0;
      dS0 ← dVHi + dK;
      dS3 ← *dS0;
      dS0 ← dFinPref + dS2;
      dS2 ← *dS0;
      dS3 ← dS3 + dOne;
      dS0 ← dFinPref + dS3;
      dS3 ← *dS0;
      dS0 ← dS1 + dK
    ]).seq ((Code.branch (.lt dS2 dS3)
      (ram[ *dS0 ← dOne ])
      (ram[ *dS0 ← dZero ])).seq
    (ram[ dK ← dK + dOne ])))).seq
  ((ram[
    dS1 ← dS1 + dQTail;
    dS2 ← #3;
    dS2 ← dS2 * dMD;
    dK ← #0
  ]).seq (Code.loop (.lt dK dS2)
    (ram[
      dS0 ← dOutE + dK;
      dS3 ← *dS0;
      dS0 ← dS1 + dK;
      *dS0 ← dS3;
      dK ← dK + dOne
    ]))))

/-- Complete structured Word-RAM Wheeler determinization program (`Code .standard 84`). -/
@[expose]
def wheelerDetCode : Code .standard 84 :=
  detInitPhaseCode.seq ((Code.loop (.lt dQHead dQTail) detBfsStepCode).seq detWriteOutCode)

/-- Compiled list-output Word-RAM program returning the pointer `dOutPtr` to the serialized WDFA. -/
@[expose]
def wheelerDetProgram : Program .standard 84 :=
  wheelerDetCode.program dOutPtr

/-! ### Base register invariant and Phase 1 specification (`O(|A|)`) -/

/-- Persistent caller register invariant held throughout BFS and output serialization. -/
@[expose]
def DetBaseRegs (n m : ℕ) (s : Data 84) : Prop :=
  s.regs dN = n ∧ s.regs dM = m ∧ s.regs dEBase = detEBase n ∧
  s.regs dEdBase = detEdAddr n m ∧ s.regs dFinPref = detFinPrefAddr n m ∧
  s.regs dDynBase = detDynAddr n m ∧ s.regs dVidBase = detVidAddr n m ∧
  s.regs dVLo = detVLoAddr n m ∧ s.regs dVHi = detVHiAddr n m ∧
  s.regs dOutE = detOutEAddr n m ∧ s.regs dOne = 1 ∧ s.regs dZero = 0 ∧
  s.regs dOrigBase = edOrigAddr (detEdAddr n m) n m ∧
  s.regs dQBase = edQAddr (detEdAddr n m) n m ∧
  s.regs dEloBase = edEloAddr (detEdAddr n m) n m ∧
  s.regs dEhiBase = edEhiAddr (detEdAddr n m) n m

/-- Transfer `DetBaseRegs` across any step preserving registers `< 21` other than dynamic state. -/
theorem detBaseRegs_of_eq {n m : ℕ} {s t : Data 84} (hB : DetBaseRegs n m s)
    (h : ∀ r : Fin 84, r.val < 21 → r ≠ dStart → r ≠ dQHead → r ≠ dQTail → r ≠ dMD →
      r ≠ dOutPtr → t.regs r = s.regs r) : DetBaseRegs n m t :=
  ⟨(h dN (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hB.1,
   (h dM (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans hB.2.1,
   (h dEBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
     hB.2.2.1,
   (h dEdBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
     hB.2.2.2.1,
   (h dFinPref (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
     hB.2.2.2.2.1,
   (h dDynBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
     hB.2.2.2.2.2.1,
   (h dVidBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
     hB.2.2.2.2.2.2.1,
   (h dVLo (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
     hB.2.2.2.2.2.2.2.1,
   (h dVHi (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
     hB.2.2.2.2.2.2.2.2.1,
   (h dOutE (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
     hB.2.2.2.2.2.2.2.2.2.1,
   (h dOne (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
     hB.2.2.2.2.2.2.2.2.2.2.1,
   (h dZero (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
     hB.2.2.2.2.2.2.2.2.2.2.2.1,
   (h dOrigBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
     hB.2.2.2.2.2.2.2.2.2.2.2.2.1,
   (h dQBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
     hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   (h dEloBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
     hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1,
   (h dEhiBase (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
     hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2⟩

private theorem detSetupAddrs1_spec {n m start w : ℕ} {input : List ℕ}
    (hfit : Fits w (detFinPrefAddr n m + 1))
    (h1 : initListMem input 1 = n) (h2 : initListMem input 2 = m)
    (h3 : initListMem input 3 = start) :
    ∃ z, ExecWithin w detSetupAddrs1Code (Data.init input) z 20 ∧ z.mem = initListMem input ∧
      z.regs dOne = 1 ∧ z.regs dZero = 0 ∧ z.regs dN = n ∧ z.regs dM = m ∧
      z.regs dStart = start ∧ z.regs dEBase = detEBase n ∧
      z.regs dEdBase = detEdAddr n m ∧ z.regs dFinPref = detFinPrefAddr n m := by
  have hmem : (Data.init (r := 84) input).mem = initListMem input := data_init_mem_eq input
  have hFP : detEdAddr n m + 3 * n + 35 * m + 32 = detFinPrefAddr n m := by
    unfold detFinPrefAddr; lia
  have hE : 4 + n = detEBase n := rfl
  have hEd : detEBase n + 3 * m = detEdAddr n m := by unfold detEBase detEdAddr; lia
  refine WP.exists_execWithin (by
    dsimp only [detSetupAddrs1Code]
    wram_exec []
    · exact ⟨hmem, by
        wram_simp, by wram_simp, by wram_simp [hmem, h1],
        by wram_simp [hmem, h2], by wram_simp [hmem, h3],
        by wram_simp [hmem, h1, hE], by wram_simp [hmem, h1, h2, hE, hEd],
        by wram_simp [hmem, h1, h2, hE, hEd, hFP]⟩
    all_goals exact hfit.of_le (by
      rw [hmem]; (try rw [h1]); (try rw [h2]);
      unfold detFinPrefAddr detEdAddr; lia))

private theorem detSetupAddrs2_spec {n m start w : ℕ}
    (hfit : Fits w (detOutEAddr n m)) {s : Data 84}
    (h1 : s.regs dOne = 1) (h0 : s.regs dZero = 0) (hN : s.regs dN = n) (hM : s.regs dM = m)
    (hSt : s.regs dStart = start) (hE : s.regs dEBase = detEBase n)
    (hEd : s.regs dEdBase = detEdAddr n m) (hFP : s.regs dFinPref = detFinPrefAddr n m) :
    ∃ z, ExecWithin w detSetupAddrs2Code s z 19 ∧ z.mem = s.mem ∧
      DetBaseRegs n m z ∧ z.regs dStart = start ∧
      z.regs dEdN = n ∧ z.regs dEdM = m ∧ z.regs dEdEBase = detEBase n ∧
      z.regs dEdEb = detEdAddr n m := by
  have hDyn : detFinPrefAddr n m + n + 1 = detDynAddr n m := rfl
  have hVid : detDynAddr n m + (n + n) = detVidAddr n m := by unfold detVidAddr; lia
  have hVLo : detVidAddr n m + (n + n) = detVLoAddr n m := by unfold detVLoAddr; lia
  have hVHi : detVLoAddr n m + (n + n) = detVHiAddr n m := by unfold detVHiAddr; lia
  have hOut : detVHiAddr n m + (n + n) = detOutEAddr n m := by unfold detOutEAddr; lia
  have hOrig : detEdAddr n m + n + 2 + m + m = edOrigAddr (detEdAddr n m) n m := by lia
  have hQ : edOrigAddr (detEdAddr n m) n m + m = edQAddr (detEdAddr n m) n m := by lia
  have hElo : edQAddr (detEdAddr n m) n m + m = edEloAddr (detEdAddr n m) n m := by lia
  have hEhi : edEloAddr (detEdAddr n m) n m + m = edEhiAddr (detEdAddr n m) n m := by lia
  refine WP.exists_execWithin (by
    dsimp only [detSetupAddrs2Code]
    wram_exec [h1, hN, hM, hE, hEd, hFP]
    · exact ⟨rfl, ⟨by wram_simp [hN], by
        wram_simp [hM], by wram_simp [hE],
        by wram_simp [hEd], by wram_simp [hFP], by wram_simp [hDyn],
        by wram_simp [hDyn, hVid], by wram_simp [hDyn, hVid, hVLo],
        by wram_simp [hDyn, hVid, hVLo, hVHi], by wram_simp [hDyn, hVid, hVLo, hVHi, hOut],
        by wram_simp [h1], by wram_simp [h0], by wram_simp [hOrig], by wram_simp [hOrig, hQ],
        by wram_simp [hOrig, hQ, hElo], by wram_simp [hOrig, hQ, hElo, hEhi]⟩,
        by wram_simp [hSt], by wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
    all_goals exact hfit.of_le (by lia))

private theorem detBuildFinPref_spec {n m w : ℕ} {α : Type*}
    {A : Automaton (Fin n) α} (hfit : Fits w (detFinPrefAddr n m + n + 1)) {s : Data 84}
    (hB : DetBaseRegs n m s)
    (hacc : ∀ v : Fin n, s.mem (4 + v.val) = if v ∈ A.accept then 1 else 0) :
    ∃ y, ExecWithin w detBuildFinPrefCode s y (8 * n + 6) ∧
      (∀ r : Fin 84, r ≠ dK → r ≠ dS0 → r ≠ dS1 → r ≠ dS2 → r ≠ dS3 → y.regs r = s.regs r) ∧
      (∀ k ≤ n, y.mem (detFinPrefAddr n m + k) = detAcceptRank A k) ∧
      Modifies (Block.mk (detFinPrefAddr n m) (n + 1)).footprint s.mem y.mem := by
  let init4 : Code .standard 84 := ram[ *dFinPref ← dZero; dK ← #0; dS0 ← #0; dS1 ← #4 ]
  obtain ⟨s₀, hs₀, hs₀_reg, hs₀_K, hs₀_S0, hs₀_S1, hs₀_mem⟩ :
      ∃ z, ExecWithin w init4 s z 4 ∧
        (∀ r : Fin 84, r ≠ dK → r ≠ dS0 → r ≠ dS1 → z.regs r = s.regs r) ∧
        z.regs dK = 0 ∧ z.regs dS0 = 0 ∧ z.regs dS1 = 4 ∧
        z.mem = Function.update s.mem (detFinPrefAddr n m) 0 := by
      refine WP.exists_execWithin (by
      dsimp only [init4]
      wram_exec [hB.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.2.1]
      · exact ⟨fun r h1 h2 h3 ↦ by
          wram_simp [h1, h2, h3], by wram_simp, by wram_simp,
          by wram_simp, by wram_simp⟩
      · exact hfit.of_le (by unfold detFinPrefAddr detEdAddr; lia))
  let body : Code .standard 84 := ram[
    dS2 ← dS1 + dK; dS3 ← *dS2; dS0 ← dS0 + dS3; dK ← dK + dOne;
    dS2 ← dFinPref + dK; *dS2 ← dS0 ]
  let Inv (k : ℕ) (t : Data 84) : Prop :=
    (∀ r : Fin 84, r ≠ dK → r ≠ dS0 → r ≠ dS1 → r ≠ dS2 → r ≠ dS3 → t.regs r = s.regs r) ∧
    k ≤ n ∧ t.regs dS0 = detAcceptRank A k ∧ t.regs dS1 = 4 ∧
    (∀ j ≤ k, t.mem (detFinPrefAddr n m + j) = detAcceptRank A j) ∧
    Modifies (Block.mk (detFinPrefAddr n m) (n + 1)).footprint s.mem t.mem
  obtain ⟨y, hy, hInvy, _⟩ := ExecWithin.loop_count (w := w) (index := dK) (limit := dN)
    (N := n) (T := 6) (body := body) (x := s₀) Inv
    (fun t ht ↦
      (ht.1 dN (by
        decide) (by decide) (by decide) (by decide) (by decide)).trans hB.1) (by
    intro t ht hlt
    obtain ⟨hreg, _, hS0, hS1, hdone, hmod⟩ := ht
    set k := t.regs dK with hk_reg
    have hFP : t.regs dFinPref = detFinPrefAddr n m :=
      (hreg dFinPref (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hB.2.2.2.2.1
    have h1 : t.regs dOne = 1 :=
      (hreg dOne (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        hB.2.2.2.2.2.2.2.2.2.2.1
    have hm_acc : t.mem (4 + k) = if (⟨k, hlt⟩ : Fin n) ∈ A.accept then 1 else 0 := by
      rw [hmod _ (by simp only [Block.mem_footprint, Block.Owns, detFinPrefAddr, detEdAddr]; lia)]
      exact hacc ⟨k, hlt⟩
    have hrank_le : detAcceptRank A (k + 1) ≤ n := detAcceptRank_le A (k + 1)
    have hstep_rank : detAcceptRank A k + (if (⟨k, hlt⟩ : Fin n) ∈ A.accept then 1 else 0) =
        detAcceptRank A (k + 1) := (detAcceptRank_succ A hlt).symm
    obtain ⟨t', ht', ht'_reg, ht'_K, ht'_S0, ht'_mem⟩ :
        ∃ z, ExecWithin w body t z 6 ∧
          (∀ r : Fin 84, r ≠ dK → r ≠ dS0 → r ≠ dS2 → r ≠ dS3 → z.regs r = t.regs r) ∧
          z.regs dK = k + 1 ∧ z.regs dS0 = detAcceptRank A (k + 1) ∧
          z.mem = Function.update t.mem (detFinPrefAddr n m + (k + 1))
            (detAcceptRank A (k + 1)) := by
        refine WP.exists_execWithin (by
        dsimp only [body]
        wram_exec [hFP, h1, hS0, hS1, ← hk_reg]
        · exact ⟨fun r h1 h2 h3 h4 ↦ by
            wram_simp [h1, h2, h3, h4], by wram_simp,
            by wram_simp [hm_acc, hstep_rank], by wram_simp [hm_acc, hstep_rank]⟩
        · exact hfit.of_le (by unfold detFinPrefAddr detEdAddr; lia))
    refine ⟨t', ht',
      ⟨fun r h1 h2 h3 h4 h5 ↦ (ht'_reg r h1 h2 h4 h5).trans (hreg r h1 h2 h3 h4 h5),
       by lia, ht'_S0, (ht'_reg dS1 (by decide) (by decide) (by decide) (by decide)).trans hS1,
       ?_, ?_⟩, ht'_K⟩
    · intro j hj
      by_cases hjeq : j = k + 1
      · subst hjeq; rw [ht'_mem, Function.update_self]
      · rw [ht'_mem, Function.update_of_ne (by omega)]; exact hdone j (by omega)
    · intro a ha
      have hne : a ≠ detFinPrefAddr n m + (k + 1) := fun h ↦ ha (by
        simp only [Block.mem_footprint, Block.Owns, h]; lia)
      rw [ht'_mem, Function.update_of_ne hne]; exact hmod a ha)
    (by rw [hs₀_K]; exact Nat.zero_le _)
    ⟨fun r h1 h2 h3 _ _ ↦ hs₀_reg r h1 h2 h3,
     by rw [hs₀_K]; exact Nat.zero_le _, by rw [hs₀_K, hs₀_S0, detAcceptRank_zero], hs₀_S1,
     fun j hj ↦ by
       rw [hs₀_K] at hj
       have hj0 : j = 0 := by omega
       subst hj0
       rw [hs₀_mem, Nat.add_zero, Function.update_self, detAcceptRank_zero],
     fun a ha ↦ by
       have hne : a ≠ detFinPrefAddr n m := fun h ↦ ha (by
         simp only [Block.mem_footprint, Block.Owns, h]; lia)
       rw [hs₀_mem, Function.update_of_ne hne]⟩
  have hchain := hs₀.seq hy
  rw [hs₀_K, Nat.sub_zero] at hchain
  exact ⟨y, hchain.mono (by lia), hInvy.1, hInvy.2.2.2.2.1, hInvy.2.2.2.2.2⟩

private theorem detZeroDyn_spec {n m w : ℕ}
    (hw : 0 < w) (hfit : Fits w (detDynAddr n m + 2 * n)) {s : Data 84} (hB : DetBaseRegs n m s) :
    ∃ y, ExecWithin w detZeroDynCode s y (10 * n + 4) ∧
      (∀ r : Fin 84, r ≠ dK → r ≠ dS0 → r ≠ dS1 → y.regs r = s.regs r) ∧
      DynSetRep (n := n) w (detDynAddr n m) y.mem ∅ ∧
      Modifies (Block.mk (detDynAddr n m) (2 * n)).footprint s.mem y.mem := by
  let init2 : Code .standard 84 := ram[ dK ← #0; dS0 ← dN + dN ]
  obtain ⟨s₀, hs₀, hs₀_reg, hs₀_K, hs₀_S0, hs₀_mem⟩ :
      ∃ z, ExecWithin w init2 s z 2 ∧
        (∀ r : Fin 84, r ≠ dK → r ≠ dS0 → z.regs r = s.regs r) ∧
        z.regs dK = 0 ∧ z.regs dS0 = 2 * n ∧ z.mem = s.mem := by
      refine WP.exists_execWithin (by
      dsimp only [init2]
      wram_exec [hB.1]
      exact ⟨fun r h1 h2 ↦ by wram_simp [h1, h2], by wram_simp, by wram_simp; omega, rfl⟩)
  let body : Code .standard 84 := ram[ dS1 ← dDynBase + dK; *dS1 ← dZero; dK ← dK + dOne ]
  let Inv (k : ℕ) (t : Data 84) : Prop :=
    (∀ r : Fin 84, r ≠ dK → r ≠ dS0 → r ≠ dS1 → t.regs r = s.regs r) ∧
    t.regs dS0 = 2 * n ∧ k ≤ 2 * n ∧
    (∀ q < k, t.mem (detDynAddr n m + q) = 0) ∧
    Modifies (Block.mk (detDynAddr n m) (2 * n)).footprint s.mem t.mem
  obtain ⟨y, hy, hInvy, _⟩ := ExecWithin.loop_count (w := w) (index := dK) (limit := dS0)
    (N := 2 * n) (T := 3) (body := body) (x := s₀) Inv (fun _ ht ↦ ht.2.1) (by
    intro t ht hlt
    obtain ⟨hreg, hS0, _, hzero, hmod⟩ := ht
    set k := t.regs dK with hk_reg
    have hD : t.regs dDynBase = detDynAddr n m :=
      (hreg dDynBase (by decide) (by decide) (by decide)).trans hB.2.2.2.2.2.1
    have h1 : t.regs dOne = 1 :=
      (hreg dOne (by decide) (by decide) (by decide)).trans hB.2.2.2.2.2.2.2.2.2.2.1
    have h0 : t.regs dZero = 0 :=
      (hreg dZero (by decide) (by decide) (by decide)).trans hB.2.2.2.2.2.2.2.2.2.2.2.1
    refine WP.exists_execWithin (by
      dsimp only [body]
      wram_exec [hD, h1, h0, ← hk_reg]
      · refine ⟨⟨fun r h1 h2 h3 ↦ by
          wram_simp [h1, h2, h3]; exact hreg r h1 h2 h3,
          by wram_simp [hS0], by omega, ?_, ?_⟩, by wram_simp⟩
        · intro q hq
          by_cases hqk : q = k
          · subst hqk; wram_simp [Data.write_mem, Data.set_mem, Function.update_self]
          · have hne : detDynAddr n m + q ≠ detDynAddr n m + k := by
              lia
            wram_simp [Data.write_mem, Data.set_mem, Function.update_of_ne hne]
            exact hzero q (by lia)
        · intro a ha
          have hne : a ≠ detDynAddr n m + k := fun h ↦ ha (by
            simp only [Block.mem_footprint, Block.Owns, h]; lia)
          wram_simp [Data.write_mem, Data.set_mem, Function.update_of_ne hne]; exact hmod a ha))
    (by rw [hs₀_K]; exact Nat.zero_le _)
    ⟨fun r h1 h2 _ ↦ hs₀_reg r h1 h2, hs₀_S0, by
     rw [hs₀_K]; exact Nat.zero_le _,
     fun _ h ↦ by rw [hs₀_K] at h; lia, fun a _ ↦ congrFun hs₀_mem a⟩
  have hchain := hs₀.seq hy
  rw [hs₀_K, Nat.sub_zero] at hchain
  have hrep : DynSetRep (n := n) w (detDynAddr n m) y.mem ∅ :=
    dynSetRep_empty hw (fun q hq ↦
      hInvy.2.2.2.1 q (lt_of_lt_of_le hq (dynSetWords_le_two_mul hw)))
  exact ⟨y, hchain.mono (by lia), hInvy.1, hrep, hInvy.2.2.2.2⟩

/-- **Phase 1 (`detInitPhaseCode`) specification**: from `Data.init input` encoding a sorted WNFA
`A` (`m = A.numEdges`), runs in at most `46 * n + 673 * m + 440` (`O(|A|)`) instructions,
establishing `DetBaseRegs n m`, `EdgeDiscRep A code m (detEdAddr n m)`, Appendix B prefix sums
`finPref[0..n] = acceptRank A (0..n)`, `DynSetRep` containing `{Interval.singleton A.start}`,
and BFS queue `[0, 1)` holding `Interval.singleton A.start` with `vid[2 * A.start] = 0`,
`dQHead = 0`, `dQTail = 1`, `dMD = 0`. -/
theorem detInitPhaseCode_spec {n w : ℕ} {α : Type*} [LinearOrder α]
    {A : Automaton (Fin n) α} {code : α ↪o ℕ} {input : List ℕ}
    (hA : A.IsWheelerNFA) (hIn : WNFAInputEncodes A code input)
    (hfit : Fits w (detOutEAddr n A.numEdges)) :
    let m := A.numEdges
    ∃ y, ExecWithin w detInitPhaseCode (Data.init input) y (46 * n + 673 * m + 440) ∧
      DetBaseRegs n m y ∧
      y.regs dQHead = 0 ∧ y.regs dQTail = 1 ∧ y.regs dMD = 0 ∧
      EdgeDiscRep A code m (detEdAddr n m) y.mem ∧
      (∀ k ≤ n, y.mem (detFinPrefAddr n m + k) = detAcceptRank A k) ∧
      DynSetRep (n := n) w (detDynAddr n m) y.mem {Interval.singleton A.start} ∧
      y.mem (detVLoAddr n m) = A.start.val ∧ y.mem (detVHiAddr n m) = A.start.val ∧
      y.mem (detVidAddr n m + (Interval.singleton A.start).endpointSum) = 0 := by
  intro m
  change Fits w (detOutEAddr n m) at hfit
  have hn1 : 1 ≤ n := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le _) A.start.isLt)
  have hw : 0 < w := by
    by_contra h0
    have hw0 : w = 0 := by lia
    subst hw0
    have hlt : detOutEAddr n m < 2 ^ 0 := hfit
    lia
  have hfit_fp : Fits w (detFinPrefAddr n m + 1) := hfit.of_le (by lia)
  have hfit_fpn : Fits w (detFinPrefAddr n m + n + 1) := hfit.of_le (by lia)
  have hfit_dyn : Fits w (detDynAddr n m + 2 * n) := hfit.of_le (by lia)
  -- Phase 1a + 1b: setup addresses
  obtain ⟨s₁, hs₁, hs₁_mem, s₁1, s₁0, s₁N, s₁M, s₁St, s₁E, s₁Ed, s₁FP⟩ :=
    detSetupAddrs1_spec (input := input) hfit_fp
      (by simp only [initListMem, Nat.one_ne_zero, ↓reduceIte, Nat.sub_self]; exact hIn.n_eq)
      (by simp only [initListMem, show (2 : ℕ) ≠ 0 by decide, ↓reduceIte]; exact hIn.m_eq)
      (by simp only [initListMem, show (3 : ℕ) ≠ 0 by decide, ↓reduceIte]; exact hIn.start_eq)
  obtain ⟨s₂, hs₂, hs₂_mem, hB₂, s₂St, s₂eN, s₂eM, s₂eE, s₂eEb⟩ :=
    detSetupAddrs2_spec hfit s₁1 s₁0 s₁N s₁M s₁St s₁E s₁Ed s₁FP
  have hs₂_init : s₂.mem = initListMem input := hs₂_mem.trans hs₁_mem
  -- Phase 1 (edge discovery preproc)
  have hfit_ed : Fits w (detEdAddr n m + edSpace n m) := hfit.of_le (by lia)
  have hfit_e : Fits w (detEBase n + 3 * m) := hfit.of_le (by lia)
  have hE_disj : ∀ j < 3 * m, ¬ (Block.mk (detEdAddr n m) (edSpace n m)).Owns (detEBase n + j) :=
    fun j hj ho ↦ by simp only [Block.Owns, detEdAddr, detEBase] at ho; lia
  have hInE : EdgeListEncodes A code m (detEBase n) (s₂.comap detEdEmbed).mem := by
    rw [Data.comap_mem, hs₂_init]; exact hIn.edges_ok
  obtain ⟨yEd, hyEd, _, _, _, _, hEdRep₃, hmodEd⟩ :=
    edgeDiscPreprocCode_spec hA.isWheeler hInE
      hfit_ed hfit_e hE_disj (x := s₂.comap detEdEmbed) s₂eN s₂eM s₂eE s₂eEb
  let s₃ := yEd.extend detEdEmbed s₂
  have hs₃ : ExecWithin w (edgeDiscPreprocCode.rename detEdEmbed) s₂ s₃ (28 * n + 673 * m + 360) :=
    hyEd.rename detEdEmbed_injective
  have hs₃_reg : ∀ r : Fin 84, r.val < 28 → s₃.regs r = s₂.regs r := fun r hr ↦ by
    dsimp only [s₃]; rw [Data.extend_regs_of_notMem]
    rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp only [detEdEmbed] at this; omega
  have hB₃ : DetBaseRegs n m s₃ := detBaseRegs_of_eq hB₂ (fun r hr _ _ _ _ _ ↦ hs₃_reg r (by omega))
  have s₃St : s₃.regs dStart = A.start.val := (hs₃_reg dStart (by decide)).trans s₂St
  -- Phase 1c: build `finPref[0..n]`
  have hs₃_acc : ∀ v : Fin n, s₃.mem (4 + v.val) = if v ∈ A.accept then 1 else 0 := fun v ↦ by
    change yEd.mem (4 + v.val) = _
    rw [hmodEd _ (by simp only [Block.mem_footprint, Block.Owns, detEdAddr]; lia),
      Data.comap_mem, hs₂_init]
    simp only [initListMem, show 4 + v.val ≠ 0 by lia, ↓reduceIte,
      show 4 + v.val - 1 = 3 + v.val by lia]
    exact hIn.accept_eq v
  obtain ⟨s₄, hs₄, hs₄_reg, hFP₄, hmodFP⟩ := detBuildFinPref_spec hfit_fpn hB₃ hs₃_acc
  have hs₄_r : ∀ r : Fin 84, r.val < 22 → s₄.regs r = s₃.regs r := fun r hr ↦
    hs₄_reg r (fun h ↦ by
      subst h; simp at hr) (fun h ↦ by
      subst h; simp at hr)
      (fun h ↦ by
      subst h; simp at hr) (fun h ↦ by subst h; simp at hr)
      (fun h ↦ by subst h; simp at hr)
  have hB₄ : DetBaseRegs n m s₄ := detBaseRegs_of_eq hB₃ (fun r hr _ _ _ _ _ ↦ hs₄_r r (by omega))
  -- Phase 1d: zero `dynBase[0..2*n-1]`
  obtain ⟨s₅, hs₅, hs₅_reg, hDyn₅, hmodDynZ⟩ := detZeroDyn_spec hw hfit_dyn hB₄
  have hs₅_r : ∀ r : Fin 84, r.val < 22 → s₅.regs r = s₄.regs r := fun r hr ↦
    hs₅_reg r (fun h ↦ by
      subst h; simp at hr) (fun h ↦ by
      subst h; simp at hr)
      (fun h ↦ by subst h; simp at hr)
  have hB₅ : DetBaseRegs n m s₅ := detBaseRegs_of_eq hB₄ (fun r hr _ _ _ _ _ ↦ hs₅_r r (by omega))
  have s₅St : s₅.regs dStart = A.start.val :=
    (hs₅_r dStart (by decide)).trans ((hs₄_r dStart (by decide)).trans s₃St)
  -- Phase 1e: enqueue start interval `[A.start, A.start]`
  let enq1 : Code .standard 84 := ram[
    *dVLo ← dStart; *dVHi ← dStart; dS0 ← dStart + dStart; dS1 ← dVidBase + dS0; *dS1 ← dZero;
    dDynBaseR ← dDynBase; dDynLoR ← dStart; dDynHiR ← dStart ]
  obtain ⟨s₆, hs₆, hs₆_r, s₆dB, s₆dL, s₆dH, hs₆_mem⟩ :
      ∃ z, ExecWithin w enq1 s₅ z 8 ∧
        (∀ r : Fin 84, r.val < 22 → z.regs r = s₅.regs r) ∧
        z.regs dDynBaseR = detDynAddr n m ∧ z.regs dDynLoR = A.start.val ∧
        z.regs dDynHiR = A.start.val ∧
        z.mem = Function.update (Function.update (Function.update s₅.mem (detVLoAddr n m)
          A.start.val) (detVHiAddr n m) A.start.val)
          (detVidAddr n m + (A.start.val + A.start.val)) 0 := by
      refine WP.exists_execWithin (by
      dsimp only [enq1]
      wram_exec [s₅St, hB₅.2.2.2.2.2.1, hB₅.2.2.2.2.2.2.1, hB₅.2.2.2.2.2.2.2.1,
        hB₅.2.2.2.2.2.2.2.2.1, hB₅.2.2.2.2.2.2.2.2.2.2.2.1]
      · refine ⟨fun r hr ↦ ?_, by
        wram_simp, by wram_simp, by wram_simp, by wram_simp⟩
        have h1 : r ≠ dS0 := fun h ↦ by subst h; simp at hr
        have h2 : r ≠ dS1 := fun h ↦ by subst h; simp at hr
        have h3 : r ≠ dDynBaseR := fun h ↦ by subst h; simp [dDynBaseR, detDynEmbed] at hr
        have h4 : r ≠ dDynLoR := fun h ↦ by subst h; simp [dDynLoR, detDynEmbed] at hr
        have h5 : r ≠ dDynHiR := fun h ↦ by subst h; simp [dDynHiR, detDynEmbed] at hr
        wram_simp [h1, h2, h3, h4, h5]
      · exact hfit.of_le (by
          have := A.start.isLt
          unfold detOutEAddr detVHiAddr detVLoAddr detVidAddr; lia))
  have hs₆_dyn : DynSetRep (n := n) w (detDynAddr n m) s₆.mem ∅ := by
    refine dynSetRep_empty hw (fun q hq ↦ ?_)
    have hq2 : q < 2 * n := lt_of_lt_of_le hq (dynSetWords_le_two_mul hw)
    have h1 : detDynAddr n m + q ≠ detVidAddr n m + (A.start.val + A.start.val) := by
      unfold detVidAddr; lia
    have h2 : detDynAddr n m + q ≠ detVHiAddr n m := by
      unfold detVHiAddr detVLoAddr detVidAddr; lia
    have h3 : detDynAddr n m + q ≠ detVLoAddr n m := by unfold detVLoAddr detVidAddr; lia
    rw [hs₆_mem, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.zero_testBit]
    by_cases hbw : b < w
    · by_cases hlt : q * w + b < dynSetBits n
      · have hdiv : (q * w + b) / w = q := by
          rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hbw, Nat.add_zero]
        have hmod : (q * w + b) % w = b := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hbw]
        have hff := (hDyn₅.bit_iff (q * w + b) hlt).not.2 (by simp)
        rw [hdiv, hmod] at hff; exact Bool.eq_false_iff.2 hff
      · have hdiv : (q * w + b) / w = q := by
          rw [Nat.mul_comm, Nat.mul_add_div hw, Nat.div_eq_of_lt hbw, Nat.add_zero]
        have hmod : (q * w + b) % w = b := by
          rw [Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hbw]
        have htot : q * w + b < dynSetWords n w * w := by
          have : (q + 1) * w ≤ dynSetWords n w * w := Nat.mul_le_mul_right w (by omega)
          rw [Nat.add_mul, one_mul] at this; omega
        have hpz := hDyn₅.pad_zero (q * w + b) (by omega) htot
        rw [hdiv, hmod] at hpz; exact hpz
    · exact Nat.testBit_lt_two_pow ((hDyn₅.words_fit q hq).trans_le (Nat.pow_le_pow_right
        (by omega) (by omega)))
  have hfit_2n : Fits w (2 * n) := hfit.of_le (by
    unfold detOutEAddr detVHiAddr detVLoAddr detVidAddr detDynAddr; lia)
  have hfit_dynW : Fits w (detDynAddr n m + dynSetWords n w) := hfit_dyn.of_le (by
    have := dynSetWords_le_two_mul (n := n) hw; lia)
  obtain ⟨yDyn, hyDyn, hDyn₇, hmodDynI, _, _, _⟩ :=
    dynSetInsert_spec (n := n) (w := w) (base := detDynAddr n m) (S := ∅)
      hw hfit_2n hfit_dynW (I := Interval.singleton A.start) (x := s₆.comap detDynEmbed)
      hs₆_dyn s₆dB s₆dL s₆dH
  let s₇ := yDyn.extend detDynEmbed s₆
  have hs₇ : ExecWithin w (dynSetInsertCode.rename detDynEmbed) s₆ s₇ 10 :=
    hyDyn.rename detDynEmbed_injective
  have hs₇_r : ∀ r : Fin 84, r.val < 22 → s₇.regs r = s₅.regs r := fun r hr ↦ by
    have h1 : s₇.regs r = s₆.regs r := by
      dsimp only [s₇]; rw [Data.extend_regs_of_notMem]
      rintro ⟨i, hi⟩; have := congrArg Fin.val hi; simp only [detDynEmbed] at this; omega
    exact h1.trans (hs₆_r r hr)
  let initQ : Code .standard 84 := ram[ dQHead ← #0; dQTail ← #1; dMD ← #0 ]
  obtain ⟨y, hy, hy_r, hyH, hyT, hyMD, hy_mem⟩ :
      ∃ z, ExecWithin w initQ s₇ z 3 ∧
        (∀ r : Fin 84, r ≠ dQHead → r ≠ dQTail → r ≠ dMD → z.regs r = s₇.regs r) ∧
        z.regs dQHead = 0 ∧ z.regs dQTail = 1 ∧ z.regs dMD = 0 ∧ z.mem = yDyn.mem := by
      refine WP.exists_execWithin (by
      dsimp only [initQ]
      wram_exec []
      exact ⟨fun r h1 h2 h3 ↦ by
        wram_simp [h1, h2, h3], by wram_simp, by wram_simp,
        by wram_simp, rfl⟩)
  have hy_eq_s₅_outside : ∀ a, ¬ (Block.mk (detDynAddr n m) (8 * n)).Owns a →
      y.mem a = s₅.mem a := fun a ha ↦ by
    simp only [Block.Owns] at ha
    have h1 : a ∉ (Block.mk (detDynAddr n m) (dynSetWords n w)).footprint := by
      have := dynSetWords_le_two_mul (n := n) hw
      simp only [Block.mem_footprint, Block.Owns]; lia
    have h2 : a ≠ detVidAddr n m + (A.start.val + A.start.val) := by
      have := A.start.isLt; unfold detVidAddr; lia
    have h3 : a ≠ detVHiAddr n m := by unfold detVHiAddr detVLoAddr detVidAddr; lia
    have h4 : a ≠ detVLoAddr n m := by unfold detVLoAddr detVidAddr; lia
    rw [hy_mem, hmodDynI a h1, Data.comap_mem, hs₆_mem,
      Function.update_of_ne h2, Function.update_of_ne h3, Function.update_of_ne h4]
  have hy_ed : EdgeDiscRep A code m (detEdAddr n m) y.mem := by
    refine edgeDiscRep_of_modifies_disj
      (S := (Block.mk (detFinPrefAddr n m) (n + 1 + 8 * n)).footprint)
      hEdRep₃ ?_ (fun a ha hm ↦ by
        simp only [Block.mem_footprint, Block.Owns, detFinPrefAddr] at ha hm; lia)
    intro a ha
    simp only [Block.mem_footprint, Block.Owns] at ha
    rw [hy_eq_s₅_outside a (by simp only [Block.Owns, detDynAddr]; lia),
      hmodDynZ a (by simp only [Block.mem_footprint, Block.Owns, detDynAddr]; lia),
      hmodFP a (by simp only [Block.mem_footprint, Block.Owns]; lia)]
    rfl
  have hy_fp : ∀ k ≤ n, y.mem (detFinPrefAddr n m + k) = detAcceptRank A k := fun k hk ↦ by
    rw [hy_eq_s₅_outside _ (by simp only [Block.Owns, detDynAddr]; lia),
      hmodDynZ _ (by simp only [Block.mem_footprint, Block.Owns, detDynAddr]; lia)]
    exact hFP₄ k hk
  have hdisj_dyn : ∀ a, (Block.mk (detVidAddr n m) (6 * n)).Owns a →
      a ∉ (Block.mk (detDynAddr n m) (dynSetWords n w)).footprint := fun a ha hm ↦ by
    have := dynSetWords_le_two_mul (n := n) hw
    simp only [Block.mem_footprint, Block.Owns, detVidAddr] at ha hm; lia
  have hB_y : DetBaseRegs n m y :=
    detBaseRegs_of_eq hB₅ (fun r hr _ hH hT hMD _ ↦ (hy_r r hH hT hMD).trans (hs₇_r r (by lia)))
  have hsin : insert (Interval.singleton A.start) (∅ : Finset (Interval n)) =
      {Interval.singleton A.start} := by ext; simp
  refine ⟨y, (hs₁.seq (hs₂.seq (hs₃.seq (hs₄.seq (hs₅.seq (hs₆.seq (hs₇.seq hy))))))).mono
      (by lia),
    hB_y, hyH, hyT, hyMD, hy_ed, hy_fp,
    by simpa only [hy_mem, hsin] using hDyn₇, ?_, ?_, ?_⟩
  · rw [hy_mem, hmodDynI _ (hdisj_dyn _ (by simp only [Block.Owns, detVLoAddr, detVidAddr]; lia)),
      Data.comap_mem, hs₆_mem,
      Function.update_of_ne (by have := A.start.isLt; unfold detVLoAddr detVidAddr; lia),
      Function.update_of_ne (by unfold detVHiAddr; lia), Function.update_self]
  · rw [hy_mem, hmodDynI _ (hdisj_dyn _ (by
    simp only [Block.Owns, detVHiAddr, detVLoAddr, detVidAddr]; lia)),
      Data.comap_mem, hs₆_mem,
      Function.update_of_ne (by
        have := A.start.isLt; unfold detVHiAddr detVLoAddr detVidAddr; lia),
      Function.update_self]
  · simp only [Interval.endpointSum_eq, Interval.singleton_lo, Interval.singleton_hi]
    rw [hy_mem, hmodDynI _ (hdisj_dyn _ (by
      have := A.start.isLt; simp only [Block.Owns, detVidAddr]; lia)),
      Data.comap_mem, hs₆_mem, Function.update_self]

/-! ### Phase 4 (`detWriteOutCode`, Appendix B) specification (`O(|D|)`) -/

private theorem detWriteHdr_spec {n m nD mD w : ℕ}
    (hfit : Fits w (detMaxWord n m nD mD)) {s : Data 84} (hB : DetBaseRegs n m s)
    (hT : s.regs dQTail = nD) (hMD : s.regs dMD = mD) :
    let hdrCode : Code .standard 84 := ram[
      dS0 ← #3; dS1 ← dS0 * dMD; dOutPtr ← dOutE + dS1;
      dS2 ← #2; dS2 ← dS2 + dQTail; dS2 ← dS2 + dS1;
      *dOutPtr ← dS2; dS0 ← dOutPtr + dOne; *dS0 ← dQTail;
      dS0 ← dS0 + dOne; *dS0 ← dMD; dS1 ← dS0 + dOne; dK ← #0 ]
    ∃ z, ExecWithin w hdrCode s z 13 ∧
      DetBaseRegs n m z ∧ z.regs dQTail = nD ∧ z.regs dMD = mD ∧
      z.regs dOutPtr = detOutPtr n m mD ∧ z.regs dS1 = detOutPtr n m mD + 3 ∧ z.regs dK = 0 ∧
      z.mem = Function.update (Function.update (Function.update s.mem
        (detOutPtr n m mD) (2 + nD + 3 * mD))
        (detOutPtr n m mD + 1) nD) (detOutPtr n m mD + 2) mD := by
  intro hdrCode
  have hP : detOutEAddr n m + 3 * mD = detOutPtr n m mD := rfl
  refine WP.exists_execWithin (by
    dsimp only [hdrCode]
    wram_exec [hB.2.2.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.2.2.1, hT, hMD]
    · exact ⟨⟨by wram_simp [hB.1], by
        wram_simp [hB.2.1], by wram_simp [hB.2.2.1],
        by wram_simp [hB.2.2.2.1], by wram_simp [hB.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.1],
        by wram_simp [hB.2.2.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.2.2.1],
        by wram_simp [hB.2.2.2.2.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.2.2.2.2.1],
        by wram_simp [hB.2.2.2.2.2.2.2.2.2.2.1], by wram_simp [hB.2.2.2.2.2.2.2.2.2.2.2.1],
        by wram_simp [hB.2.2.2.2.2.2.2.2.2.2.2.2.1],
        by wram_simp [hB.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
        by wram_simp [hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
        by wram_simp [hB.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩,
        by wram_simp [hT], by wram_simp [hMD], by wram_simp [hP],
        by wram_simp [hP], by wram_simp, by wram_simp [hP]⟩
    all_goals exact hfit.of_le (by
      unfold detMaxWord; (try unfold detOutEAddr); (try unfold detVHiAddr);
      (try unfold detVLoAddr); (try unfold detVidAddr); (try unfold detDynAddr);
      (try unfold detFinPrefAddr); (try unfold detEdAddr); lia))

private theorem detWriteFinStep_spec {n m nD mD w k lo hi c1 c2 : ℕ}
    (hfit : Fits w (detMaxWord n m nD mD)) (hk : k < nD)
    (hlo : lo < n) (hhi : hi < n)
    {t : Data 84} (hB : DetBaseRegs n m t) (hT : t.regs dQTail = nD) (hMD : t.regs dMD = mD)
    (hOP : t.regs dOutPtr = detOutPtr n m mD) (hS1 : t.regs dS1 = detOutPtr n m mD + 3)
    (hK : t.regs dK = k)
    (hmlo : t.mem (detVLoAddr n m + k) = lo) (hmhi : t.mem (detVHiAddr n m + k) = hi)
    (hmc1 : t.mem (detFinPrefAddr n m + lo) = c1)
    (hmc2 : t.mem (detFinPrefAddr n m + (hi + 1)) = c2) :
    let body : Code .standard 84 :=
      (ram[
        dS0 ← dVLo + dK; dS2 ← *dS0; dS0 ← dVHi + dK; dS3 ← *dS0;
        dS0 ← dFinPref + dS2; dS2 ← *dS0; dS3 ← dS3 + dOne;
        dS0 ← dFinPref + dS3; dS3 ← *dS0; dS0 ← dS1 + dK ]).seq
      ((Code.branch (.lt dS2 dS3) (ram[ *dS0 ← dOne ]) (ram[ *dS0 ← dZero ])).seq
      (ram[ dK ← dK + dOne ]))
    ∃ t', ExecWithin w body t t' 14 ∧ DetBaseRegs n m t' ∧ t'.regs dQTail = nD ∧
      t'.regs dMD = mD ∧ t'.regs dOutPtr = detOutPtr n m mD ∧
      t'.regs dS1 = detOutPtr n m mD + 3 ∧ t'.regs dK = k + 1 ∧
      t'.mem = Function.update t.mem (detOutPtr n m mD + 3 + k) (if c1 < c2 then 1 else 0) := by
  intro body
  let p1 : Code .standard 84 := ram[
    dS0 ← dVLo + dK; dS2 ← *dS0; dS0 ← dVHi + dK; dS3 ← *dS0;
    dS0 ← dFinPref + dS2; dS2 ← *dS0; dS3 ← dS3 + dOne;
    dS0 ← dFinPref + dS3; dS3 ← *dS0; dS0 ← dS1 + dK ]
  obtain ⟨u, hu, hu_reg, hu0, hu2, hu3, hu_mem⟩ :
      ∃ z, ExecWithin w p1 t z 10 ∧
        (∀ r : Fin 84, r ≠ dS0 → r ≠ dS2 → r ≠ dS3 → z.regs r = t.regs r) ∧
        z.regs dS0 = detOutPtr n m mD + 3 + k ∧ z.regs dS2 = c1 ∧ z.regs dS3 = c2 ∧
        z.mem = t.mem := by
      refine WP.exists_execWithin (by
      dsimp only [p1]
      wram_exec [hB.2.2.2.2.1, hB.2.2.2.2.2.2.2.1, hB.2.2.2.2.2.2.2.2.1,
        hB.2.2.2.2.2.2.2.2.2.2.1, hS1, hK]
      · exact ⟨fun r h1 h2 h3 ↦ by
          wram_simp [h1, h2, h3], by wram_simp,
          by wram_simp [hmlo, hmc1], by wram_simp [hmhi, hmc2], rfl⟩
      all_goals exact hfit.of_le (by
        (try rw [hmlo]); (try rw [hmhi]);
        unfold detMaxWord; (try unfold detOutPtr); (try unfold detOutEAddr);
        (try unfold detVHiAddr); (try unfold detVLoAddr); (try unfold detVidAddr);
        (try unfold detDynAddr); (try unfold detFinPrefAddr); (try unfold detEdAddr);
        lia))
  have hu1 : u.regs dOne = 1 :=
    (hu_reg dOne (by decide) (by decide) (by decide)).trans hB.2.2.2.2.2.2.2.2.2.2.1
  have huZero : u.regs dZero = 0 :=
    (hu_reg dZero (by decide) (by decide) (by decide)).trans hB.2.2.2.2.2.2.2.2.2.2.2.1
  have huK : u.regs dK = k := (hu_reg dK (by decide) (by decide) (by decide)).trans hK
  have hfit_k1 : Fits w (k + 1) := hfit.of_le (by unfold detMaxWord; lia)
  let val := if c1 < c2 then 1 else 0
  have hbr : ExecWithin (B := .standard) w
      (Code.branch (.lt dS2 dS3) (ram[ *dS0 ← dOne ]) (ram[ *dS0 ← dZero ]))
      u (u.write (detOutPtr n m mD + 3 + k) val) 3 := by
    by_cases hlt : c1 < c2
    · have hc : (Cond.lt dS2 dS3).Holds u := by
        change u.regs dS2 < u.regs dS3; rw [hu2, hu3]; exact hlt
      have hst : ExecWithin (B := .standard) w (ram[ *dS0 ← dOne ]) u
          (u.write (detOutPtr n m mD + 3 + k) 1) 1 := by
        have h := ExecWithin.store (B := .standard) (w := w) (a := dS0) (s := dOne) (x := u)
        rwa [hu0, hu1] at h
      simpa only [val, hlt, ↓reduceIte] using (ExecWithin.branch_pos hc hst).mono (by lia)
    · have hc : ¬ (Cond.lt dS2 dS3).Holds u := by
        change ¬ u.regs dS2 < u.regs dS3; rw [hu2, hu3]; exact hlt
      have hst : ExecWithin (B := .standard) w (ram[ *dS0 ← dZero ]) u
          (u.write (detOutPtr n m mD + 3 + k) 0) 1 := by
        have h := ExecWithin.store (B := .standard) (w := w) (a := dS0) (s := dZero) (x := u)
        rwa [hu0, huZero] at h
      simpa only [val, hlt, ↓reduceIte] using ExecWithin.branch_neg hc hst
  obtain ⟨t', hinc, ht'_r, ht'_K, ht'_mem⟩ :
      ∃ z, ExecWithin (B := .standard) w (ram[ dK ← dK + dOne ])
          (u.write (detOutPtr n m mD + 3 + k) val) z 1 ∧
        (∀ r : Fin 84, r ≠ dK → z.regs r = u.regs r) ∧ z.regs dK = k + 1 ∧
        z.mem = Function.update t.mem (detOutPtr n m mD + 3 + k) val := by
      refine WP.exists_execWithin (by
      wram_exec [huK, hu1]
      exact ⟨fun r hr ↦ by wram_simp [hr], by wram_simp, by wram_simp [hu_mem]⟩)
  have ht'_eq : ∀ r : Fin 84, r ≠ dS0 → r ≠ dS2 → r ≠ dS3 → r ≠ dK → t'.regs r = t.regs r :=
    fun r h1 h2 h3 h4 ↦ (ht'_r r h4).trans (hu_reg r h1 h2 h3)
  refine ⟨t', (hu.seq (hbr.seq hinc)).mono (by lia),
    detBaseRegs_of_eq hB (fun r hr _ _ _ _ _ ↦ ht'_eq r
      (fun h ↦ by
      subst h; simp at hr) (fun h ↦ by subst h; simp at hr)
      (fun h ↦ by subst h; simp at hr) (fun h ↦ by subst h; simp at hr)),
    (ht'_eq dQTail (by decide) (by decide) (by decide) (by decide)).trans hT,
    (ht'_eq dMD (by decide) (by decide) (by decide) (by decide)).trans hMD,
    (ht'_eq dOutPtr (by decide) (by decide) (by decide) (by decide)).trans hOP,
    (ht'_eq dS1 (by decide) (by decide) (by decide) (by decide)).trans hS1,
    ht'_K, ht'_mem⟩

/-- **Phase 4 (`detWriteOutCode`) specification**: serializes the length-prefixed WDFA output list
at `detOutPtr n m mD` in at most `16 * nD + 21 * mD + 24` (`O(|D|)`) instructions. -/
theorem detWriteOutCode_spec {n m nD mD w : ℕ} {α : Type*}
    {A : Automaton (Fin n) α}
    (hfit : Fits w (detMaxWord n m nD mD)) (hnD : nD ≤ 2 * n)
    {s : Data 84} (hB : DetBaseRegs n m s)
    (hT : s.regs dQTail = nD) (hMD : s.regs dMD = mD)
    (hFP : ∀ k ≤ n, s.mem (detFinPrefAddr n m + k) = detAcceptRank A k)
    (hv_lt : ∀ id < nD, s.mem (detVLoAddr n m + id) < n ∧ s.mem (detVHiAddr n m + id) < n) :
    ∃ y, ExecWithin w detWriteOutCode s y (16 * nD + 21 * mD + 24) ∧
      y.regs dOutPtr = detOutPtr n m mD ∧
      y.mem (detOutPtr n m mD) = 2 + nD + 3 * mD ∧
      y.mem (detOutPtr n m mD + 1) = nD ∧
      y.mem (detOutPtr n m mD + 2) = mD ∧
      (∀ id < nD, y.mem (detOutPtr n m mD + 3 + id) =
        if detAcceptRank A (s.mem (detVLoAddr n m + id)) <
          detAcceptRank A (s.mem (detVHiAddr n m + id) + 1) then 1 else 0) ∧
      (∀ j < 3 * mD, y.mem (detOutPtr n m mD + 3 + nD + j) = s.mem (detOutEAddr n m + j)) := by
  obtain ⟨s₁, hs₁, hB₁, s₁T, s₁MD, s₁OP, s₁S1, s₁K, hs₁_mem⟩ := detWriteHdr_spec hfit hB hT hMD
  let outBlock := (Block.mk (detOutPtr n m mD) (3 + nD + 3 * mD)).footprint
  have hnot_out : ∀ a, a < detOutPtr n m mD → a ∉ outBlock := fun a ha hm ↦ by
    simp only [outBlock, Block.mem_footprint, Block.Owns] at hm; lia
  let finBody : Code .standard 84 :=
    (ram[
      dS0 ← dVLo + dK; dS2 ← *dS0; dS0 ← dVHi + dK; dS3 ← *dS0;
      dS0 ← dFinPref + dS2; dS2 ← *dS0; dS3 ← dS3 + dOne;
      dS0 ← dFinPref + dS3; dS3 ← *dS0; dS0 ← dS1 + dK ]).seq
    ((Code.branch (.lt dS2 dS3) (ram[ *dS0 ← dOne ]) (ram[ *dS0 ← dZero ])).seq
    (ram[ dK ← dK + dOne ]))
  let FInv (k : ℕ) (t : Data 84) : Prop :=
    DetBaseRegs n m t ∧ t.regs dQTail = nD ∧ t.regs dMD = mD ∧
    t.regs dOutPtr = detOutPtr n m mD ∧ t.regs dS1 = detOutPtr n m mD + 3 ∧ k ≤ nD ∧
    t.mem (detOutPtr n m mD) = 2 + nD + 3 * mD ∧
    t.mem (detOutPtr n m mD + 1) = nD ∧ t.mem (detOutPtr n m mD + 2) = mD ∧
    (∀ id < k, t.mem (detOutPtr n m mD + 3 + id) =
      if detAcceptRank A (s.mem (detVLoAddr n m + id)) <
        detAcceptRank A (s.mem (detVHiAddr n m + id) + 1) then 1 else 0) ∧
    Modifies outBlock s.mem t.mem
  obtain ⟨s₂, hs₂, hFs₂, _⟩ := ExecWithin.loop_count (w := w) (index := dK) (limit := dQTail)
    (N := nD) (T := 14) (body := finBody) (x := s₁) FInv (fun _ ht ↦ ht.2.1) (by
    intro t ht hlt
    obtain ⟨hBt, hTt, hMDt, hOPt, hS1t, _, hm0, hm1, hm2, hdone, hmod⟩ := ht
    set k := t.regs dK with hk_reg
    have hlo_lt : s.mem (detVLoAddr n m + k) < n := (hv_lt k hlt).1
    have hhi_lt : s.mem (detVHiAddr n m + k) < n := (hv_lt k hlt).2
    have hmlo : t.mem (detVLoAddr n m + k) = s.mem (detVLoAddr n m + k) :=
      hmod _ (hnot_out _ (by unfold detOutPtr detOutEAddr detVHiAddr detVLoAddr; lia))
    have hmhi : t.mem (detVHiAddr n m + k) = s.mem (detVHiAddr n m + k) :=
      hmod _ (hnot_out _ (by unfold detOutPtr detOutEAddr detVHiAddr; lia))
    have hmc1 : t.mem (detFinPrefAddr n m + s.mem (detVLoAddr n m + k)) =
        detAcceptRank A (s.mem (detVLoAddr n m + k)) := by
      rw [hmod _ (hnot_out _ (by
        generalize s.mem (detVLoAddr n m + k) = lo at hlo_lt ⊢
        unfold detOutPtr detOutEAddr detVHiAddr detVLoAddr detVidAddr detDynAddr; lia))]
      exact hFP _ (by omega)
    have hmc2 : t.mem (detFinPrefAddr n m + (s.mem (detVHiAddr n m + k) + 1)) =
        detAcceptRank A (s.mem (detVHiAddr n m + k) + 1) := by
      rw [hmod _ (hnot_out _ (by
        generalize s.mem (detVHiAddr n m + k) = hi at hhi_lt ⊢
        unfold detOutPtr detOutEAddr detVHiAddr detVLoAddr detVidAddr detDynAddr; lia))]
      exact hFP _ (by omega)
    obtain ⟨t', ht', hBt', hTt', hMDt', hOPt', hS1t', hKt', ht'_mem⟩ :=
      detWriteFinStep_spec hfit hlt hlo_lt hhi_lt
        hBt hTt hMDt hOPt hS1t hk_reg.symm hmlo hmhi hmc1 hmc2
    refine ⟨t', ht',
      ⟨hBt', hTt', hMDt', hOPt', hS1t', by
       lia,
       by rw [ht'_mem, Function.update_of_ne (by omega)]; exact hm0,
       by rw [ht'_mem, Function.update_of_ne (by omega)]; exact hm1,
       by rw [ht'_mem, Function.update_of_ne (by omega)]; exact hm2,
       ?_, ?_⟩, hKt'⟩
    · intro id hid
      by_cases hideq : id = k
      · subst hideq; rw [ht'_mem, Function.update_self]
      · rw [ht'_mem, Function.update_of_ne (by omega)]; exact hdone id (by omega)
    · intro a ha
      have hne : a ≠ detOutPtr n m mD + 3 + k := fun h ↦ ha (by
        simp only [outBlock, Block.mem_footprint, Block.Owns, h]; lia)
      rw [ht'_mem, Function.update_of_ne hne]; exact hmod a ha)
    (by rw [s₁K]; exact Nat.zero_le _)
    ⟨hB₁, s₁T, s₁MD, s₁OP, s₁S1, by
     rw [s₁K]; exact Nat.zero_le _,
     by
       rw [hs₁_mem, Function.update_of_ne (by omega), Function.update_of_ne (by omega),
       Function.update_self],
     by rw [hs₁_mem, Function.update_of_ne (by omega), Function.update_self],
     by rw [hs₁_mem, Function.update_self],
     fun _ h ↦ by
     rw [s₁K] at h; omega,
     fun a ha ↦ by
       have h1 : a ≠ detOutPtr n m mD + 2 := fun h ↦ ha (by
         simp only [outBlock, Block.mem_footprint, Block.Owns, h]; lia)
       have h2 : a ≠ detOutPtr n m mD + 1 := fun h ↦ ha (by
         simp only [outBlock, Block.mem_footprint, Block.Owns, h]; lia)
       have h3 : a ≠ detOutPtr n m mD := fun h ↦ ha (by
         simp only [outBlock, Block.mem_footprint, Block.Owns, h]; lia)
       rw [hs₁_mem, Function.update_of_ne h1, Function.update_of_ne h2, Function.update_of_ne h3]⟩
  -- Edge copy setup + loop
  let cpInit : Code .standard 84 := ram[ dS1 ← dS1 + dQTail; dS2 ← #3; dS2 ← dS2 * dMD; dK ← #0 ]
  obtain ⟨s₃, hs₃, hB₃, s₃OP, s₃S1, s₃S2, s₃K, hs₃_mem⟩ :
      ∃ z, ExecWithin w cpInit s₂ z 4 ∧ DetBaseRegs n m z ∧
        z.regs dOutPtr = detOutPtr n m mD ∧ z.regs dS1 = detOutPtr n m mD + 3 + nD ∧
        z.regs dS2 = 3 * mD ∧ z.regs dK = 0 ∧ z.mem = s₂.mem := by
      refine WP.exists_execWithin (by
      dsimp only [cpInit]
      wram_exec [hFs₂.2.1, hFs₂.2.2.1, hFs₂.2.2.2.2.1]
      · exact ⟨⟨by wram_simp [hFs₂.1.1], by
          wram_simp [hFs₂.1.2.1], by wram_simp [hFs₂.1.2.2.1],
          by wram_simp [hFs₂.1.2.2.2.1], by wram_simp [hFs₂.1.2.2.2.2.1],
          by wram_simp [hFs₂.1.2.2.2.2.2.1], by wram_simp [hFs₂.1.2.2.2.2.2.2.1],
          by wram_simp [hFs₂.1.2.2.2.2.2.2.2.1], by wram_simp [hFs₂.1.2.2.2.2.2.2.2.2.1],
          by wram_simp [hFs₂.1.2.2.2.2.2.2.2.2.2.1], by wram_simp [hFs₂.1.2.2.2.2.2.2.2.2.2.2.1],
          by wram_simp [hFs₂.1.2.2.2.2.2.2.2.2.2.2.2.1],
          by wram_simp [hFs₂.1.2.2.2.2.2.2.2.2.2.2.2.2.1],
          by wram_simp [hFs₂.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
          by wram_simp [hFs₂.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1],
          by wram_simp [hFs₂.1.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]⟩,
          by wram_simp [hFs₂.2.2.2.1], by wram_simp, by wram_simp, by wram_simp, rfl⟩
      all_goals exact hfit.of_le (by
        unfold detMaxWord; (try unfold detOutPtr); (try unfold detOutEAddr);
        (try unfold detVHiAddr); (try unfold detVLoAddr); (try unfold detVidAddr);
        (try unfold detDynAddr); (try unfold detFinPrefAddr); (try unfold detEdAddr);
        lia))
  let cpBody : Code .standard 84 := ram[
    dS0 ← dOutE + dK; dS3 ← *dS0; dS0 ← dS1 + dK; *dS0 ← dS3; dK ← dK + dOne ]
  let CInv (k : ℕ) (t : Data 84) : Prop :=
    t.regs dOutE = detOutEAddr n m ∧ t.regs dOne = 1 ∧ t.regs dOutPtr = detOutPtr n m mD ∧
    t.regs dS1 = detOutPtr n m mD + 3 + nD ∧ t.regs dS2 = 3 * mD ∧ k ≤ 3 * mD ∧
    (∀ j < k, t.mem (detOutPtr n m mD + 3 + nD + j) = s.mem (detOutEAddr n m + j)) ∧
    Modifies (Block.mk (detOutPtr n m mD + 3 + nD) (3 * mD)).footprint s₂.mem t.mem
  obtain ⟨y, hy, hCy, _⟩ := ExecWithin.loop_count (w := w) (index := dK) (limit := dS2)
    (N := 3 * mD) (T := 5) (body := cpBody) (x := s₃) CInv (fun _ ht ↦ ht.2.2.2.2.1) (by
    intro t ht hlt
    obtain ⟨hOE, h1, hOP, hS1, hS2, _, hdone, hmod⟩ := ht
    set k := t.regs dK with hk_reg
    have hm_e : t.mem (detOutEAddr n m + k) = s.mem (detOutEAddr n m + k) := by
        rw [hmod _ (by simp only [Block.mem_footprint, Block.Owns, detOutPtr]; lia),
        hFs₂.2.2.2.2.2.2.2.2.2.2 _ (hnot_out _ (by unfold detOutPtr; lia))]
    refine WP.exists_execWithin (by
      dsimp only [cpBody]
      wram_exec [hOE, h1, hS1, ← hk_reg]
      · refine ⟨⟨by wram_simp [hOE], by
          wram_simp [h1], by wram_simp [hOP],
          by wram_simp [hS1], by wram_simp [hS2], by lia, ?_, ?_⟩, by wram_simp⟩
        · intro j hj
          by_cases hjk : j = k
          · subst hjk; wram_simp [Data.write_mem, Data.set_mem, Function.update_self, hm_e]
          · have hne : detOutPtr n m mD + 3 + nD + j ≠ detOutPtr n m mD + 3 + nD + k := by
              lia
            wram_simp [Data.write_mem, Data.set_mem, Function.update_of_ne hne]
            exact hdone j (by lia)
        · intro a ha
          have hne : a ≠ detOutPtr n m mD + 3 + nD + k := fun h ↦ ha (by
            simp only [Block.mem_footprint, Block.Owns, h]; lia)
          wram_simp [Data.write_mem, Data.set_mem, Function.update_of_ne hne]; exact hmod a ha
      all_goals exact hfit.of_le (by
        unfold detMaxWord; (try unfold detOutPtr); (try unfold detOutEAddr);
        (try unfold detVHiAddr); (try unfold detVLoAddr); (try unfold detVidAddr);
        (try unfold detDynAddr); (try unfold detFinPrefAddr); (try unfold detEdAddr);
        lia)))
    (by rw [s₃K]; exact Nat.zero_le _)
    ⟨hB₃.2.2.2.2.2.2.2.2.2.1, hB₃.2.2.2.2.2.2.2.2.2.2.1, s₃OP, s₃S1, s₃S2,
     by rw [s₃K]; exact Nat.zero_le _, fun _ h ↦ by
     rw [s₃K] at h; lia,
     fun a _ ↦ congrFun hs₃_mem a⟩
  have hpre_eq : ∀ a < detOutPtr n m mD + 3 + nD, y.mem a = s₂.mem a := fun a ha ↦
    hCy.2.2.2.2.2.2.2 a (by simp only [Block.mem_footprint, Block.Owns]; lia)
  have hchain := hs₁.seq (hs₂.seq (hs₃.seq hy))
  rw [s₁K, s₃K, Nat.sub_zero, Nat.sub_zero] at hchain
  exact ⟨y, hchain.mono (by lia), hCy.2.2.1,
    (hpre_eq _ (by lia)).trans hFs₂.2.2.2.2.2.2.1,
    (hpre_eq _ (by lia)).trans hFs₂.2.2.2.2.2.2.2.1,
    (hpre_eq _ (by omega)).trans hFs₂.2.2.2.2.2.2.2.2.1,
    fun id hid ↦ (hpre_eq _ (by omega)).trans (hFs₂.2.2.2.2.2.2.2.2.2.1 id hid),
    hCy.2.2.2.2.2.2.1⟩

end Papers.arxiv_2607_01007
