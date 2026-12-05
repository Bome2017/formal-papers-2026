module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander S. Kulikov, Ivan Mihajlin, "If
   Edge Coloring is Hard under SETH, then SETH is False", arXiv:2607.21276,
   https://arxiv.org/abs/2607.21276, DOI: https://doi.org/10.1137/1.9781611977936.12. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.ChromaticIndexDP
public import Papers.arxiv_2607_21276.TableCompilation
import CslibFrontier.Computability.WordRAM.CountingLoop
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Dense Graph Encoding and Word-RAM Lawler DP for Edge Coloring

This module defines the canonical dense-graph encoding of Edge Coloring instances and implements
Lawler's `O((n^2 + 1) · 3^{n.choose 2})` matching-cover dynamic programming algorithm on
`Cslib.WordRAM` (`Basis.standard`), proved exact via
`PaperLib.SimpleGraph.matchingCoverDP_edgeFinset_eq_chromaticIndex`:

1. `pairIndex`, `DenseGraph`, `DenseGraph.toSimpleGraph`, `EdgeColoringInstance`, `EdgeColoring`,
   `encEdgeColoring`: injective dense adjacency encoding `n :: colors :: edgeBits`.
2. `edgeSetOfMask`, `submask_next_spec`, `sum_submaskCount`: bitmask representation of edge subsets
   and exact correctness / `3^m` step count of the submask loop `sub ← (sub - 1) &&& S`.
3. `chromaticIndexDPCode`, `chromaticIndexDPCode_exec`: `rand`-free Word-RAM program computing
   `matchingCoverDP G.toSimpleGraph G.toSimpleGraph.edgeFinset` (= `G.toSimpleGraph.chromaticIndex`)
   from `(n, E)` in `≤ (16 * m + 60) * 3^m + 50` instructions at word width `w ≥ m + 4`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2607_21276

open Cslib.WordRAM PaperLib.SimpleGraph

/-! ### Dense Graph Encoding and `EdgeColoring` -/

/-- Canonical upper-triangular pair index for `0 ≤ i < j`: `pairIndex i j = j.choose 2 + i`. -/
@[expose] def pairIndex (i j : ℕ) : ℕ := j.choose 2 + i

theorem pairIndex_eq_choose_add (i j : ℕ) : pairIndex i j = j.choose 2 + i := rfl

theorem pairIndex_lt {i j n : ℕ} (hij : i < j) (hjn : j < n) :
    pairIndex i j < n.choose 2 := by
  have hch : (j + 1).choose 2 = j.choose 2 + j := by
    simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ j 1
  have h1 : j.choose 2 + i < (j + 1).choose 2 := by rw [hch]; omega
  exact lt_of_lt_of_le h1 (Nat.choose_le_choose 2 (by omega))

theorem pairIndex_injective {i₁ j₁ i₂ j₂ : ℕ} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂)
    (heq : pairIndex i₁ j₁ = pairIndex i₂ j₂) : i₁ = i₂ ∧ j₁ = j₂ := by
  have hj : j₁ = j₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := pairIndex_lt h₁ hlt; unfold pairIndex at heq this; omega
    · have := pairIndex_lt h₂ hgt; unfold pairIndex at heq this; omega
  subst hj; unfold pairIndex at heq; exact ⟨by omega, rfl⟩

theorem pairIndex_surjective {n k : ℕ} (hk : k < n.choose 2) :
    ∃ i j : Fin n, i.val < j.val ∧ pairIndex i.val j.val = k := by
  induction n with
  | zero => simp at hk
  | succ n ih =>
    by_cases hkn : k < n.choose 2
    · obtain ⟨i, j, hij, hpi⟩ := ih hkn
      exact ⟨i.castSucc, j.castSucc, hij, hpi⟩
    · have hch : (n + 1).choose 2 = n.choose 2 + n := by
        simpa [Nat.choose_one_right, add_comm] using Nat.choose_succ_succ n 1
      have hlt : k < n.choose 2 + n := by rw [← hch]; exact hk
      refine ⟨⟨k - n.choose 2, by omega⟩, ⟨n, Nat.lt_succ_self n⟩, by dsimp; omega, ?_⟩
      unfold pairIndex; dsimp; omega

/-- Dense upper-triangular bitstring representation of a finite simple graph on
`Fin numVertices`. -/
@[ext]
structure DenseGraph where
  /-- Number of vertices `n`. -/
  numVertices : ℕ
  /-- Upper-triangular adjacency bits indexed by `pairIndex i j` (`i < j < numVertices`). -/
  edgeBits : List Bool
  /-- Exactly `numVertices.choose 2` adjacency bits. -/
  length_edgeBits : edgeBits.length = numVertices.choose 2
  deriving DecidableEq

/-- The `SimpleGraph (Fin G.numVertices)` encoded by a `DenseGraph`. -/
@[expose] def DenseGraph.toSimpleGraph (G : DenseGraph) : SimpleGraph (Fin G.numVertices) where
  Adj u v :=
    u.val ≠ v.val ∧
      G.edgeBits.getD (pairIndex (min u.val v.val) (max u.val v.val)) false = true
  symm := ⟨fun u v ⟨hne, hbit⟩ => ⟨hne.symm, by rw [min_comm, max_comm]; exact hbit⟩⟩
  loopless := ⟨fun u ⟨hne, _⟩ => hne rfl⟩

instance DenseGraph.instDecidableRelAdj (G : DenseGraph) : DecidableRel G.toSimpleGraph.Adj :=
  fun u v =>
    show Decidable (u.val ≠ v.val ∧
      G.edgeBits.getD (pairIndex (min u.val v.val) (max u.val v.val)) false = true) from
      inferInstance

/-- An instance of the Edge Coloring problem: a dense graph `G` and a color budget `colors : ℕ`. -/
@[ext]
structure EdgeColoringInstance where
  /-- Input simple graph. -/
  graph : DenseGraph
  /-- Target number of edge colors. -/
  colors : ℕ
  deriving DecidableEq

/-- The Edge Coloring decision problem: graphs edge-colorable with `x.colors` colors. -/
@[expose] def EdgeColoring : Set EdgeColoringInstance :=
  { x | x.graph.toSimpleGraph.EdgeColorable x.colors }

theorem mem_edgeColoring_iff (x : EdgeColoringInstance) :
    x ∈ EdgeColoring ↔ x.graph.toSimpleGraph.EdgeColorable x.colors := Iff.rfl

/-- Injective Word-RAM encoding `n :: colors :: edgeBits` of `EdgeColoringInstance`. -/
@[expose] def encEdgeColoring : EdgeColoringInstance ↪ List ℕ where
  toFun x := x.graph.numVertices :: x.colors :: x.graph.edgeBits.map Bool.toNat
  inj' := by
    intro x₁ x₂ h
    simp only [List.cons.injEq] at h
    obtain ⟨hn, hc, hbits⟩ := h
    have hbits' : x₁.graph.edgeBits = x₂.graph.edgeBits := by
      have hlen : x₁.graph.edgeBits.length = x₂.graph.edgeBits.length := by
        simpa using congrArg List.length hbits
      refine List.ext_getElem hlen fun i hi₁ hi₂ => ?_
      have hi := congrArg (fun l => l[i]?) hbits
      simp only [List.getElem?_map, List.getElem?_eq_getElem hi₁, List.getElem?_eq_getElem hi₂,
        Option.map_some, Option.some.injEq] at hi
      cases hb₁ : x₁.graph.edgeBits[i] <;> cases hb₂ : x₂.graph.edgeBits[i] <;> simp_all
    exact EdgeColoringInstance.ext (DenseGraph.ext hn hbits') hc

@[simp]
theorem encEdgeColoring_length (x : EdgeColoringInstance) :
    (encEdgeColoring x).length = x.graph.numVertices.choose 2 + 2 := by
  change (x.graph.numVertices :: x.colors :: x.graph.edgeBits.map Bool.toNat).length = _
  simp [x.graph.length_edgeBits]

theorem encEdgeColoring_getElem?_zero (x : EdgeColoringInstance) :
    (encEdgeColoring x)[0]? = some x.graph.numVertices := rfl

theorem encEdgeColoring_getElem?_one (x : EdgeColoringInstance) :
    (encEdgeColoring x)[1]? = some x.colors := rfl

theorem encEdgeColoring_getElem?_add_two (x : EdgeColoringInstance) (i : ℕ) :
    (encEdgeColoring x)[i + 2]? = (x.graph.edgeBits[i]?).map Bool.toNat := by
  change (x.graph.numVertices :: x.colors :: x.graph.edgeBits.map Bool.toNat)[i + 2]? = _
  simp

theorem encEdgeColoring_getD_zero (x : EdgeColoringInstance) :
    (encEdgeColoring x).getD 0 0 = x.graph.numVertices := rfl

theorem encEdgeColoring_getD_one (x : EdgeColoringInstance) :
    (encEdgeColoring x).getD 1 0 = x.colors := rfl

theorem encEdgeColoring_getD_add_two (x : EdgeColoringInstance) {i : ℕ}
    (hi : i < x.graph.edgeBits.length) :
    (encEdgeColoring x).getD (i + 2) 0 = (x.graph.edgeBits[i]).toNat := by
  rw [List.getD_eq_getElem?_getD, encEdgeColoring_getElem?_add_two, List.getElem?_eq_getElem hi,
    Option.map_some, Option.getD_some]

/-- Construct a `DenseGraph` on `n` vertices from an edge bitmask `E`. -/
@[expose] def denseGraphOfMask (n E : ℕ) : DenseGraph where
  numVertices := n
  edgeBits := bitsOfMaskBool (n.choose 2) E
  length_edgeBits := length_bitsOfMaskBool (n.choose 2) E

theorem denseGraphOfMask_edgeBits (n E : ℕ) :
    (denseGraphOfMask n E).edgeBits = bitsOfMaskBool (n.choose 2) E := rfl

theorem denseGraphOfMask_adj_iff {n E : ℕ} (u v : Fin n) :
    (denseGraphOfMask n E).toSimpleGraph.Adj u v ↔
      u.val ≠ v.val ∧ ((E >>> pairIndex (min u.val v.val) (max u.val v.val)) % 2 = 1) := by
  by_cases huv : u.val = v.val
  · simp [DenseGraph.toSimpleGraph, huv]
  · have hlt' : pairIndex (min u.val v.val) (max u.val v.val) < n.choose 2 :=
      pairIndex_lt (min_lt_max.mpr huv) (max_lt u.isLt v.isLt)
    have hlt'' : pairIndex (min u.val v.val) (max u.val v.val) <
        (bitsOfMaskBool (n.choose 2) E).length := by
      rwa [length_bitsOfMaskBool]
    simp only [DenseGraph.toSimpleGraph, denseGraphOfMask, huv, ne_eq, not_false_eq_true,
      true_and, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt'', Option.getD_some,
      getElem_bitsOfMaskBool, decide_eq_true_eq]

/-! ### Edge-Subset Bitmask Helpers and Submask Enumeration -/

/-- `Sym2`-filter definition of the edge set on `Fin n` represented by bitmask `S`. -/
noncomputable def edgeSetOfMask (n S : ℕ) : Finset (Sym2 (Fin n)) :=
  (Finset.univ : Finset (Sym2 (Fin n))).filter fun e =>
    ¬e.IsDiag ∧ (S >>> pairIndex (e.out.1.val ⊓ e.out.2.val) (e.out.1.val ⊔ e.out.2.val)) % 2 = 1

theorem mem_edgeSetOfMask_mk {n S : ℕ} {u v : Fin n} :
    s(u, v) ∈ edgeSetOfMask n S ↔
      u.val ≠ v.val ∧ (S >>> pairIndex (min u.val v.val) (max u.val v.val)) % 2 = 1 := by
  unfold edgeSetOfMask
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Sym2.mk_isDiag_iff]
  have h1 : (s(u, v).out.1 = u ∧ s(u, v).out.2 = v) ∨ (s(u, v).out.1 = v ∧ s(u, v).out.2 = u) :=
    Sym2.eq_iff.mp (Quot.out_eq s(u, v))
  have hpi : pairIndex (s(u, v).out.1.val ⊓ s(u, v).out.2.val)
      (s(u, v).out.1.val ⊔ s(u, v).out.2.val) = pairIndex (min u.val v.val) (max u.val v.val) := by
    rcases h1 with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [ha, hb]
    · rw [ha, hb, min_comm, max_comm]
  rw [hpi, Fin.ext_iff]

theorem edgeSetOfMask_empty (n : ℕ) : edgeSetOfMask n 0 = ∅ := by
  ext e
  induction e using Sym2.ind with
  | _ u v => simp [mem_edgeSetOfMask_mk]

theorem edgeSetOfMask_eq_edgeFinset {n E : ℕ} :
    edgeSetOfMask n E = (denseGraphOfMask n E).toSimpleGraph.edgeFinset := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    have hmem : s(u, v) ∈ (denseGraphOfMask n E).toSimpleGraph.edgeFinset ↔
        (denseGraphOfMask n E).toSimpleGraph.Adj u v :=
      SimpleGraph.mem_edgeFinset.trans (SimpleGraph.mem_edgeSet _)
    exact mem_edgeSetOfMask_mk.trans ((denseGraphOfMask_adj_iff u v).symm.trans hmem.symm)

theorem edgeSetOfMask_subset_iff {n S E : ℕ} (hS : S < 2 ^ (n.choose 2)) :
    edgeSetOfMask n S ⊆ edgeSetOfMask n E ↔ S &&& E = S := by
  constructor
  · intro hsub
    apply Nat.eq_of_testBit_eq
    intro k
    rw [Nat.testBit_and]
    by_cases hk : k < n.choose 2
    · cases hSk : S.testBit k with
      | false => simp
      | true =>
        obtain ⟨i, j, hij, hpi⟩ := pairIndex_surjective hk
        have hmemS : s(i, j) ∈ edgeSetOfMask n S := by
          rw [mem_edgeSetOfMask_mk, min_eq_left hij.le, max_eq_right hij.le, hpi]
          refine ⟨by omega, ?_⟩
          have := @Nat.testBit_eq_decide_div_mod_eq k S
          rw [hSk, ← Nat.shiftRight_eq_div_pow] at this
          exact of_decide_eq_true this.symm
        have hmemE := hsub hmemS
        rw [mem_edgeSetOfMask_mk, min_eq_left hij.le, max_eq_right hij.le, hpi] at hmemE
        have hEk : E.testBit k = true := by
          rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, hmemE.2]; rfl
        simp [hEk]
    · have hSf : S.testBit k = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hS (Nat.pow_le_pow_right Nat.two_pos (by omega)))
      simp [hSf]
  · intro hand e he
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSetOfMask_mk] at he ⊢
      refine ⟨he.1, ?_⟩
      set k := pairIndex (min u.val v.val) (max u.val v.val)
      have hSk : S.testBit k = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, he.2]; rfl
      have hEk : (S &&& E).testBit k = true := by rw [hand]; exact hSk
      rw [Nat.testBit_and, hSk, Bool.true_and] at hEk
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow] at hEk
      exact of_decide_eq_true hEk

theorem edgeSetOfMask_sdiff {n S T : ℕ} (hsub : T &&& S = T) :
    edgeSetOfMask n (S ^^^ T) = edgeSetOfMask n S \ edgeSetOfMask n T := by
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    simp only [Finset.mem_sdiff, mem_edgeSetOfMask_mk]
    set k := pairIndex (min u.val v.val) (max u.val v.val)
    have hbit : ∀ A : ℕ, ((A >>> k) % 2 = 1) ↔ A.testBit k = true := fun A => by
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, decide_eq_true_eq]
    simp only [hbit, Nat.testBit_xor]
    have hTS : T.testBit k = true → S.testBit k = true := fun ht => by
      have := congrArg (fun x => x.testBit k) hsub
      rw [Nat.testBit_and, ht, Bool.true_and] at this; exact this
    cases hS : S.testBit k <;> cases hT : T.testBit k <;> simp_all

theorem edgeSetOfMask_nonempty_iff {n S : ℕ} (hS : S < 2 ^ (n.choose 2)) :
    (edgeSetOfMask n S).Nonempty ↔ 0 < S := by
  constructor
  · rintro ⟨e, he⟩
    by_contra h0
    have hSz : S = 0 := by omega
    subst hSz; rw [edgeSetOfMask_empty] at he; exact Finset.notMem_empty _ he
  · intro hpos
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hsub : edgeSetOfMask n S ⊆ edgeSetOfMask n 0 := by rw [hemp]; exact Finset.empty_subset _
    have hand := (edgeSetOfMask_subset_iff hS).mp hsub
    simp at hand; omega

private theorem testBit_add_two_pow {a : ℕ} :
    ∀ {S k : ℕ}, S.testBit a = false → (2 ^ a + S).testBit k = (decide (a = k) || S.testBit k) := by
  induction a with
  | zero =>
    intro S k h
    have hmod : S % 2 = 0 := by rw [Nat.testBit_zero] at h; simpa using h
    cases k with
    | zero =>
      have h1 : (1 + S) % 2 = 1 := by omega
      simp [Nat.testBit_zero, h1]
    | succ k =>
      have hdiv : (1 + S) / 2 = S / 2 := by omega
      simp [Nat.testBit_succ, hdiv]
  | succ a ih =>
    intro S k h
    rw [Nat.testBit_succ] at h
    cases k with
    | zero =>
      have hmod : (2 ^ (a + 1) + S) % 2 = S % 2 := by rw [pow_succ]; omega
      simp [Nat.testBit_zero, hmod]
    | succ k =>
      have hdiv : (2 ^ (a + 1) + S) / 2 = 2 ^ a + S / 2 := by rw [pow_succ]; omega
      rw [Nat.testBit_succ, hdiv, ih h, Nat.testBit_succ]
      simp

private theorem testBit_sum_pow_two (s : Finset ℕ) (k : ℕ) :
    (s.sum (fun j => 2 ^ j)).testBit k = decide (k ∈ s) := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, testBit_add_two_pow (by rw [ih]; simp [ha]), ih]
    by_cases hka : a = k
    · subst hka; simp
    · simp [hka, Ne.symm hka]

/-- Every subset `M ⊆ G.edgeFinset` corresponds to a bitmask `T < 2^(n.choose 2)` with
`T &&& E = T`. -/
theorem exists_mask_of_edgeSet {n : ℕ} (M : Finset (Sym2 (Fin n)))
    (hnd : ∀ e ∈ M, ¬e.IsDiag) :
    ∃ T : ℕ, T < 2 ^ (n.choose 2) ∧ edgeSetOfMask n T = M := by
  let T : ℕ :=
    ((Finset.range (n.choose 2)).filter fun k =>
      ∃ i j : Fin n, i.val < j.val ∧ pairIndex i.val j.val = k ∧ s(i, j) ∈ M).sum
      (fun k => 2 ^ k)
  have hT_bit : ∀ k, T.testBit k =
      decide (k < n.choose 2 ∧ ∃ i j : Fin n, i.val < j.val ∧ pairIndex i.val j.val = k ∧
        s(i, j) ∈ M) := by
    intro k
    dsimp only [T]
    rw [testBit_sum_pow_two]
    simp only [Finset.mem_filter, Finset.mem_range]
  have hT_lt : T < 2 ^ (n.choose 2) := by
    have hle : T ≤ ((Finset.range (n.choose 2)).sum fun k => 2 ^ k) :=
      Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)
    have hgeom : (Finset.range (n.choose 2)).sum (fun k => 2 ^ k) + 1 = 2 ^ (n.choose 2) := by
      induction (n.choose 2) with
      | zero => simp
      | succ m ih => rw [Finset.sum_range_succ, pow_succ]; omega
    omega
  refine ⟨T, hT_lt, ?_⟩
  ext e
  induction e using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSetOfMask_mk]
    constructor
    · rintro ⟨hne, hbit⟩
      have htb : T.testBit (pairIndex (min u.val v.val) (max u.val v.val)) = true := by
        rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow, hbit]; rfl
      rw [hT_bit] at htb
      obtain ⟨_, i, j, hij, hpi, hmem⟩ := of_decide_eq_true htb
      obtain ⟨h1, h2⟩ := pairIndex_injective hij (min_lt_max.mpr hne) hpi
      rcases le_total u.val v.val with huv | hvu
      · rw [min_eq_left huv] at h1; rw [max_eq_right huv] at h2
        have : i = u ∧ j = v := ⟨Fin.ext h1, Fin.ext h2⟩
        rw [← this.1, ← this.2]; exact hmem
      · rw [min_eq_right hvu] at h1; rw [max_eq_left hvu] at h2
        have : i = v ∧ j = u := ⟨Fin.ext h1, Fin.ext h2⟩
        rw [← this.1, ← this.2, Sym2.eq_swap]; exact hmem
    · intro hmem
      have hne : u.val ≠ v.val :=
        fun h => hnd _ hmem (by rw [Sym2.mk_isDiag_iff]; exact Fin.ext h)
      refine ⟨hne, ?_⟩
      have hlt := pairIndex_lt (min_lt_max.mpr hne) (max_lt u.isLt v.isLt)
      have htb : T.testBit (pairIndex (min u.val v.val) (max u.val v.val)) = true := by
        rw [hT_bit, decide_eq_true_eq]
        refine ⟨hlt, ⟨min u.val v.val,
          lt_of_lt_of_le (min_lt_max.mpr hne) (le_of_lt (max_lt u.isLt v.isLt))⟩,
          ⟨max u.val v.val, max_lt u.isLt v.isLt⟩, min_lt_max.mpr hne, rfl, ?_⟩
        rcases le_total u.val v.val with huv | hvu
        · convert hmem using 1; apply Sym2.eq_iff.mpr; left
          exact ⟨Fin.ext (min_eq_left huv), Fin.ext (max_eq_right huv)⟩
        · convert hmem using 1; apply Sym2.eq_iff.mpr; right
          exact ⟨Fin.ext (min_eq_right hvu), Fin.ext (max_eq_left hvu)⟩
      rw [Nat.testBit_eq_decide_div_mod_eq, ← Nat.shiftRight_eq_div_pow] at htb
      exact of_decide_eq_true htb

/-- Submask-step correctness: `(sub - 1) &&& S` is the largest submask of `S` strictly below
`sub`. -/
theorem submask_next_spec {S sub T : ℕ} (hsub_pos : 0 < sub) (hsub_S : sub &&& S = sub)
    (hT_S : T &&& S = T) (hT_lt : T < sub) : T ≤ (sub - 1) &&& S := by
  by_contra hgt
  push Not at hgt
  let next := (sub - 1) &&& S
  have hne : T ≠ next := ne_of_gt hgt
  let k := Nat.log 2 (T ^^^ next)
  have hxor_pos : 0 < T ^^^ next :=
    Nat.pos_of_ne_zero fun h => hne (Nat.eq_of_testBit_eq fun j => by
      have hj := congrArg (fun x => x.testBit j) h
      rw [Nat.testBit_xor, Nat.zero_testBit] at hj
      cases h1 : T.testBit j <;> cases h2 : next.testBit j <;> simp_all)
  have hdiff_k : (T ^^^ next).testBit k = true := by
    rw [Nat.testBit_eq_decide_div_mod_eq]
    have h1 : 2 ^ k ≤ T ^^^ next := Nat.pow_log_le_self 2 hxor_pos.ne'
    have h2 : T ^^^ next < 2 ^ (k + 1) := Nat.lt_pow_succ_log_self Nat.one_lt_two _
    have hdiv : (T ^^^ next) / 2 ^ k = 1 := by
      have hge1 : 1 ≤ (T ^^^ next) / 2 ^ k := Nat.div_pos h1 (by positivity)
      have hlt2 : (T ^^^ next) / 2 ^ k < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr
        (by rw [pow_succ] at h2; omega)
      omega
    rw [hdiv]; rfl
  have hhi : ∀ j > k, T.testBit j = next.testBit j := fun j hj => by
    have hf : (T ^^^ next).testBit j = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (Nat.lt_pow_succ_log_self Nat.one_lt_two _)
        (Nat.pow_le_pow_right Nat.two_pos hj))
    rw [Nat.testBit_xor] at hf
    cases hTj : T.testBit j <;> cases hnj : next.testBit j <;> simp_all
  have hTk : T.testBit k = true ∧ next.testBit k = false := by
    rw [Nat.testBit_xor] at hdiff_k
    cases hTk' : T.testBit k <;> cases hnk' : next.testBit k
    · simp [hTk', hnk'] at hdiff_k
    · exfalso
      have hlt' : T < next := Nat.lt_of_testBit k hTk' hnk' (fun j hj => hhi j hj)
      omega
    · exact ⟨rfl, rfl⟩
    · simp [hTk', hnk'] at hdiff_k
  have hSk : S.testBit k = true := by
    have := congrArg (fun x => x.testBit k) hT_S
    rw [Nat.testBit_and, hTk.1, Bool.true_and] at this; exact this
  have hsm1_k : (sub - 1).testBit k = false := by
    have := hTk.2
    simp only [next, Nat.testBit_and, hSk, Bool.and_true] at this; exact this
  have hsub_ge : sub ≤ T := by
    have hhi_sub : ∀ j > k, sub.testBit j = (sub - 1).testBit j := fun j hj => by
      have hbit_div : ((sub - 1) / 2 ^ k) % 2 = 0 := by
        rw [Nat.testBit_eq_decide_div_mod_eq] at hsm1_k
        have := of_decide_eq_false hsm1_k; omega
      have hrem_lt : (sub - 1) % 2 ^ (k + 1) < 2 ^ k := by
        have h1 : (sub - 1) % 2 ^ (k + 1) =
            ((sub - 1) / 2 ^ k % 2) * 2 ^ k + (sub - 1) % 2 ^ k := by
          have hdm_k := Nat.div_add_mod (sub - 1) (2 ^ k)
          have hdm_2 := Nat.div_add_mod ((sub - 1) / 2 ^ k) 2
          have hlt_r : (sub - 1) % 2 ^ k < 2 ^ k := Nat.mod_lt _ (by positivity)
          have hlt_tot : (sub - 1) / 2 ^ k % 2 * 2 ^ k + (sub - 1) % 2 ^ k < 2 ^ (k + 1) := by
            have hq : (sub - 1) / 2 ^ k % 2 ≤ 1 := by omega
            have hmul := Nat.mul_le_mul_right (2 ^ k) hq
            rw [pow_succ]; omega
          have heq_sub : sub - 1 = ((sub - 1) / 2 ^ k % 2 * 2 ^ k + (sub - 1) % 2 ^ k) +
              2 ^ (k + 1) * ((sub - 1) / 2 ^ k / 2) := by
            rw [pow_succ]
            calc sub - 1 = 2 ^ k * ((sub - 1) / 2 ^ k) + (sub - 1) % 2 ^ k := hdm_k.symm
              _ = 2 ^ k * (2 * ((sub - 1) / 2 ^ k / 2) + (sub - 1) / 2 ^ k % 2) +
                    (sub - 1) % 2 ^ k := by rw [hdm_2]
              _ = ((sub - 1) / 2 ^ k % 2 * 2 ^ k + (sub - 1) % 2 ^ k) +
                    2 ^ k * 2 * ((sub - 1) / 2 ^ k / 2) := by ring
          conv_lhs => rw [heq_sub]
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_tot]
        rw [h1, hbit_div, zero_mul, zero_add]
        exact Nat.mod_lt _ (by positivity)
      have hmod : (sub - 1) % 2 ^ (k + 1) + 1 < 2 ^ (k + 1) := by
        have hp : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
        have := Nat.one_le_two_pow (n := k); omega
      have hdiv_eq : sub / 2 ^ (k + 1) = (sub - 1) / 2 ^ (k + 1) := by
        have hdm := Nat.div_add_mod (sub - 1) (2 ^ (k + 1))
        have hsub_eq : sub = ((sub - 1) % 2 ^ (k + 1) + 1) +
            2 ^ (k + 1) * ((sub - 1) / 2 ^ (k + 1)) := by omega
        conv_lhs => rw [hsub_eq]
        rw [Nat.add_mul_div_left _ _ (by positivity), Nat.div_eq_of_lt hmod, Nat.zero_add]
      rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow]
      have hpow_split : 2 ^ j = 2 ^ (k + 1) * 2 ^ (j - (k + 1)) := by
        rw [← pow_add, Nat.add_sub_cancel' hj]
      rw [hpow_split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_eq]
    have hhi_T_sub : ∀ j > k, T.testBit j = sub.testBit j := fun j hj => by
      rw [hhi j hj, show next.testBit j = ((sub - 1).testBit j && S.testBit j) from
        Nat.testBit_and _ _ _, ← hhi_sub j hj]
      have hsub_S' : sub.testBit j = true → S.testBit j = true := fun hs => by
        have := congrArg (fun x => x.testBit j) hsub_S
        rw [Nat.testBit_and, hs, Bool.true_and] at this; exact this
      cases h : sub.testBit j
      · simp
      · simp [hsub_S' h]
    cases hsubk : sub.testBit k
    · exact le_of_lt (Nat.lt_of_testBit k hsubk hTk.1 (fun j hj => (hhi_T_sub j hj).symm))
    · have heq_div : T / 2 ^ k = sub / 2 ^ k := by
        apply Nat.eq_of_testBit_eq
        intro i
        rw [Nat.testBit_div_two_pow, Nat.testBit_div_two_pow]
        cases i with
        | zero => simp [hTk.1, hsubk]
        | succ i =>
          rw [show i + 1 + k = k + (i + 1) by omega]
          exact hhi_T_sub (k + (i + 1)) (by omega)
      have hsub_mod : sub % 2 ^ k = 0 := by
        by_contra hnz
        have hdiv_eq : (sub - 1) / 2 ^ k = sub / 2 ^ k := by
          have h1 := Nat.div_add_mod sub (2 ^ k)
          have h2 : sub - 1 = (sub % 2 ^ k - 1) + 2 ^ k * (sub / 2 ^ k) := by omega
          rw [h2, Nat.add_mul_div_left _ _ (by positivity),
            Nat.div_eq_of_lt (by have := Nat.mod_lt sub (by positivity : 0 < 2 ^ k); omega),
            Nat.zero_add]
        rw [Nat.testBit_eq_decide_div_mod_eq, hdiv_eq, ← Nat.testBit_eq_decide_div_mod_eq,
          hsubk] at hsm1_k
        simp at hsm1_k
      have h1 := Nat.div_add_mod sub (2 ^ k)
      have h2 := Nat.div_add_mod T (2 ^ k)
      rw [hsub_mod] at h1; rw [heq_div] at h2; omega
  omega

/-- Number of submasks of `S` at most `sub`. -/
def submaskCount (S sub : ℕ) : ℕ :=
  ((Finset.range (sub + 1)).filter fun T => T &&& S = T).card

theorem submaskCount_step {S sub : ℕ} (hsub_pos : 0 < sub) (hsub_S : sub &&& S = sub) :
    submaskCount S ((sub - 1) &&& S) + 1 ≤ submaskCount S sub := by
  unfold submaskCount
  have hss : (Finset.range (((sub - 1) &&& S) + 1)).filter (fun T => T &&& S = T) ⊂
      (Finset.range (sub + 1)).filter (fun T => T &&& S = T) := by
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun T hT => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_range] at hT ⊢
      have hlt : (sub - 1) &&& S < sub := lt_of_le_of_lt Nat.and_le_left (by omega)
      exact ⟨by omega, hT.2⟩
    · have hmem : sub ∈ (Finset.range (sub + 1)).filter (fun T => T &&& S = T) := by simp [hsub_S]
      rw [← heq] at hmem
      simp only [Finset.mem_filter, Finset.mem_range] at hmem
      have hlt : (sub - 1) &&& S < sub := lt_of_le_of_lt Nat.and_le_left (by omega)
      omega
  exact Finset.card_lt_card hss

private theorem testBit_two_mul_succ (S k : ℕ) : (2 * S).testBit (k + 1) = S.testBit k := by
  rw [Nat.testBit_succ, show 2 * S / 2 = S by omega]

private theorem submaskCount_double (S : ℕ) :
    submaskCount (2 * S) (2 * S) = submaskCount S S := by
  unfold submaskCount
  refine Finset.card_bij (fun T _ => T / 2) ?_ ?_ ?_
  · intro T hT
    simp only [Finset.mem_filter, Finset.mem_range] at hT ⊢
    refine ⟨by omega, ?_⟩
    apply Nat.eq_of_testBit_eq; intro k
    have := congrArg (fun x => x.testBit (k + 1)) hT.2
    rw [Nat.testBit_and, testBit_two_mul_succ, Nat.testBit_succ] at this
    rw [Nat.testBit_and]; exact this
  · intro T₁ hT₁ T₂ hT₂ heq
    simp only [Finset.mem_filter, Finset.mem_range] at hT₁ hT₂
    have hm1 : T₁ % 2 = 0 := by
      have := congrArg (fun x => x.testBit 0) hT₁.2
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, Nat.mul_mod_right] at this
      simpa using this
    have hm2 : T₂ % 2 = 0 := by
      have := congrArg (fun x => x.testBit 0) hT₂.2
      rw [Nat.testBit_and, Nat.testBit_zero, Nat.testBit_zero, Nat.mul_mod_right] at this
      simpa using this
    omega
  · intro T' hT'
    simp only [Finset.mem_filter, Finset.mem_range] at hT'
    refine ⟨2 * T', ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    apply Nat.eq_of_testBit_eq; intro k
    cases k with
    | zero => simp [Nat.testBit_zero]
    | succ k =>
      have := congrArg (fun x => x.testBit k) hT'.2
      rw [Nat.testBit_and, testBit_two_mul_succ, testBit_two_mul_succ]
      rw [Nat.testBit_and] at this; exact this

private theorem submaskCount_double_succ (S : ℕ) :
    submaskCount (2 * S + 1) (2 * S + 1) = 2 * submaskCount S S := by
  unfold submaskCount
  let A := (Finset.range (2 * S + 2)).filter fun T => T &&& (2 * S + 1) = T
  let A0 := A.filter fun T => T % 2 = 0
  let A1 := A.filter fun T => T % 2 = 1
  have hpart : A.card = A0.card + A1.card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1; ext T; simp only [A0, A1, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro h; rcases Nat.mod_two_eq_zero_or_one T with hm | hm <;>
          [exact Or.inl ⟨h, hm⟩; exact Or.inr ⟨h, hm⟩]
      · rintro (⟨h, _⟩ | ⟨h, _⟩) <;> exact h
    · rw [Finset.disjoint_left]; intro T h0 h1
      simp only [A0, A1, Finset.mem_filter] at h0 h1; omega
  have hA0 : A0.card = ((Finset.range (S + 1)).filter fun T => T &&& S = T).card := by
    refine Finset.card_bij (fun T _ => T / 2) ?_ ?_ ?_
    · intro T hT
      simp only [A0, A, Finset.mem_filter, Finset.mem_range] at hT ⊢
      refine ⟨by omega, ?_⟩
      apply Nat.eq_of_testBit_eq; intro k
      have := congrArg (fun x => x.testBit (k + 1)) hT.1.2
      have hmul : (2 * S + 1).testBit (k + 1) = S.testBit k := by
        rw [Nat.testBit_succ, show (2 * S + 1) / 2 = S by omega]
      rw [Nat.testBit_and, hmul, Nat.testBit_succ] at this
      rw [Nat.testBit_and]; exact this
    · intro T₁ hT₁ T₂ hT₂ heq
      simp only [A0, Finset.mem_filter] at hT₁ hT₂; omega
    · intro T' hT'
      simp only [Finset.mem_filter, Finset.mem_range] at hT'
      refine ⟨2 * T', ?_, by omega⟩
      simp only [A0, A, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      apply Nat.eq_of_testBit_eq; intro k
      cases k with
      | zero => simp [Nat.testBit_zero]
      | succ k =>
        have := congrArg (fun x => x.testBit k) hT'.2
        have hmul : (2 * S + 1).testBit (k + 1) = S.testBit k := by
          rw [Nat.testBit_succ, show (2 * S + 1) / 2 = S by omega]
        rw [Nat.testBit_and, testBit_two_mul_succ, hmul]
        rw [Nat.testBit_and] at this; exact this
  have hA1 : A1.card = ((Finset.range (S + 1)).filter fun T => T &&& S = T).card := by
    refine Finset.card_bij (fun T _ => T / 2) ?_ ?_ ?_
    · intro T hT
      simp only [A1, A, Finset.mem_filter, Finset.mem_range] at hT ⊢
      refine ⟨by omega, ?_⟩
      apply Nat.eq_of_testBit_eq; intro k
      have := congrArg (fun x => x.testBit (k + 1)) hT.1.2
      have hmul : (2 * S + 1).testBit (k + 1) = S.testBit k := by
        rw [Nat.testBit_succ, show (2 * S + 1) / 2 = S by omega]
      rw [Nat.testBit_and, hmul, Nat.testBit_succ] at this
      rw [Nat.testBit_and]; exact this
    · intro T₁ hT₁ T₂ hT₂ heq
      simp only [A1, Finset.mem_filter] at hT₁ hT₂; omega
    · intro T' hT'
      simp only [Finset.mem_filter, Finset.mem_range] at hT'
      refine ⟨2 * T' + 1, ?_, by omega⟩
      simp only [A1, A, Finset.mem_filter, Finset.mem_range]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      apply Nat.eq_of_testBit_eq; intro k
      cases k with
      | zero => simp [Nat.testBit_zero]
      | succ k =>
        have := congrArg (fun x => x.testBit k) hT'.2
        have hmul : (2 * S + 1).testBit (k + 1) = S.testBit k := by
          rw [Nat.testBit_succ, show (2 * S + 1) / 2 = S by omega]
        have hmul' : (2 * T' + 1).testBit (k + 1) = T'.testBit k := by
          rw [Nat.testBit_succ, show (2 * T' + 1) / 2 = T' by omega]
        rw [Nat.testBit_and, hmul, hmul']
        rw [Nat.testBit_and] at this; exact this
  change A.card = _
  rw [hpart, hA0, hA1]; omega

/-- Exact `3^m` count of `(S, T)` submask pairs with `T ⊆ S < 2^m`. -/
theorem sum_submaskCount (m : ℕ) :
    (Finset.range (2 ^ m)).sum (fun S => submaskCount S S) = 3 ^ m := by
  induction m with
  | zero =>
    simp only [pow_zero, Finset.sum_range_one, submaskCount]
    decide
  | succ m ih =>
    have hsplit : (Finset.range (2 ^ (m + 1))).sum (fun S => submaskCount S S) =
        (Finset.range (2 ^ m)).sum (fun S =>
          submaskCount (2 * S) (2 * S) + submaskCount (2 * S + 1) (2 * S + 1)) := by
      clear ih
      rw [pow_succ']
      induction (2 ^ m) with
      | zero => simp
      | succ N ihN =>
        rw [show 2 * (N + 1) = 2 * N + 1 + 1 by omega]
        rw [Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, ihN]
        omega
    rw [hsplit]
    simp_rw [submaskCount_double, submaskCount_double_succ]
    calc (Finset.range (2 ^ m)).sum (fun S => submaskCount S S + 2 * submaskCount S S)
        = (Finset.range (2 ^ m)).sum (fun S => 3 * submaskCount S S) := by
            refine Finset.sum_congr rfl fun _ _ => by omega
      _ = 3 * (Finset.range (2 ^ m)).sum (fun S => submaskCount S S) := by rw [Finset.mul_sum]
      _ = 3 * 3 ^ m := by rw [ih]
      _ = 3 ^ (m + 1) := by rw [pow_succ]; ring

/-- Two vertex-pair bitmasks `(1 <<< i₁) ||| (1 <<< j₁)` and `(1 <<< i₂) ||| (1 <<< j₂)` are
bitwise disjoint iff the four endpoints are pairwise distinct. -/
theorem vMask_disjoint_iff {i₁ j₁ i₂ j₂ : ℕ} (h₁ : i₁ < j₁) (h₂ : i₂ < j₂) :
    (((1 <<< i₁) ||| (1 <<< j₁)) &&& ((1 <<< i₂) ||| (1 <<< j₂))) = 0 ↔
      i₁ ≠ i₂ ∧ i₁ ≠ j₂ ∧ j₁ ≠ i₂ ∧ j₁ ≠ j₂ := by
  have hbit : ∀ (a b k : ℕ), ((1 <<< a) ||| (1 <<< b)).testBit k = decide (k = a ∨ k = b) := by
    intro a b k
    rw [Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.shiftLeft_eq, one_mul,
      Nat.testBit_two_pow, Nat.testBit_two_pow]
    by_cases h1 : a = k <;> by_cases h2 : b = k <;> simp [h1, h2, Ne.symm]
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intro heq <;> subst heq
    · have := congrArg (fun x => x.testBit i₁) h; simp [Nat.testBit_and, hbit] at this
    · have := congrArg (fun x => x.testBit i₁) h; simp [Nat.testBit_and, hbit] at this
    · have := congrArg (fun x => x.testBit j₁) h; simp [Nat.testBit_and, hbit] at this
    · have := congrArg (fun x => x.testBit j₁) h; simp [Nat.testBit_and, hbit] at this
  · rintro ⟨h1, h2, h3, h4⟩
    apply Nat.eq_of_testBit_eq; intro k
    rw [Nat.testBit_and, hbit, hbit, Nat.zero_testBit]
    by_cases hk1 : k = i₁ <;> by_cases hk2 : k = j₁ <;>
      by_cases hk3 : k = i₂ <;> by_cases hk4 : k = j₂ <;> simp_all

/-- Any masked edge set on `n` vertices has cardinality at most `n.choose 2`. -/
theorem card_edgeSetOfMask_le (n S : ℕ) : (edgeSetOfMask n S).card ≤ n.choose 2 := by
  let f : Sym2 (Fin n) → ℕ :=
    Sym2.lift ⟨fun u v => pairIndex (min u.val v.val) (max u.val v.val),
      fun u v => by dsimp only; rw [min_comm, max_comm]⟩
  have hmap : (edgeSetOfMask n S).image f ⊆ Finset.range (n.choose 2) := fun k hk => by
    obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hk
    induction e using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSetOfMask_mk] at he
      rw [Finset.mem_range]
      exact pairIndex_lt (min_lt_max.mpr he.1) (max_lt u.isLt v.isLt)
  have hinj : Set.InjOn f (edgeSetOfMask n S) := fun e₁ he₁ e₂ he₂ hfeq => by
    induction e₁ using Sym2.ind with
    | _ u₁ v₁ =>
      induction e₂ using Sym2.ind with
      | _ u₂ v₂ =>
        simp only [Finset.mem_coe, mem_edgeSetOfMask_mk] at he₁ he₂
        dsimp only [f, Sym2.lift_mk] at hfeq
        obtain ⟨h1', h2'⟩ :=
          pairIndex_injective (min_lt_max.mpr he₁.1) (min_lt_max.mpr he₂.1) hfeq
        rcases le_total u₁.val v₁.val with h1l | h1r <;>
          rcases le_total u₂.val v₂.val with h2l | h2r
        · rw [min_eq_left h1l, min_eq_left h2l] at h1'
          rw [max_eq_right h1l, max_eq_right h2l] at h2'
          rw [Fin.ext h1', Fin.ext h2']
        · rw [min_eq_left h1l, min_eq_right h2r] at h1'
          rw [max_eq_right h1l, max_eq_left h2r] at h2'
          rw [Fin.ext h1', Fin.ext h2', Sym2.eq_swap]
        · rw [min_eq_right h1r, min_eq_left h2l] at h1'
          rw [max_eq_left h1r, max_eq_right h2l] at h2'
          rw [Fin.ext h1', Fin.ext h2', Sym2.eq_swap]
        · rw [min_eq_right h1r, min_eq_right h2r] at h1'
          rw [max_eq_left h1r, max_eq_left h2r] at h2'
          rw [Fin.ext h1', Fin.ext h2']
  calc (edgeSetOfMask n S).card
      = ((edgeSetOfMask n S).image f).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ (Finset.range (n.choose 2)).card := Finset.card_le_card hmap
    _ = n.choose 2 := Finset.card_range _

/-- Trivial upper bound: `matchingCoverDP G (edgeSetOfMask n S) ≤ n.choose 2`. -/
theorem matchingCoverDP_edgeSetOfMask_le {n E S : ℕ}
    (hSG : edgeSetOfMask n S ⊆ (denseGraphOfMask n E).toSimpleGraph.edgeFinset) :
    matchingCoverDP (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n S) ≤ n.choose 2 := by
  let G := (denseGraphOfMask n E).toSimpleGraph
  rw [matchingCoverDP_le_iff G hSG]
  have hcard_le := card_edgeSetOfMask_le n S
  let e : Fin (edgeSetOfMask n S).card ≃ edgeSetOfMask n S :=
    (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  refine ⟨fun i => if h : i.val < (edgeSetOfMask n S).card then {(e ⟨i.val, h⟩).1} else ∅,
    fun i => ?_, fun x hx => ?_⟩
  · dsimp only
    split_ifs with h
    · exact isMatchingEdgeSet_singleton (G.mem_edgeFinset.mp (hSG (e ⟨i.val, h⟩).2))
    · exact isMatchingEdgeSet_empty G
  · let j := e.symm ⟨x, hx⟩
    refine ⟨⟨j.val, lt_of_lt_of_le j.isLt hcard_le⟩, ?_⟩
    dsimp only
    split_ifs with h
    · exact Finset.mem_singleton.mpr (by simp [j])
    · exact absurd j.isLt h

/-- Bit-level characterization of `IsMatchingEdgeSet` using precomputed vertex-pair masks. -/
theorem isMatchingEdgeSet_iff_bitTests {n E M : ℕ}
    {mem : ℕ → ℕ}
    (hdvm : ∀ i j, i < j → j < n → mem (pairIndex i j) = (1 <<< i) ||| (1 <<< j)) :
    ((∀ k < n.choose 2, (M >>> k) % 2 = 1 → (E >>> k) % 2 = 1) ∧
      ∀ k₁ < n.choose 2, ∀ k₂ < n.choose 2, k₁ ≠ k₂ →
        (M >>> k₁) % 2 = 1 → (M >>> k₂) % 2 = 1 → (mem k₁ &&& mem k₂) = 0) ↔
    IsMatchingEdgeSet (denseGraphOfMask n E).toSimpleGraph (edgeSetOfMask n M) := by
  set m := n.choose 2
  constructor
  · rintro ⟨hEa, hdisj⟩
    refine ⟨fun e he => ?_, fun e he f hf hne v hv hvf => ?_⟩
    · induction e using Sym2.ind with
      | _ a b =>
        have he' := (mem_edgeSetOfMask_mk (n := n) (S := M) (u := a) (v := b)).mp he
        have hlt := pairIndex_lt (min_lt_max.mpr he'.1) (max_lt a.isLt b.isLt)
        exact (denseGraphOfMask_adj_iff (u := a) (v := b)).mpr ⟨he'.1, hEa _ hlt he'.2⟩
    · induction e using Sym2.ind with
      | _ a b =>
        induction f using Sym2.ind with
        | _ c d' =>
          have he' := (mem_edgeSetOfMask_mk (n := n) (S := M) (u := a) (v := b)).mp he
          have hf' := (mem_edgeSetOfMask_mk (n := n) (S := M) (u := c) (v := d')).mp hf
          set k₁ := pairIndex (min a.val b.val) (max a.val b.val)
          set k₂ := pairIndex (min c.val d'.val) (max c.val d'.val)
          have hk₁ : k₁ < m := pairIndex_lt (min_lt_max.mpr he'.1) (max_lt a.isLt b.isLt)
          have hk₂ : k₂ < m := pairIndex_lt (min_lt_max.mpr hf'.1) (max_lt c.isLt d'.isLt)
          have hkne : k₁ ≠ k₂ := fun h => hne (by
            obtain ⟨h1', h2'⟩ :=
              pairIndex_injective (min_lt_max.mpr he'.1) (min_lt_max.mpr hf'.1) h
            rcases le_total a.val b.val with hab | hba <;>
              rcases le_total c.val d'.val with hcd | hdc
            · rw [min_eq_left hab, min_eq_left hcd] at h1'
              rw [max_eq_right hab, max_eq_right hcd] at h2'
              rw [Fin.ext h1', Fin.ext h2']
            · rw [min_eq_left hab, min_eq_right hdc] at h1'
              rw [max_eq_right hab, max_eq_left hdc] at h2'
              rw [Fin.ext h1', Fin.ext h2', Sym2.eq_swap]
            · rw [min_eq_right hba, min_eq_left hcd] at h1'
              rw [max_eq_left hba, max_eq_right hcd] at h2'
              rw [Fin.ext h1', Fin.ext h2', Sym2.eq_swap]
            · rw [min_eq_right hba, min_eq_right hdc] at h1'
              rw [max_eq_left hba, max_eq_left hdc] at h2'
              rw [Fin.ext h1', Fin.ext h2'])
          have h0 := hdisj k₁ hk₁ k₂ hk₂ hkne he'.2 hf'.2
          rw [hdvm _ _ (min_lt_max.mpr he'.1) (max_lt a.isLt b.isLt),
            hdvm _ _ (min_lt_max.mpr hf'.1) (max_lt c.isLt d'.isLt),
            vMask_disjoint_iff (min_lt_max.mpr he'.1) (min_lt_max.mpr hf'.1)] at h0
          have hshare : min a.val b.val = min c.val d'.val ∨
              min a.val b.val = max c.val d'.val ∨
              max a.val b.val = min c.val d'.val ∨
              max a.val b.val = max c.val d'.val := by
            rcases Sym2.mem_iff.mp hv with hv1 | hv1 <;>
              rcases Sym2.mem_iff.mp hvf with hv2 | hv2 <;>
              have hval := congrArg Fin.val (hv1.symm.trans hv2) <;> omega
          omega
  · rintro ⟨hG, hdisj⟩
    refine ⟨fun k hk hMk => ?_, fun k₁ hk₁ k₂ hk₂ hne hM1 hM2 => ?_⟩
    · obtain ⟨i, j, hij, hpi⟩ := pairIndex_surjective hk
      have hmem : s(i, j) ∈ edgeSetOfMask n M := by
        rw [mem_edgeSetOfMask_mk, min_eq_left hij.le, max_eq_right hij.le, hpi]
        exact ⟨by omega, hMk⟩
      have hE' : (denseGraphOfMask n E).toSimpleGraph.Adj i j := hG _ hmem
      rw [denseGraphOfMask_adj_iff, min_eq_left hij.le, max_eq_right hij.le, hpi] at hE'
      exact hE'.2
    · obtain ⟨i₁, j₁, hij₁, hpi₁⟩ := pairIndex_surjective hk₁
      obtain ⟨i₂, j₂, hij₂, hpi₂⟩ := pairIndex_surjective hk₂
      have hmem1 : s(i₁, j₁) ∈ edgeSetOfMask n M := by
        rw [mem_edgeSetOfMask_mk, min_eq_left hij₁.le, max_eq_right hij₁.le, hpi₁]
        exact ⟨by omega, hM1⟩
      have hmem2 : s(i₂, j₂) ∈ edgeSetOfMask n M := by
        rw [mem_edgeSetOfMask_mk, min_eq_left hij₂.le, max_eq_right hij₂.le, hpi₂]
        exact ⟨by omega, hM2⟩
      have hne_e : s(i₁, j₁) ≠ s(i₂, j₂) := fun h => hne (by
        rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rw [← hpi₁, ← hpi₂]
        · omega)
      rw [← hpi₁, ← hpi₂, hdvm _ _ hij₁ j₁.isLt, hdvm _ _ hij₂ j₂.isLt,
        vMask_disjoint_iff hij₁ hij₂]
      refine ⟨fun h => hdisj _ hmem1 _ hmem2 hne_e i₁ (Sym2.mem_mk_left _ _)
          (by rw [Fin.ext h]; exact Sym2.mem_mk_left _ _),
        fun h => hdisj _ hmem1 _ hmem2 hne_e i₁ (Sym2.mem_mk_left _ _)
          (by rw [Fin.ext h]; exact Sym2.mem_mk_right _ _),
        fun h => hdisj _ hmem1 _ hmem2 hne_e j₁ (Sym2.mem_mk_right _ _)
          (by rw [Fin.ext h]; exact Sym2.mem_mk_left _ _),
        fun h => hdisj _ hmem1 _ hmem2 hne_e j₁ (Sym2.mem_mk_right _ _)
          (by rw [Fin.ext h]; exact Sym2.mem_mk_right _ _)⟩

end Papers.arxiv_2607_21276
