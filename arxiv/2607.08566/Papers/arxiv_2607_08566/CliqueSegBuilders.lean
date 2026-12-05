module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Estéban Gabory, "Algorithms and Indexing
   Lower Bounds for Variable String Matching", arXiv:2607.08566,
   https://arxiv.org/abs/2607.08566. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_08566.CliqueWordRAMHelpers
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Verified Word-RAM Clique Gadget Vertex-Segment Builders

This module implements and verifies the `Cslib.WordRAM.Code .standard` routines that test edge
existence in `G` or a neighborhood subgraph `G_v` (`checkSelectedEdgeCode`, `hasEdgeCode`) and
emit the canonical Word-RAM encodings (`encEDSegmentNat`) of the four pre-sorted vertex gadget
segments from Section 4.2 (`gdStartSeg`, `gdEndSeg`, `edStartSeg`, `edEndSeg`). The two
edge-segment writers (`writeGDEdgeSegCode`, `writeEDConnSegCode`) live in
`CliqueEdgeSegBuilders`.

## Main definitions

* `Papers.arxiv_2607_08566.selectedGraph`: unified graph selector (`G` when `useNbr = 0`,
  `neighborSubgraph G v` when `useNbr = 1`).
* `Papers.arxiv_2607_08566.checkSelectedEdgeCode`, `Papers.arxiv_2607_08566.hasEdgeCode`:
  verified `O(1)` edge lookup and `O(n^2)` non-emptiness test for `selectedGraph`.
* `Papers.arxiv_2607_08566.writeGDStartSegCode`, `Papers.arxiv_2607_08566.writeGDEndSegCode`,
  `Papers.arxiv_2607_08566.writeEDStartSegCode`, `Papers.arxiv_2607_08566.writeEDEndSegCode`:
  verified `O(n^2)` Word-RAM writers for the four vertex gadget segments.

## Main results

* `Papers.arxiv_2607_08566.checkSelectedEdgeCode_exec`,
  `Papers.arxiv_2607_08566.hasEdgeCode_exec`: correctness and instruction bounds for edge tests.
* `Papers.arxiv_2607_08566.writeGDStartSegCode_exec`,
  `Papers.arxiv_2607_08566.writeGDEndSegCode_exec`,
  `Papers.arxiv_2607_08566.writeEDStartSegCode_exec`,
  `Papers.arxiv_2607_08566.writeEDEndSegCode_exec`: exact `encEDSegmentNat` emission, memory
  framing, and quadratic instruction bounds.

## References

* Estéban Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  arXiv:2607.08566, Section 4.2.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.WordRAM

/-! ### 1. Unified graph selector and constant-segment encoding identities -/

/-- Unified graph selector: `G.toSimpleGraph` when `useNbr = 0`, and
`neighborSubgraph G.toSimpleGraph ⟨nbrV, _⟩` when `useNbr ≠ 0` and `nbrV < G.dim`. -/
@[expose] def selectedGraph (G : GraphInput) (useNbr nbrV : ℕ) : SimpleGraph (Fin G.dim) :=
  if h : useNbr ≠ 0 ∧ nbrV < G.dim then
    neighborSubgraph G.toSimpleGraph ⟨nbrV, h.2⟩
  else
    G.toSimpleGraph

instance decidableAdj_selectedGraph (G : GraphInput) (useNbr nbrV : ℕ) :
    DecidableRel (selectedGraph G useNbr nbrV).Adj := by
  unfold selectedGraph
  split_ifs <;> infer_instance

theorem selectedGraph_zero (G : GraphInput) (nbrV : ℕ) :
    selectedGraph G 0 nbrV = G.toSimpleGraph := by
  simp [selectedGraph]

theorem selectedGraph_one (G : GraphInput) {nbrV : ℕ} (hv : nbrV < G.dim) :
    selectedGraph G 1 nbrV = neighborSubgraph G.toSimpleGraph ⟨nbrV, hv⟩ := by
  simp [selectedGraph, hv]

/-- Canonical encoding of the single dummy segment in `gdDummyText` is `[1, 1, 0]`. -/
theorem encEDSegmentNat_gdDummySeg :
    encEDSegmentNat (gdDummyText.segments[0]'(by simp [gdDummyText_eq])).toEDSegment =
      [1, 1, 0] := by
  simp [encEDSegmentNat_eq, gdDummyText_eq, GDSegment.toEDSegment_strings]

/-- Canonical encoding of `gdDummyText.toEDString` is `[1, 1, 1, 0]`. -/
theorem encEDStringNat_gdDummyText :
    encEDStringNat gdDummyText.toEDString = [1, 1, 1, 0] := by
  simp [encEDStringNat_eq, gdDummyText_eq, GDString.toEDString_mk, encEDSegmentNat_eq,
    GDSegment.toEDSegment_strings]

/-- Canonical encoding of the delimiter segment `(gdDollarSeg n).toEDSegment` is `[1, 1, n + 1]`. -/
theorem encEDSegmentNat_gdDollarSeg (n : ℕ) :
    encEDSegmentNat (gdDollarSeg n).toEDSegment = [1, 1, n + 1] := by
  simp [encEDSegmentNat_eq, gdDollarSeg_strings, GDSegment.toEDSegment_strings]

/-! ### 2. Generic row-major prefix helpers for edge segments -/

/-- Flattened encoded prefix of row-major filtered pairs before `(u, w)`. -/
@[expose] def adjFlatPrefix {n : ℕ} (P : Fin n → Fin n → Prop) [∀ a b, Decidable (P a b)]
    (f : Fin n → Fin n → List ℕ) (u w : ℕ) : List ℕ :=
  (((List.finRange n).take u).flatMap fun a ↦
    (List.finRange n).flatMap fun b ↦
      if P a b then (f a b).length :: f a b else []) ++
  (if hu : u < n then
    (((List.finRange n).take w).flatMap fun b ↦
      if P ⟨u, hu⟩ b then (f ⟨u, hu⟩ b).length :: f ⟨u, hu⟩ b else [])
   else [])

/-- Number of row-major filtered pairs before `(u, w)`. -/
@[expose] def adjCountPrefix {n : ℕ} (P : Fin n → Fin n → Prop) [∀ a b, Decidable (P a b)]
    (u w : ℕ) : ℕ :=
  (((List.finRange n).take u).flatMap fun a ↦
    (List.finRange n).filterMap fun b ↦ if P a b then some () else none).length +
  (if hu : u < n then
    (((List.finRange n).take w).filterMap fun b ↦
      if P ⟨u, hu⟩ b then some () else none).length
   else 0)

/-- Base value `adjFlatPrefix P f 0 0 = []`. -/
theorem adjFlatPrefix_zero_zero {n : ℕ} (P : Fin n → Fin n → Prop) [∀ a b, Decidable (P a b)]
    (f : Fin n → Fin n → List ℕ) : adjFlatPrefix P f 0 0 = [] := by
  simp [adjFlatPrefix]

/-- Base value `adjCountPrefix P 0 0 = 0`. -/
theorem adjCountPrefix_zero_zero {n : ℕ} (P : Fin n → Fin n → Prop) [∀ a b, Decidable (P a b)] :
    adjCountPrefix P 0 0 = 0 := by
  simp [adjCountPrefix]

theorem adjFlatPrefix_step {n : ℕ} (P : Fin n → Fin n → Prop) [∀ a b, Decidable (P a b)]
    (f : Fin n → Fin n → List ℕ) {u w : ℕ} (hu : u < n) (hw : w < n) :
    adjFlatPrefix P f u (w + 1) =
      adjFlatPrefix P f u w ++
        (if P ⟨u, hu⟩ ⟨w, hw⟩ then (f ⟨u, hu⟩ ⟨w, hw⟩).length :: f ⟨u, hu⟩ ⟨w, hw⟩ else []) := by
  have htake : (List.finRange n).take (w + 1) = (List.finRange n).take w ++ [⟨w, hw⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp [hw])]; simp
  simp only [adjFlatPrefix, hu, ↓reduceDIte, htake, List.flatMap_append, List.flatMap_singleton,
    List.append_assoc]

theorem adjCountPrefix_step {n : ℕ} (P : Fin n → Fin n → Prop) [∀ a b, Decidable (P a b)]
    {u w : ℕ} (hu : u < n) (hw : w < n) :
    adjCountPrefix P u (w + 1) =
      adjCountPrefix P u w + (if P ⟨u, hu⟩ ⟨w, hw⟩ then 1 else 0) := by
  have htake : (List.finRange n).take (w + 1) = (List.finRange n).take w ++ [⟨w, hw⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp [hw])]; simp
  simp only [adjCountPrefix, hu, ↓reduceDIte, htake, List.filterMap_append, List.length_append]
  by_cases hp : P ⟨u, hu⟩ ⟨w, hw⟩ <;> simp [hp]
  omega

theorem adjFlatPrefix_roll {n : ℕ} (P : Fin n → Fin n → Prop) [∀ a b, Decidable (P a b)]
    (f : Fin n → Fin n → List ℕ) {u : ℕ} (hu : u < n) :
    adjFlatPrefix P f u n = adjFlatPrefix P f (u + 1) 0 := by
  have htake_u : (List.finRange n).take (u + 1) = (List.finRange n).take u ++ [⟨u, hu⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp [hu])]; simp
  have htake_n : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
  simp only [adjFlatPrefix, hu, ↓reduceDIte, htake_u, htake_n, List.flatMap_append,
    List.flatMap_singleton]
  by_cases hu1 : u + 1 < n <;> simp [hu1]

theorem adjCountPrefix_roll {n : ℕ} (P : Fin n → Fin n → Prop) [∀ a b, Decidable (P a b)]
    {u : ℕ} (hu : u < n) :
    adjCountPrefix P u n = adjCountPrefix P (u + 1) 0 := by
  have htake_u : (List.finRange n).take (u + 1) = (List.finRange n).take u ++ [⟨u, hu⟩] := by
    rw [List.take_succ_eq_append_getElem (by simp [hu])]; simp
  have htake_n : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
  simp only [adjCountPrefix, hu, ↓reduceDIte, htake_u, htake_n, List.flatMap_append,
    List.flatMap_singleton, List.length_append]
  by_cases hu1 : u + 1 < n <;> simp [hu1]

theorem adjFlatPrefix_end {n : ℕ} (P : Fin n → Fin n → Prop) [∀ a b, Decidable (P a b)]
    (f : Fin n → Fin n → List ℕ) :
    adjFlatPrefix P f n 0 =
      ((List.finRange n).flatMap fun a ↦
        (List.finRange n).filterMap fun b ↦
          if P a b then some (f a b) else none).flatMap fun s ↦ s.length :: s := by
  have htake_n : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
  simp only [adjFlatPrefix, lt_irrefl, ↓reduceDIte, htake_n, List.append_nil, List.flatMap_assoc]
  congr 1; funext a
  induction (List.finRange n) with
  | nil => simp
  | cons b rest ih =>
    simp only [List.flatMap_cons, List.filterMap_cons]
    by_cases hp : P a b <;> simp [hp, ih]

theorem adjCountPrefix_end {n : ℕ} (P : Fin n → Fin n → Prop) [∀ a b, Decidable (P a b)]
    (f : Fin n → Fin n → List ℕ) :
    adjCountPrefix P n 0 =
      ((List.finRange n).flatMap fun a ↦
        (List.finRange n).filterMap fun b ↦
          if P a b then some (f a b) else none).length := by
  have htake_n : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
  simp only [adjCountPrefix, lt_irrefl, ↓reduceDIte, htake_n, Nat.add_zero, List.length_flatMap]
  congr 1; apply List.map_congr_left; intro a _
  induction (List.finRange n) with
  | nil => simp
  | cons b rest ih =>
    simp only [List.filterMap_cons]
    by_cases hp : P a b <;> simp [hp, ih]

theorem adjFlatPrefix_length_le {n : ℕ} (P : Fin n → Fin n → Prop) [∀ a b, Decidable (P a b)]
    (f : Fin n → Fin n → List ℕ) {u w : ℕ} (hu : u ≤ n) (hw : w ≤ n) :
    (adjFlatPrefix P f u w).length ≤ (adjFlatPrefix P f n 0).length := by
  rcases eq_or_lt_of_le hu with rfl | hult
  · simp [adjFlatPrefix]
  · have h1 : (adjFlatPrefix P f u w).length ≤ (adjFlatPrefix P f u n).length := by
      have hsub : ∃ k, w + k = n := ⟨n - w, by omega⟩
      obtain ⟨k, hk⟩ := hsub
      suffices ∀ d, w + d ≤ n → (adjFlatPrefix P f u w).length ≤
          (adjFlatPrefix P f u (w + d)).length by
        simpa [hk] using this k (by omega)
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hle
        calc (adjFlatPrefix P f u w).length
            ≤ (adjFlatPrefix P f u (w + d)).length := ih (by omega)
          _ ≤ (adjFlatPrefix P f u (w + d + 1)).length := by
              rw [adjFlatPrefix_step P f hult (by omega)]; simp
    rw [adjFlatPrefix_roll P f hult] at h1
    have h2 : ∀ d, u + 1 + d ≤ n →
        (adjFlatPrefix P f (u + 1) 0).length ≤ (adjFlatPrefix P f (u + 1 + d) 0).length := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hle
        have hlt' : u + 1 + d < n := by omega
        have hstep : (adjFlatPrefix P f (u + 1 + d) 0).length ≤
            (adjFlatPrefix P f (u + 1 + d) n).length := by
          simp only [adjFlatPrefix, hlt', ↓reduceDIte, List.take_zero, List.flatMap_nil,
            List.append_nil, List.length_append]
          omega
        rw [adjFlatPrefix_roll P f hlt'] at hstep
        exact le_trans (ih (by omega)) hstep
    have hfin := h2 (n - (u + 1)) (by omega)
    rw [Nat.add_sub_cancel' (show u + 1 ≤ n by omega)] at hfin
    exact le_trans h1 hfin

theorem adjCountPrefix_le {n : ℕ} (P : Fin n → Fin n → Prop) [∀ a b, Decidable (P a b)]
    {u w : ℕ} (hu : u ≤ n) (hw : w ≤ n) :
    adjCountPrefix P u w ≤ adjCountPrefix P n 0 := by
  rcases eq_or_lt_of_le hu with rfl | hult
  · simp [adjCountPrefix]
  · have h1 : adjCountPrefix P u w ≤ adjCountPrefix P u n := by
      suffices ∀ d, w + d ≤ n → adjCountPrefix P u w ≤ adjCountPrefix P u (w + d) by
        simpa [Nat.add_sub_cancel' hw] using this (n - w) (by omega)
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hle
        calc adjCountPrefix P u w ≤ adjCountPrefix P u (w + d) := ih (by omega)
          _ ≤ adjCountPrefix P u (w + d + 1) := by
              rw [adjCountPrefix_step P hult (by omega)]; omega
    rw [adjCountPrefix_roll P hult] at h1
    have h2 : ∀ d, u + 1 + d ≤ n →
        adjCountPrefix P (u + 1) 0 ≤ adjCountPrefix P (u + 1 + d) 0 := by
      intro d
      induction d with
      | zero => intro _; simp
      | succ d ih =>
        intro hle
        have hlt' : u + 1 + d < n := by omega
        have hstep : adjCountPrefix P (u + 1 + d) 0 ≤ adjCountPrefix P (u + 1 + d) n := by
          simp only [adjCountPrefix, hlt', ↓reduceDIte, List.take_zero, List.filterMap_nil,
            List.length_nil, Nat.add_zero]
          omega
        rw [adjCountPrefix_roll P hlt'] at hstep
        exact le_trans (ih (by omega)) hstep
    have hfin := h2 (n - (u + 1)) (by omega)
    rw [Nat.add_sub_cancel' (show u + 1 ≤ n by omega)] at hfin
    exact le_trans h1 hfin

/-! ### 3. `checkSelectedEdgeCode` and `hasEdgeCode` -/

/-- `checkSelectedEdgeCode`: checks `(selectedGraph G useNbr nbrV).Adj u w` without modifying
memory (11 regs).
- `r0 = inBase`, `r1 = n`, `r2 = useNbr` (`0` or `1`), `r3 = nbrV`, `r4 = u`, `r5 = w`,
  `r6 = out (0/1)`, `r7..r10 = scratch`. -/
def checkSelectedEdgeCode : Code .standard 11 :=
  .seq (.op (.bin .mul 7 4 1))
    (.seq (.op (.bin .add 7 7 5))
      (.seq (.op (.bin .add 7 7 0))
        (.seq (.op (.const 10 1))
          (.seq (.op (.bin .add 7 7 10))
            (.seq (.op (.load 6 7))
              (.seq (.op (.const 10 0))
                (.branch (.eq 2 10)
                  (.op (.copy 6 6))
                  (.seq (.op (.bin .mul 7 3 1))
                    (.seq (.op (.bin .add 7 7 4))
                      (.seq (.op (.bin .add 7 7 0))
                        (.seq (.op (.const 10 1))
                          (.seq (.op (.bin .add 7 7 10))
                            (.seq (.op (.load 8 7))
                              (.seq (.op (.bin .mul 7 3 1))
                                (.seq (.op (.bin .add 7 7 5))
                                  (.seq (.op (.bin .add 7 7 0))
                                    (.seq (.op (.bin .add 7 7 10))
                                      (.seq (.op (.load 9 7))
                                        (.seq (.op (.bin .mul 6 6 8))
                                              (.op (.bin .mul 6 6 9)))))))))))))))))))))

theorem checkSelectedEdgeCode_isRandFree : checkSelectedEdgeCode.IsRandFree := by decide

theorem checkSelectedEdgeCode_noWidth : ¬checkSelectedEdgeCode.ReadsWidth := by decide

theorem checkSelectedEdgeCode_exec (G : GraphInput) {w inBase useNbr nbrV : ℕ}
    (u v : Fin G.dim) (huse : useNbr = 0 ∨ (useNbr = 1 ∧ nbrV < G.dim))
    {x : Data 11}
    (hr0 : x.regs 0 = inBase) (hr1 : x.regs 1 = G.dim)
    (hr2 : x.regs 2 = useNbr) (hr3 : x.regs 3 = nbrV)
    (hr4 : x.regs 4 = u.val) (hr5 : x.regs 5 = v.val)
    (hG : MemHolds x.mem inBase G.enc)
    (hfit : Fits w (inBase + G.enc.length + 2)) :
    ∃ y, ExecWithin w checkSelectedEdgeCode x y 26 ∧
      y.regs 6 ≤ 1 ∧
      (y.regs 6 = 1 ↔ (selectedGraph G useNbr nbrV).Adj u v) ∧
      y.mem = x.mem := by
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  have hentry : ∀ a b : Fin G.dim,
      1 + a.val * G.dim + b.val < G.enc.length ∧
      x.mem (a.val * G.dim + b.val + inBase + 1) = (G.adj a b).toNat := by
    intro a b
    have hlt : 1 + a.val * G.dim + b.val < G.enc.length := by
      rw [GraphInput.enc_length]
      have h1 : (a.val + 1) * G.dim ≤ G.dim * G.dim := Nat.mul_le_mul_right _ a.isLt
      have h2 : (a.val + 1) * G.dim = a.val * G.dim + G.dim := by ring
      have h3 := b.isLt; omega
    refine ⟨hlt, ?_⟩
    have heq : a.val * G.dim + b.val + inBase + 1 = inBase + (1 + a.val * G.dim + b.val) := by
      omega
    rw [heq, hG _ hlt]
    exact GraphInput.enc_getElem_entry G a b
  obtain ⟨huv_lt, huv_mem⟩ := hentry u v
  have hfu1 : Fits w (u.val * G.dim) := hfit.of_le (by omega)
  have hfu2 : Fits w (u.val * G.dim + v.val) := hfit.of_le (by omega)
  have hfu3 : Fits w (u.val * G.dim + v.val + inBase) := hfit.of_le (by omega)
  have hfu4 : Fits w (u.val * G.dim + v.val + inBase + 1) := hfit.of_le (by omega)
  apply WP.exists_execWithin
  unfold checkSelectedEdgeCode
  rcases huse with rfl | ⟨rfl, hnv⟩
  · wram_exec [hr0, hr1, hr2, hr3, hr4, hr5, huv_mem]
    refine ⟨by wram_simp; cases G.adj u v <;> decide, ?_, rfl⟩
    wram_simp
    rw [selectedGraph_zero]
    change (G.adj u v).toNat = 1 ↔ G.adj u v = true
    cases G.adj u v <;> simp
  · set nv : Fin G.dim := ⟨nbrV, hnv⟩
    obtain ⟨hnu_lt, hnu_mem⟩ := hentry nv u
    obtain ⟨hnv_lt, hnv_mem⟩ := hentry nv v
    have hnu_lt' : 1 + nbrV * G.dim + u.val < G.enc.length := hnu_lt
    have hnv_lt' : 1 + nbrV * G.dim + v.val < G.enc.length := hnv_lt
    have hnu_mem' : x.mem (nbrV * G.dim + u.val + inBase + 1) = (G.adj nv u).toNat := hnu_mem
    have hnv_mem' : x.mem (nbrV * G.dim + v.val + inBase + 1) = (G.adj nv v).toNat := hnv_mem
    have hf1 : Fits w (nbrV * G.dim) := hfit.of_le (by omega)
    have hf2 : Fits w (nbrV * G.dim + u.val) := hfit.of_le (by omega)
    have hf3 : Fits w (nbrV * G.dim + u.val + inBase) := hfit.of_le (by omega)
    have hf4 : Fits w (nbrV * G.dim + u.val + inBase + 1) := hfit.of_le (by omega)
    have hf5 : Fits w (nbrV * G.dim + v.val) := hfit.of_le (by omega)
    have hf6 : Fits w (nbrV * G.dim + v.val + inBase) := hfit.of_le (by omega)
    have hf7 : Fits w (nbrV * G.dim + v.val + inBase + 1) := hfit.of_le (by omega)
    have hf8 : Fits w ((G.adj u v).toNat * (G.adj nv u).toNat) :=
      hfit1.of_le (by cases G.adj u v <;> cases G.adj nv u <;> decide)
    have hf9 : Fits w ((G.adj u v).toNat * (G.adj nv u).toNat * (G.adj nv v).toNat) :=
      hfit1.of_le (by cases G.adj u v <;> cases G.adj nv u <;> cases G.adj nv v <;> decide)
    wram_exec [hr0, hr1, hr2, hr3, hr4, hr5, huv_mem, hnu_mem', hnv_mem']
    refine ⟨by wram_simp; cases G.adj u v <;> cases G.adj nv u <;> cases G.adj nv v <;> decide,
      ?_, rfl⟩
    wram_simp
    rw [selectedGraph_one G hnv]
    change (G.adj u v).toNat * (G.adj nv u).toNat * (G.adj nv v).toNat = 1 ↔
      G.adj nv u = true ∧ G.adj nv v = true ∧ G.adj u v = true
    cases G.adj u v <;> cases G.adj nv u <;> cases G.adj nv v <;> simp

private def hasEdgeCalleeMap : Fin 11 → Fin 18 := fun i ↦ ⟨i.val + 7, by omega⟩

private theorem hasEdgeCalleeMap_inj : Function.Injective hasEdgeCalleeMap := fun _ _ h ↦
  Fin.ext (by simpa [hasEdgeCalleeMap] using congrArg Fin.val h)

/-- `hasEdgeCode`: sets `r4 = 1` iff `∃ u w, (selectedGraph G useNbr nbrV).Adj u w` (`0`
otherwise), modifying ZERO memory (18 regs).
- `r0 = inBase`, `r1 = n`, `r2 = useNbr`, `r3 = nbrV`, `r4 = ans`,
  `r5 = u`, `r6 = w`, `r7..r17 = checkSelectedEdgeCode bank`. -/
def hasEdgeCode : Code .standard 18 :=
  .seq (.op (.const 4 0))
    (.seq (.op (.const 5 0))
      (.loop (.lt 5 1)
        (.seq (.op (.const 6 0))
          (.seq (.loop (.lt 6 1)
                  (.seq (.op (.copy 7 0))
                    (.seq (.op (.copy 8 1))
                      (.seq (.op (.copy 9 2))
                        (.seq (.op (.copy 10 3))
                          (.seq (.op (.copy 11 5))
                            (.seq (.op (.copy 12 6))
                              (.seq (checkSelectedEdgeCode.rename hasEdgeCalleeMap)
                                (.seq (.op (.const 7 1))
                                  (.seq (.branch (.eq 13 7)
                                          (.op (.const 4 1))
                                          (.op (.copy 4 4)))
                                        (.op (.bin .add 6 6 7))))))))))))
            (.seq (.op (.const 7 1))
                  (.op (.bin .add 5 5 7)))))))

theorem hasEdgeCode_isRandFree : hasEdgeCode.IsRandFree := by
  simp [hasEdgeCode, Code.IsRandFree, code_isRandFree_rename, checkSelectedEdgeCode_isRandFree]

theorem hasEdgeCode_noWidth : ¬hasEdgeCode.ReadsWidth := by
  simp [hasEdgeCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, code_readsWidth_rename,
    checkSelectedEdgeCode_noWidth]

theorem hasEdgeCode_exec (G : GraphInput) {w inBase useNbr nbrV : ℕ}
    (huse : useNbr = 0 ∨ (useNbr = 1 ∧ nbrV < G.dim))
    {x : Data 18}
    (hr0 : x.regs 0 = inBase) (hr1 : x.regs 1 = G.dim)
    (hr2 : x.regs 2 = useNbr) (hr3 : x.regs 3 = nbrV)
    (hG : MemHolds x.mem inBase G.enc)
    (hfit : Fits w (inBase + G.enc.length + G.dim + 4)) :
    ∃ y, ExecWithin w hasEdgeCode x y (G.dim * (G.dim * 42 + 8) + 6) ∧
      y.regs 4 ≤ 1 ∧
      (y.regs 4 = 1 ↔ ∃ u v : Fin G.dim, (selectedGraph G useNbr nbrV).Adj u v) ∧
      y.mem = x.mem := by
  set H := selectedGraph G useNbr nbrV
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  apply WP.exists_execWithin
  unfold hasEdgeCode
  wram_exec [hr0, hr1, hr2, hr3]
  apply wp_loop_count (N := G.dim) (T := G.dim * 42 + 6)
    (fun u z ↦ z.regs 0 = inBase ∧ z.regs 1 = G.dim ∧ z.regs 2 = useNbr ∧ z.regs 3 = nbrV ∧
      z.regs 4 ≤ 1 ∧
      (z.regs 4 = 1 ↔ ∃ a b : Fin G.dim, a.val < u ∧ H.Adj a b) ∧
      z.mem = x.mem)
  · exact fun z hz ↦ hz.2.1
  · intro z hz hult
    obtain ⟨hz0, hz1, hz2, hz3, hz4le, hz4iff, hzmem⟩ := hz
    set u := z.regs 5
    have hfu1 : Fits w (u + 1) := hfit.of_le (by omega)
    wram_exec [hz0, hz1, hz2, hz3]
    apply wp_loop_count (N := G.dim) (T := 40)
      (fun v z' ↦ z'.regs 0 = inBase ∧ z'.regs 1 = G.dim ∧ z'.regs 2 = useNbr ∧ z'.regs 3 = nbrV ∧
        z'.regs 5 = u ∧ z'.regs 4 ≤ 1 ∧
        (z'.regs 4 = 1 ↔
          (∃ a b : Fin G.dim, a.val < u ∧ H.Adj a b) ∨
          (∃ b : Fin G.dim, b.val < v ∧ H.Adj ⟨u, hult⟩ b)) ∧
        z'.mem = x.mem)
    · exact fun z' hz' ↦ hz'.2.1
    · intro z' hz' hvlt
      obtain ⟨hz'0, hz'1, hz'2, hz'3, hz'5, hz'4le, hz'4iff, hz'mem⟩ := hz'
      set v := z'.regs 6
      have hfv1 : Fits w (v + 1) := hfit.of_le (by omega)
      wram_exec [hz'0, hz'1, hz'2, hz'3, hz'5]
      apply WP.name; intro z1 hz1'
      obtain ⟨z2, hz2_exec, hz2_post, hz2_fr⟩ :=
        ExecWithin.rename_post hasEdgeCalleeMap_inj
          (checkSelectedEdgeCode_exec G ⟨u, hult⟩ ⟨v, hvlt⟩ huse (w := w) (inBase := inBase)
            (x := z1.comap hasEdgeCalleeMap)
            (by rw [Data.comap_regs, hz1']; wram_simp)
            (by rw [Data.comap_regs, hz1']; wram_simp)
            (by rw [Data.comap_regs, hz1']; wram_simp)
            (by rw [Data.comap_regs, hz1']; wram_simp)
            (by rw [Data.comap_regs, hz1']; wram_simp)
            (by rw [Data.comap_regs, hz1']; wram_simp; rfl)
            (by simpa [Data.comap_mem, hz1', hz'mem] using hG)
            (hfit.of_le (by omega)))
      obtain ⟨_, hz2_iff, hz2_mem⟩ := hz2_post
      have hz2_0 : z2.regs 0 = inBase := by
        rw [hz2_fr 0 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz'0]
      have hz2_1 : z2.regs 1 = G.dim := by
        rw [hz2_fr 1 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz'1]
      have hz2_2 : z2.regs 2 = useNbr := by
        rw [hz2_fr 2 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz'2]
      have hz2_3 : z2.regs 3 = nbrV := by
        rw [hz2_fr 3 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz'3]
      have hz2_4 : z2.regs 4 = z'.regs 4 := by
        rw [hz2_fr 4 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp
      have hz2_5 : z2.regs 5 = u := by
        rw [hz2_fr 5 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp [hz'5]
      have hz2_6 : z2.regs 6 = v := by
        rw [hz2_fr 6 (offsetMap_ne (by omega) (by decide)), hz1']; wram_simp; rfl
      have hz2_13 : z2.regs 13 = 1 ↔ H.Adj ⟨u, hult⟩ ⟨v, hvlt⟩ := by
        simpa [hasEdgeCalleeMap, H] using hz2_iff
      have hz2_mem' : z2.mem = x.mem := by
        have hm1 : z1.mem = z'.mem := by rw [hz1']; rfl
        have hm2 : z2.mem = z1.mem := by simpa [Data.comap_mem] using hz2_mem
        rw [hm2, hm1, hz'mem]
      refine WP.of_execWithin hz2_exec ?_
      wram_exec [hz2_0, hz2_1, hz2_2, hz2_3, hz2_4, hz2_5, hz2_6]
      · have hadj : H.Adj ⟨u, hult⟩ ⟨v, hvlt⟩ := hz2_13.mp (by assumption)
        refine ⟨⟨by wram_simp [hz2_0], by wram_simp [hz2_1], by wram_simp [hz2_2],
          by wram_simp [hz2_3], by wram_simp [hz2_5], by wram_simp, ?_, hz2_mem'⟩,
          by wram_simp [hz2_6]⟩
        wram_simp
        exact ⟨fun _ ↦ Or.inr ⟨⟨v, hvlt⟩, Nat.lt_succ_self v, hadj⟩, fun _ ↦ trivial⟩
      · have hnadj : ¬H.Adj ⟨u, hult⟩ ⟨v, hvlt⟩ := fun h ↦ ‹¬z2.regs 13 = 1› (hz2_13.mpr h)
        refine ⟨⟨by wram_simp [hz2_0], by wram_simp [hz2_1], by wram_simp [hz2_2],
          by wram_simp [hz2_3], by wram_simp [hz2_5], by wram_simp [hz2_4]; exact hz'4le,
          ?_, hz2_mem'⟩, by wram_simp [hz2_6]⟩
        wram_simp [hz2_4]
        rw [hz'4iff]
        constructor
        · rintro (h | ⟨b, hb, hadj⟩)
          · exact Or.inl h
          · exact Or.inr ⟨b, Nat.lt_succ_of_lt hb, hadj⟩
        · rintro (h | ⟨b, hb, hadj⟩)
          · exact Or.inl h
          · by_cases hbv : b.val = v
            · have hb_eq : b = ⟨v, hvlt⟩ := Fin.ext hbv
              subst hb_eq; exact absurd hadj hnadj
            · exact Or.inr ⟨b, by omega, hadj⟩
    · wram_simp; exact Nat.zero_le _
    · refine ⟨by wram_simp [hz0], by wram_simp [hz1], by wram_simp [hz2], by wram_simp [hz3],
        by wram_simp; rfl, by wram_simp; exact hz4le, ?_, hzmem⟩
      wram_simp; rw [hz4iff]
      exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, hb, _⟩ ↦ hb.elim⟩
    · intro z2 ⟨hz2_0, hz2_1, hz2_2, hz2_3, hz2_5, hz2_4le, hz2_4iff, hz2_mem⟩ _
      wram_exec [hz2_0, hz2_1, hz2_2, hz2_3, hz2_5]
      refine ⟨⟨by wram_simp [hz2_0], by wram_simp [hz2_1], by wram_simp [hz2_2],
        by wram_simp [hz2_3], by wram_simp; exact hz2_4le, ?_, hz2_mem⟩, by wram_simp [hz2_5]⟩
      wram_simp; rw [hz2_4iff]
      constructor
      · rintro (⟨a, b, ha, hadj⟩ | ⟨b, _, hadj⟩)
        · exact ⟨a, b, Nat.lt_succ_of_lt ha, hadj⟩
        · exact ⟨⟨u, hult⟩, b, Nat.lt_succ_self u, hadj⟩
      · rintro ⟨a, b, ha, hadj⟩
        by_cases hau : a.val = u
        · have ha_eq : a = ⟨u, hult⟩ := Fin.ext hau
          subst ha_eq; exact Or.inr ⟨b, b.isLt, hadj⟩
        · exact Or.inl ⟨a, b, by omega, hadj⟩
  · wram_simp; exact Nat.zero_le _
  · exact ⟨by wram_simp [hr0], by wram_simp [hr1], by wram_simp [hr2], by wram_simp [hr3],
      by wram_simp, by wram_simp; simp, rfl⟩
  · intro y ⟨_, _, _, _, hy4le, hy4iff, hymem⟩ _
    refine ⟨by wram_simp; rw [show G.dim * 42 + 6 + 2 = G.dim * 42 + 8 by omega]; omega,
      hy4le, ?_, hymem⟩
    rw [hy4iff]
    exact ⟨fun ⟨a, b, _, h⟩ ↦ ⟨a, b, h⟩, fun ⟨a, b, h⟩ ↦ ⟨a, b, a.isLt, h⟩⟩

/-! ### 4. Four vertex-segment writers (`GDStart`, `GDEnd`, `EDStart`, `EDEnd`) -/

private def segZerosMap : Fin 4 → Fin 10 := fun i ↦ ⟨i.val + 4, by omega⟩
private def segRangeMap : Fin 6 → Fin 10 := fun i ↦ ⟨i.val + 4, by omega⟩

private theorem segZerosMap_inj : Function.Injective segZerosMap := fun _ _ h ↦
  Fin.ext (by simpa [segZerosMap] using congrArg Fin.val h)

private theorem segRangeMap_inj : Function.Injective segRangeMap := fun _ _ h ↦
  Fin.ext (by simpa [segRangeMap] using congrArg Fin.val h)

private theorem segZerosCall_exec {w dst cnt n u : ℕ} {z1 : Data 10}
    (hr0 : z1.regs 0 = n) (hr2 : z1.regs 2 = u)
    (hr4 : z1.regs 4 = dst) (hr5 : z1.regs 5 = cnt)
    (hfit : Fits w (dst + cnt + 1)) (hfit1 : Fits w 1) :
    ∃ z2, ExecWithin w (writeZerosCode.rename segZerosMap) z1 z2 (cnt * 7 + 3) ∧
      z2.regs 0 = n ∧ z2.regs 2 = u ∧ z2.regs 4 = dst + cnt ∧
      MemHolds z2.mem dst (List.replicate cnt 0) ∧
      (∀ a, ¬(dst ≤ a ∧ a < dst + cnt) → z2.mem a = z1.mem a) := by
  obtain ⟨z2, hex, ⟨h4, _, hmem, hmfr⟩, hfr⟩ :=
    ExecWithin.rename_post segZerosMap_inj
      (writeZerosCode_exec (w := w) (cur := dst) (count := cnt) (x := z1.comap segZerosMap)
        (by simpa [Data.comap_regs, segZerosMap] using hr4)
        (by simpa [Data.comap_regs, segZerosMap] using hr5) hfit hfit1)
  refine ⟨z2, hex, ?_, ?_, by simpa [segZerosMap] using h4,
    by simpa [Data.comap_mem] using hmem, fun a ha ↦ by simpa [Data.comap_mem] using hmfr a ha⟩
  · rw [hfr 0 (offsetMap_ne (by omega) (by decide)), hr0]
  · rw [hfr 2 (offsetMap_ne (by omega) (by decide)), hr2]

private theorem segRangeCall_exec {w dst startVal cnt n u : ℕ} {z1 : Data 10}
    (hr0 : z1.regs 0 = n) (hr2 : z1.regs 2 = u)
    (hr4 : z1.regs 4 = dst) (hr5 : z1.regs 5 = startVal) (hr6 : z1.regs 6 = cnt)
    (hfit : Fits w (max (dst + cnt) (startVal + cnt) + 1)) (hfit1 : Fits w 1) :
    ∃ z2, ExecWithin w (writeIncRangeCode.rename segRangeMap) z1 z2 (cnt * 7 + 4) ∧
      z2.regs 0 = n ∧ z2.regs 2 = u ∧ z2.regs 4 = dst + cnt ∧
      MemHolds z2.mem dst (List.range' startVal cnt) ∧
      (∀ a, ¬(dst ≤ a ∧ a < dst + cnt) → z2.mem a = z1.mem a) := by
  obtain ⟨z2, hex, ⟨h4, _, _, hmem, hmfr⟩, hfr⟩ :=
    ExecWithin.rename_post segRangeMap_inj
      (writeIncRangeCode_exec (w := w) (cur := dst) (startVal := startVal) (count := cnt)
        (x := z1.comap segRangeMap)
        (by simpa [Data.comap_regs, segRangeMap] using hr4)
        (by simpa [Data.comap_regs, segRangeMap] using hr5)
        (by simpa [Data.comap_regs, segRangeMap] using hr6) hfit hfit1)
  refine ⟨z2, hex, ?_, ?_, by simpa [segRangeMap] using h4,
    by simpa [Data.comap_mem] using hmem, fun a ha ↦ by simpa [Data.comap_mem] using hmfr a ha⟩
  · rw [hfr 0 (offsetMap_ne (by omega) (by decide)), hr0]
  · rw [hfr 2 (offsetMap_ne (by omega) (by decide)), hr2]

private theorem encSeg_prefix_eq {n : ℕ} {seg : EDSegment ℕ} {f : Fin n → List ℕ}
    (hsort : seg.strings.sort natListRel = (List.finRange n).map f) :
    encEDSegmentNat seg =
      n :: ((List.finRange n).flatMap fun u ↦ (f u).length :: f u) := by
  have hcard : seg.strings.card = n := by
    have hlen := congrArg List.length hsort
    simpa [Finset.length_sort] using hlen
  simp only [encEDSegmentNat_eq, hcard, hsort, List.flatMap_map]

/-- Shared outer-loop driver for the four vertex-segment writers (`writeGDStartSegCode`,
`writeGDEndSegCode`, `writeEDStartSegCode`, `writeEDEndSegCode`). -/
private theorem writeVertexSegLoop_exec {n w cur T : ℕ} {body : Code .standard 10}
    {seg : EDSegment ℕ} (pref : ℕ → List ℕ)
    (hp0 : pref 0 = [n]) (hpn : pref n = encEDSegmentNat seg)
    {x : Data 10} (hr0 : x.regs 0 = n) (hr1 : x.regs 1 = cur)
    (hfit1 : Fits w 1) (hfit_c1 : Fits w (cur + 1))
    (hstep : ∀ z : Data 10,
      z.regs 0 = n ∧ z.regs 1 = cur + (pref (z.regs 2)).length ∧
      MemHolds z.mem cur (pref (z.regs 2)) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur + (pref (z.regs 2)).length) → z.mem a = x.mem a) →
      z.regs 2 < n →
      WP w body z fun z' t ↦ t ≤ T ∧
        (z'.regs 0 = n ∧ z'.regs 1 = cur + (pref (z.regs 2 + 1)).length ∧
          MemHolds z'.mem cur (pref (z.regs 2 + 1)) ∧
          (∀ a, ¬(cur ≤ a ∧ a < cur + (pref (z.regs 2 + 1)).length) → z'.mem a = x.mem a)) ∧
        z'.regs 2 = z.regs 2 + 1) :
    ∃ y, ExecWithin w
      (.seq (.op (.store 1 0))
        (.seq (.op (.const 3 1))
          (.seq (.op (.bin .add 1 1 3))
            (.seq (.op (.const 2 0))
              (.loop (.lt 2 0) body))))) x y (n * (T + 2) + 8) ∧
      y.regs 0 = n ∧
      y.regs 1 = cur + (encEDSegmentNat seg).length ∧
      MemHolds y.mem cur (encEDSegmentNat seg) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur + (encEDSegmentNat seg).length) → y.mem a = x.mem a) := by
  have hfit0 : Fits w 0 := fits_zero w
  apply WP.exists_execWithin
  wram_exec [hr0, hr1]
  apply wp_loop_count (N := n) (T := T)
    (fun k z ↦ z.regs 0 = n ∧ z.regs 1 = cur + (pref k).length ∧
      MemHolds z.mem cur (pref k) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur + (pref k).length) → z.mem a = x.mem a))
  · exact fun z hz ↦ hz.1
  · exact hstep
  · wram_simp; exact Nat.zero_le _
  · refine ⟨by wram_simp [hr0], by wram_simp; simp [hp0], ?_, ?_⟩
    · intro t ht; have ht0 : t = 0 := by simp [hp0] at ht; omega
      subst ht0; simp [hp0, Data.set_mem, Data.write_mem]
    · intro a ha; simp [hp0] at ha
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega)]
  · intro y ⟨hy0, hy1, hymem, hyfr⟩ _
    rw [hpn] at hy1 hymem hyfr
    exact ⟨by wram_simp; omega, hy0, hy1, hymem, hyfr⟩

/-- `writeGDStartSegCode`: writes `encEDSegmentNat (gdStartSeg n hn).toEDSegment` at `r1`,
advancing `r1` by `(encEDSegmentNat ...).length` (10 regs).
- `r0 = n`, `r1 = cur`, `r2 = u`, `r3 = tmp`, `r4..r9 = writeZerosCode / writeIncRangeCode bank`. -/
def writeGDStartSegCode : Code .standard 10 :=
  .seq (.op (.store 1 0))
    (.seq (.op (.const 3 1))
      (.seq (.op (.bin .add 1 1 3))
        (.seq (.op (.const 2 0))
          (.loop (.lt 2 0)
            (.seq (.op (.store 1 0))
              (.seq (.op (.const 3 1))
                (.seq (.op (.bin .add 1 1 3))
                  (.seq (.op (.copy 4 1))
                    (.seq (.op (.bin .sub 5 0 2))
                      (.seq (writeZerosCode.rename segZerosMap)
                        (.seq (.op (.copy 1 4))
                          (.seq (.op (.copy 4 1))
                            (.seq (.op (.const 5 1))
                              (.seq (.op (.copy 6 2))
                                (.seq (writeIncRangeCode.rename segRangeMap)
                                  (.seq (.op (.copy 1 4))
                                    (.seq (.op (.const 3 1))
                                          (.op (.bin .add 2 2 3)))))))))))))))))))

theorem writeGDStartSegCode_isRandFree : writeGDStartSegCode.IsRandFree := by
  simp [writeGDStartSegCode, Code.IsRandFree, code_isRandFree_rename,
    writeZerosCode_isRandFree, writeIncRangeCode_isRandFree]

theorem writeGDStartSegCode_noWidth : ¬writeGDStartSegCode.ReadsWidth := by
  simp [writeGDStartSegCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, code_readsWidth_rename,
    writeZerosCode_noWidth, writeIncRangeCode_noWidth]

theorem writeGDStartSegCode_exec {n w cur : ℕ} (hn : 0 < n) {x : Data 10}
    (hr0 : x.regs 0 = n) (hr1 : x.regs 1 = cur)
    (hfit : Fits w (cur + (encEDSegmentNat (gdStartSeg n hn).toEDSegment).length + n + 4)) :
    ∃ y, ExecWithin w writeGDStartSegCode x y (n * (14 * n + 26) + 8) ∧
      y.regs 0 = n ∧
      y.regs 1 = cur + (encEDSegmentNat (gdStartSeg n hn).toEDSegment).length ∧
      MemHolds y.mem cur (encEDSegmentNat (gdStartSeg n hn).toEDSegment) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur + (encEDSegmentNat (gdStartSeg n hn).toEDSegment).length) →
        y.mem a = x.mem a) := by
  have henc : encEDSegmentNat (gdStartSeg n hn).toEDSegment =
      n :: ((List.finRange n).flatMap fun u ↦ n :: gdVertexStart n u) := by
    have h := encSeg_prefix_eq (seg := (gdStartSeg n hn).toEDSegment) (f := gdVertexStart n)
      (by simpa [GDSegment.toEDSegment_strings] using sort_gdStartSeg n hn)
    simpa [gdVertexStart_length] using h
  let pref : ℕ → List ℕ := fun k ↦
    n :: (((List.finRange n).take k).flatMap fun u ↦ n :: gdVertexStart n u)
  have hplen : ∀ k ≤ n, (pref k).length = 1 + k * (n + 1) := by
    intro k hk
    simp only [pref, List.length_cons, List.length_flatMap]
    have hmap : (((List.finRange n).take k).map fun u ↦ (gdVertexStart n u).length + 1) =
        List.replicate k (n + 1) := by
      apply List.ext_getElem
      · simp [hk]
      · intro i hi₁ hi₂; simp [gdVertexStart_length]
    rw [hmap, List.sum_replicate, smul_eq_mul]; omega
  have hfull_len : (encEDSegmentNat (gdStartSeg n hn).toEDSegment).length = 1 + n * (n + 1) := by
    have htake : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
    have : encEDSegmentNat (gdStartSeg n hn).toEDSegment = pref n := by simp [henc, pref, htake]
    rw [this, hplen n (le_refl _)]
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  have hfit_c1 : Fits w (cur + 1) := hfit.of_le (by omega)
  have hp0 : pref 0 = [n] := by simp [pref]
  have hpn : pref n = encEDSegmentNat (gdStartSeg n hn).toEDSegment := by
    have htake : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
    simp [henc, pref, htake]
  rw [show 14 * n + 26 = (14 * n + 24) + 2 by omega]
  unfold writeGDStartSegCode
  apply writeVertexSegLoop_exec pref hp0 hpn hr0 hr1 hfit1 hfit_c1
  · intro z hz hult
    obtain ⟨hz0, hz1, hzmem, hzfr⟩ := hz
    set u := z.regs 2
    have hpk : (pref u).length = 1 + u * (n + 1) := hplen u (Nat.le_of_lt hult)
    have hpk1 : (pref (u + 1)).length = (pref u).length + (n + 1) := by
      rw [hplen (u + 1) hult, hpk]; ring
    have hnext : pref (u + 1) = pref u ++ (n :: gdVertexStart n ⟨u, hult⟩) := by
      have htake : (List.finRange n).take (u + 1) = (List.finRange n).take u ++ [⟨u, hult⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hult])]; simp
      simp [pref, htake, List.flatMap_append]
    have hpk1_le : (pref u).length + (n + 1) ≤
        (encEDSegmentNat (gdStartSeg n hn).toEDSegment).length := by
      rw [hfull_len, hpk]; have : (u + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ hult
      nlinarith only [this]
    have hfc1 : Fits w (cur + (pref u).length + 1) := hfit.of_le (by omega)
    have hfnu : Fits w (n - u) := hfit.of_le (by omega)
    wram_exec [hz0, hz1]
    apply WP.name; intro z1 hz1'
    have hz1_mem : z1.mem = Function.update z.mem (cur + (pref u).length) n := by
      rw [hz1']; simp [Data.set_mem, Data.write_mem]
    obtain ⟨z2, hz2_exec, hz2_0, hz2_2, hz2_4', hz2_mem, hz2_mfr'⟩ :=
      segZerosCall_exec (w := w) (dst := cur + (pref u).length + 1) (cnt := n - u) (n := n)
        (u := u) (z1 := z1)
        (by rw [hz1']; wram_simp [hz0]) (by rw [hz1']; wram_simp; rfl)
        (by rw [hz1']; wram_simp) (by rw [hz1']; wram_simp; rfl)
        (hfit.of_le (by omega)) hfit1
    refine WP.of_execWithin hz2_exec ?_
    wram_exec [hz2_0, hz2_2, hz2_4']
    apply WP.name; intro z3 hz3'
    obtain ⟨z4, hz4_exec, hz4_0, hz4_2, hz4_4', hz4_mem, hz4_mfr⟩ :=
      segRangeCall_exec (w := w) (dst := cur + (pref u).length + 1 + (n - u))
        (startVal := 1) (cnt := u) (n := n) (u := u) (z1 := z3)
        (by rw [hz3']; wram_simp [hz2_0]) (by rw [hz3']; wram_simp [hz2_2])
        (by rw [hz3']; wram_simp) (by rw [hz3']; wram_simp) (by rw [hz3']; wram_simp)
        (hfit.of_le (by
          have := le_max_left (cur + (pref u).length + 1 + (n - u) + u) (1 + u)
          have := le_max_right (cur + (pref u).length + 1 + (n - u) + u) (1 + u)
          omega)) hfit1
    have hz4_mfr' : ∀ a, ¬(cur + (pref u).length + 1 + (n - u) ≤ a ∧
        a < cur + (pref u).length + 1 + (n - u) + u) → z4.mem a = z2.mem a := fun a ha ↦ by
      have hm3 : z3.mem = z2.mem := by rw [hz3']; rfl
      rw [hz4_mfr a ha, hm3]
    have hfu1 : Fits w (u + 1) := hfit.of_le (by omega)
    refine WP.of_execWithin hz4_exec ?_
    wram_exec [hz4_0, hz4_2, hz4_4']
    refine ⟨⟨by wram_simp [hz4_0], by wram_simp; rw [hpk1]; omega, ?_, ?_⟩, by wram_simp [hz4_2]⟩
    · rw [hnext, memHolds_append_iff]
      refine ⟨hzmem.of_eq_on fun a ha1 ha2 ↦ ?_, ?_⟩
      · simp only [Data.set_mem]
        rw [hz4_mfr' a (by omega), hz2_mfr' a (by omega), hz1_mem, Function.update_of_ne (by omega)]
      · have hcons : n :: gdVertexStart n ⟨u, hult⟩ =
            [n] ++ (List.replicate (n - u) 0 ++ List.range' 1 u) := by
          simp [gdVertexStart_eq, cliqueM_take_eq_range' (Nat.le_of_lt hult)]
        rw [hcons, memHolds_append_iff]
        refine ⟨fun t ht ↦ ?_, ?_⟩
        · have ht0 : t = 0 := by simp at ht; omega
          subst ht0; simp only [Data.set_mem, Nat.add_zero]
          rw [hz4_mfr' _ (by omega), hz2_mfr' _ (by omega), hz1_mem, Function.update_self]; rfl
        · rw [memHolds_append_iff]
          refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
          · simp only [List.length_replicate] at ht
            simp only [Data.set_mem]
            have heq : cur + (pref u).length + [n].length + t =
                cur + (pref u).length + 1 + t := by simp
            rw [heq, hz4_mfr' _ (by omega)]
            exact hz2_mem t (by simpa using ht)
          · simp only [List.length_range'] at ht
            simp only [Data.set_mem]
            have heq : cur + (pref u).length + [n].length + (List.replicate (n - u) 0).length + t =
                cur + (pref u).length + 1 + (n - u) + t := by simp
            rw [heq]
            exact hz4_mem t (by simpa using ht)
    · intro a ha
      rw [hpk1] at ha
      simp only [Data.set_mem]
      rw [hz4_mfr' a (by omega), hz2_mfr' a (by omega), hz1_mem, Function.update_of_ne (by omega)]
      exact hzfr a (by omega)

/-- `writeGDEndSegCode`: writes `encEDSegmentNat (gdEndSeg n hn).toEDSegment` at `r1`,
advancing `r1` by `(encEDSegmentNat ...).length` (10 regs).
- `r0 = n`, `r1 = cur`, `r2 = u`, `r3 = tmp`, `r4..r9 = writeIncRangeCode / writeZerosCode bank`. -/
def writeGDEndSegCode : Code .standard 10 :=
  .seq (.op (.store 1 0))
    (.seq (.op (.const 3 1))
      (.seq (.op (.bin .add 1 1 3))
        (.seq (.op (.const 2 0))
          (.loop (.lt 2 0)
            (.seq (.op (.store 1 0))
              (.seq (.op (.const 3 1))
                (.seq (.op (.bin .add 1 1 3))
                  (.seq (.op (.copy 4 1))
                    (.seq (.op (.bin .add 5 2 3))
                      (.seq (.op (.bin .sub 6 0 2))
                        (.seq (writeIncRangeCode.rename segRangeMap)
                          (.seq (.op (.copy 1 4))
                            (.seq (.op (.copy 4 1))
                              (.seq (.op (.copy 5 2))
                                (.seq (writeZerosCode.rename segZerosMap)
                                  (.seq (.op (.copy 1 4))
                                    (.seq (.op (.const 3 1))
                                          (.op (.bin .add 2 2 3)))))))))))))))))))

theorem writeGDEndSegCode_isRandFree : writeGDEndSegCode.IsRandFree := by
  simp [writeGDEndSegCode, Code.IsRandFree, code_isRandFree_rename,
    writeZerosCode_isRandFree, writeIncRangeCode_isRandFree]

theorem writeGDEndSegCode_noWidth : ¬writeGDEndSegCode.ReadsWidth := by
  simp [writeGDEndSegCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, code_readsWidth_rename,
    writeZerosCode_noWidth, writeIncRangeCode_noWidth]

theorem writeGDEndSegCode_exec {n w cur : ℕ} (hn : 0 < n) {x : Data 10}
    (hr0 : x.regs 0 = n) (hr1 : x.regs 1 = cur)
    (hfit : Fits w (cur + (encEDSegmentNat (gdEndSeg n hn).toEDSegment).length + n + 4)) :
    ∃ y, ExecWithin w writeGDEndSegCode x y (n * (14 * n + 26) + 8) ∧
      y.regs 0 = n ∧
      y.regs 1 = cur + (encEDSegmentNat (gdEndSeg n hn).toEDSegment).length ∧
      MemHolds y.mem cur (encEDSegmentNat (gdEndSeg n hn).toEDSegment) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur + (encEDSegmentNat (gdEndSeg n hn).toEDSegment).length) →
        y.mem a = x.mem a) := by
  have henc : encEDSegmentNat (gdEndSeg n hn).toEDSegment =
      n :: ((List.finRange n).flatMap fun u ↦ n :: gdVertexEnd n u) := by
    have h := encSeg_prefix_eq (seg := (gdEndSeg n hn).toEDSegment) (f := gdVertexEnd n)
      (by simpa [GDSegment.toEDSegment_strings] using sort_gdEndSeg n hn)
    simpa [gdVertexEnd_length] using h
  let pref : ℕ → List ℕ := fun k ↦
    n :: (((List.finRange n).take k).flatMap fun u ↦ n :: gdVertexEnd n u)
  have hplen : ∀ k ≤ n, (pref k).length = 1 + k * (n + 1) := by
    intro k hk
    simp only [pref, List.length_cons, List.length_flatMap]
    have hmap : (((List.finRange n).take k).map fun u ↦ (gdVertexEnd n u).length + 1) =
        List.replicate k (n + 1) := by
      apply List.ext_getElem
      · simp [hk]
      · intro i hi₁ hi₂; simp [gdVertexEnd_length]
    rw [hmap, List.sum_replicate, smul_eq_mul]; omega
  have hfull_len : (encEDSegmentNat (gdEndSeg n hn).toEDSegment).length = 1 + n * (n + 1) := by
    have htake : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
    have : encEDSegmentNat (gdEndSeg n hn).toEDSegment = pref n := by simp [henc, pref, htake]
    rw [this, hplen n (le_refl _)]
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  have hfit_c1 : Fits w (cur + 1) := hfit.of_le (by omega)
  have hp0 : pref 0 = [n] := by simp [pref]
  have hpn : pref n = encEDSegmentNat (gdEndSeg n hn).toEDSegment := by
    have htake : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
    simp [henc, pref, htake]
  rw [show 14 * n + 26 = (14 * n + 24) + 2 by omega]
  unfold writeGDEndSegCode
  apply writeVertexSegLoop_exec pref hp0 hpn hr0 hr1 hfit1 hfit_c1
  · intro z hz hult
    obtain ⟨hz0, hz1, hzmem, hzfr⟩ := hz
    set u := z.regs 2
    have hpk : (pref u).length = 1 + u * (n + 1) := hplen u (Nat.le_of_lt hult)
    have hpk1 : (pref (u + 1)).length = (pref u).length + (n + 1) := by
      rw [hplen (u + 1) hult, hpk]; ring
    have hnext : pref (u + 1) = pref u ++ (n :: gdVertexEnd n ⟨u, hult⟩) := by
      have htake : (List.finRange n).take (u + 1) = (List.finRange n).take u ++ [⟨u, hult⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hult])]; simp
      simp [pref, htake, List.flatMap_append]
    have hpk1_le : (pref u).length + (n + 1) ≤
        (encEDSegmentNat (gdEndSeg n hn).toEDSegment).length := by
      rw [hfull_len, hpk]; have : (u + 1) * (n + 1) ≤ n * (n + 1) := Nat.mul_le_mul_right _ hult
      nlinarith only [this]
    have hfc1 : Fits w (cur + (pref u).length + 1) := hfit.of_le (by omega)
    have hfu1 : Fits w (u + 1) := hfit.of_le (by omega)
    have hfnu : Fits w (n - u) := hfit.of_le (by omega)
    wram_exec [hz0, hz1]
    apply WP.name; intro z1 hz1'
    have hz1_mem : z1.mem = Function.update z.mem (cur + (pref u).length) n := by
      rw [hz1']; simp [Data.set_mem, Data.write_mem]
    obtain ⟨z2, hz2_exec, hz2_0, hz2_2, hz2_4', hz2_mem, hz2_mfr'⟩ :=
      segRangeCall_exec (w := w) (dst := cur + (pref u).length + 1) (startVal := u + 1)
        (cnt := n - u) (n := n) (u := u) (z1 := z1)
        (by rw [hz1']; wram_simp [hz0]) (by rw [hz1']; wram_simp; rfl)
        (by rw [hz1']; wram_simp) (by rw [hz1']; wram_simp; rfl) (by rw [hz1']; wram_simp; rfl)
        (hfit.of_le (by
          have := le_max_left (cur + (pref u).length + 1 + (n - u)) (u + 1 + (n - u))
          have := le_max_right (cur + (pref u).length + 1 + (n - u)) (u + 1 + (n - u))
          omega)) hfit1
    refine WP.of_execWithin hz2_exec ?_
    wram_exec [hz2_0, hz2_2, hz2_4']
    apply WP.name; intro z3 hz3'
    obtain ⟨z4, hz4_exec, hz4_0, hz4_2, hz4_4', hz4_mem, hz4_mfr⟩ :=
      segZerosCall_exec (w := w) (dst := cur + (pref u).length + 1 + (n - u)) (cnt := u)
        (n := n) (u := u) (z1 := z3)
        (by rw [hz3']; wram_simp [hz2_0]) (by rw [hz3']; wram_simp [hz2_2])
        (by rw [hz3']; wram_simp) (by rw [hz3']; wram_simp)
        (hfit.of_le (by omega)) hfit1
    have hz4_mfr' : ∀ a, ¬(cur + (pref u).length + 1 + (n - u) ≤ a ∧
        a < cur + (pref u).length + 1 + (n - u) + u) → z4.mem a = z2.mem a := fun a ha ↦ by
      have hm3 : z3.mem = z2.mem := by rw [hz3']; rfl
      rw [hz4_mfr a ha, hm3]
    refine WP.of_execWithin hz4_exec ?_
    wram_exec [hz4_0, hz4_2, hz4_4']
    refine ⟨⟨by wram_simp [hz4_0], by wram_simp; rw [hpk1]; omega, ?_, ?_⟩, by wram_simp [hz4_2]⟩
    · rw [hnext, memHolds_append_iff]
      refine ⟨hzmem.of_eq_on fun a ha1 ha2 ↦ ?_, ?_⟩
      · simp only [Data.set_mem]
        rw [hz4_mfr' a (by omega), hz2_mfr' a (by omega), hz1_mem, Function.update_of_ne (by omega)]
      · have hcons : n :: gdVertexEnd n ⟨u, hult⟩ =
            [n] ++ (List.range' (u + 1) (n - u) ++ List.replicate u 0) := by
          simp [gdVertexEnd_eq, cliqueM_drop_eq_range']
        rw [hcons, memHolds_append_iff]
        refine ⟨fun t ht ↦ ?_, ?_⟩
        · have ht0 : t = 0 := by simp at ht; omega
          subst ht0; simp only [Data.set_mem, Nat.add_zero]
          rw [hz4_mfr' _ (by omega), hz2_mfr' _ (by omega), hz1_mem, Function.update_self]; rfl
        · rw [memHolds_append_iff]
          refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
          · simp only [List.length_range'] at ht
            simp only [Data.set_mem]
            have heq : cur + (pref u).length + [n].length + t =
                cur + (pref u).length + 1 + t := by simp
            rw [heq, hz4_mfr' _ (by omega)]
            exact hz2_mem t (by simpa using ht)
          · simp only [List.length_replicate] at ht
            simp only [Data.set_mem]
            have heq : cur + (pref u).length + [n].length +
                (List.range' (u + 1) (n - u)).length + t =
                cur + (pref u).length + 1 + (n - u) + t := by simp
            rw [heq]
            exact hz4_mem t (by simpa using ht)
    · intro a ha
      rw [hpk1] at ha
      simp only [Data.set_mem]
      rw [hz4_mfr' a (by omega), hz2_mfr' a (by omega), hz1_mem, Function.update_of_ne (by omega)]
      exact hzfr a (by omega)

/-- `writeEDStartSegCode`: writes `encEDSegmentNat (edStartSeg n hn)` at `r1`, advancing `r1`
by `(encEDSegmentNat (edStartSeg n hn)).length` (10 regs). -/
def writeEDStartSegCode : Code .standard 10 :=
  .seq (.op (.store 1 0))
    (.seq (.op (.const 3 1))
      (.seq (.op (.bin .add 1 1 3))
        (.seq (.op (.const 2 0))
          (.loop (.lt 2 0)
            (.seq (.op (.const 3 1))
              (.seq (.op (.bin .add 4 2 3))
                (.seq (.op (.store 1 4))
                  (.seq (.op (.bin .add 1 1 3))
                    (.seq (.op (.bin .add 4 0 3))
                      (.seq (.op (.store 1 4))
                        (.seq (.op (.bin .add 1 1 3))
                          (.seq (.op (.copy 4 1))
                            (.seq (.op (.const 5 1))
                              (.seq (.op (.copy 6 2))
                                (.seq (writeIncRangeCode.rename segRangeMap)
                                  (.seq (.op (.copy 1 4))
                                    (.seq (.op (.const 3 1))
                                          (.op (.bin .add 2 2 3)))))))))))))))))))

theorem writeEDStartSegCode_isRandFree : writeEDStartSegCode.IsRandFree := by
  simp [writeEDStartSegCode, Code.IsRandFree, code_isRandFree_rename, writeIncRangeCode_isRandFree]

theorem writeEDStartSegCode_noWidth : ¬writeEDStartSegCode.ReadsWidth := by
  simp [writeEDStartSegCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, code_readsWidth_rename,
    writeIncRangeCode_noWidth]

theorem writeEDStartSegCode_exec {n w cur : ℕ} (hn : 0 < n) {x : Data 10}
    (hr0 : x.regs 0 = n) (hr1 : x.regs 1 = cur)
    (hfit : Fits w (cur + (encEDSegmentNat (edStartSeg n hn)).length + n + 4)) :
    ∃ y, ExecWithin w writeEDStartSegCode x y (n * (7 * n + 24) + 8) ∧
      y.regs 0 = n ∧
      y.regs 1 = cur + (encEDSegmentNat (edStartSeg n hn)).length ∧
      MemHolds y.mem cur (encEDSegmentNat (edStartSeg n hn)) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur + (encEDSegmentNat (edStartSeg n hn)).length) →
        y.mem a = x.mem a) := by
  have henc : encEDSegmentNat (edStartSeg n hn) =
      n :: ((List.finRange n).flatMap fun u ↦ (edVertexStart n u).length :: edVertexStart n u) :=
    encSeg_prefix_eq (sort_edStartSeg n hn)
  let pref : ℕ → List ℕ := fun k ↦
    n :: (((List.finRange n).take k).flatMap fun u ↦
      (edVertexStart n u).length :: edVertexStart n u)
  have hpref_le : ∀ k ≤ n, (pref k).length ≤ (encEDSegmentNat (edStartSeg n hn)).length := by
    intro k _
    have hsplit : encEDSegmentNat (edStartSeg n hn) =
        pref k ++ (((List.finRange n).drop k).flatMap fun u ↦
          (edVertexStart n u).length :: edVertexStart n u) := by
      rw [henc]
      conv_lhs => rw [← List.take_append_drop k (List.finRange n), List.flatMap_append]
      rfl
    rw [hsplit, List.length_append]; omega
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  have hfit_c1 : Fits w (cur + 1) := hfit.of_le (by omega)
  have hfit_n1 : Fits w (n + 1) := hfit.of_le (by omega)
  have hp0 : pref 0 = [n] := by simp [pref]
  have hpn : pref n = encEDSegmentNat (edStartSeg n hn) := by
    have htake : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
    simp [henc, pref, htake]
  rw [show 7 * n + 24 = (7 * n + 22) + 2 by omega]
  unfold writeEDStartSegCode
  apply writeVertexSegLoop_exec pref hp0 hpn hr0 hr1 hfit1 hfit_c1
  · intro z hz hult
    obtain ⟨hz0, hz1, hzmem, hzfr⟩ := hz
    set u := z.regs 2
    have hulen : (edVertexStart n ⟨u, hult⟩).length = u + 1 := by
      simp [edVertexStart_eq, Nat.le_of_lt hult]
    have hnext : pref (u + 1) = pref u ++ ((u + 1) :: edVertexStart n ⟨u, hult⟩) := by
      have htake : (List.finRange n).take (u + 1) = (List.finRange n).take u ++ [⟨u, hult⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hult])]; simp
      simp [pref, htake, List.flatMap_append, hulen]
    have hpk1 : (pref (u + 1)).length = (pref u).length + (u + 2) := by
      rw [hnext]; simp [hulen]
    have hpk1_le : (pref u).length + (u + 2) ≤ (encEDSegmentNat (edStartSeg n hn)).length := by
      rw [← hpk1]; exact hpref_le (u + 1) hult
    have hfu1 : Fits w (u + 1) := hfit.of_le (by omega)
    have hfc1 : Fits w (cur + (pref u).length + 1) := hfit.of_le (by omega)
    have hfc2 : Fits w (cur + (pref u).length + 1 + 1) := hfit.of_le (by omega)
    wram_exec [hz0, hz1]
    apply WP.name; intro z1 hz1'
    have hz1_mem : z1.mem =
        Function.update (Function.update z.mem (cur + (pref u).length) (u + 1))
          (cur + (pref u).length + 1) (n + 1) := by
      rw [hz1']; simp [Data.set_mem, Data.write_mem]; rfl
    obtain ⟨z2, hz2_exec, hz2_0, hz2_2, hz2_4', hz2_mem, hz2_mfr'⟩ :=
      segRangeCall_exec (w := w) (dst := cur + (pref u).length + 2) (startVal := 1)
        (cnt := u) (n := n) (u := u) (z1 := z1)
        (by rw [hz1']; wram_simp [hz0]) (by rw [hz1']; wram_simp; rfl)
        (by rw [hz1']; wram_simp) (by rw [hz1']; wram_simp) (by rw [hz1']; wram_simp; rfl)
        (hfit.of_le (by
          have := le_max_left (cur + (pref u).length + 2 + u) (1 + u)
          have := le_max_right (cur + (pref u).length + 2 + u) (1 + u)
          omega)) hfit1
    refine WP.of_execWithin hz2_exec ?_
    wram_exec [hz2_0, hz2_2, hz2_4']
    refine ⟨⟨by wram_simp [hz2_0], by wram_simp; rw [hpk1]; omega, ?_, ?_⟩, by wram_simp [hz2_2]⟩
    · rw [hnext, memHolds_append_iff]
      refine ⟨hzmem.of_eq_on fun a ha1 ha2 ↦ ?_, ?_⟩
      · simp only [Data.set_mem]
        rw [hz2_mfr' a (by omega), hz1_mem, Function.update_of_ne (by omega),
          Function.update_of_ne (by omega)]
      · have hcons : (u + 1) :: edVertexStart n ⟨u, hult⟩ =
            [u + 1, n + 1] ++ List.range' 1 u := by
          simp [edVertexStart_eq, cliqueM_take_eq_range' (Nat.le_of_lt hult)]
        rw [hcons, memHolds_append_iff]
        refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
        · simp only [List.length_cons, List.length_nil] at ht
          simp only [Data.set_mem]
          rw [hz2_mfr' _ (by omega), hz1_mem]
          match t, ht with
          | 0, _ =>
            simp only [Nat.add_zero]
            rw [Function.update_of_ne (by omega), Function.update_self]; rfl
          | 1, _ => rw [Function.update_self]; rfl
        · simp only [List.length_range'] at ht
          simp only [Data.set_mem]
          have heq : cur + (pref u).length + [u + 1, n + 1].length + t =
              cur + (pref u).length + 2 + t := by simp
          rw [heq]
          exact hz2_mem t (by simpa using ht)
    · intro a ha
      rw [hpk1] at ha
      simp only [Data.set_mem]
      rw [hz2_mfr' a (by omega), hz1_mem, Function.update_of_ne (by omega),
        Function.update_of_ne (by omega)]
      exact hzfr a (by omega)

/-- `writeEDEndSegCode`: writes `encEDSegmentNat (edEndSeg n hn)` at `r1`, advancing `r1`
by `(encEDSegmentNat (edEndSeg n hn)).length` (10 regs). -/
def writeEDEndSegCode : Code .standard 10 :=
  .seq (.op (.store 1 0))
    (.seq (.op (.const 3 1))
      (.seq (.op (.bin .add 1 1 3))
        (.seq (.op (.const 2 0))
          (.loop (.lt 2 0)
            (.seq (.op (.bin .sub 4 0 2))
              (.seq (.op (.const 3 1))
                (.seq (.op (.bin .add 5 4 3))
                  (.seq (.op (.store 1 5))
                    (.seq (.op (.bin .add 1 1 3))
                      (.seq (.op (.copy 6 4))
                        (.seq (.op (.copy 4 1))
                          (.seq (.op (.bin .add 5 2 3))
                            (.seq (writeIncRangeCode.rename segRangeMap)
                              (.seq (.op (.copy 1 4))
                                (.seq (.op (.const 3 1))
                                  (.seq (.op (.bin .add 4 0 3))
                                    (.seq (.op (.store 1 4))
                                      (.seq (.op (.bin .add 1 1 3))
                                            (.op (.bin .add 2 2 3))))))))))))))))))))

theorem writeEDEndSegCode_isRandFree : writeEDEndSegCode.IsRandFree := by
  simp [writeEDEndSegCode, Code.IsRandFree, code_isRandFree_rename, writeIncRangeCode_isRandFree]

theorem writeEDEndSegCode_noWidth : ¬writeEDEndSegCode.ReadsWidth := by
  simp [writeEDEndSegCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, code_readsWidth_rename,
    writeIncRangeCode_noWidth]

theorem writeEDEndSegCode_exec {n w cur : ℕ} (hn : 0 < n) {x : Data 10}
    (hr0 : x.regs 0 = n) (hr1 : x.regs 1 = cur)
    (hfit : Fits w (cur + (encEDSegmentNat (edEndSeg n hn)).length + n + 4)) :
    ∃ y, ExecWithin w writeEDEndSegCode x y (n * (7 * n + 26) + 8) ∧
      y.regs 0 = n ∧
      y.regs 1 = cur + (encEDSegmentNat (edEndSeg n hn)).length ∧
      MemHolds y.mem cur (encEDSegmentNat (edEndSeg n hn)) ∧
      (∀ a, ¬(cur ≤ a ∧ a < cur + (encEDSegmentNat (edEndSeg n hn)).length) →
        y.mem a = x.mem a) := by
  have henc : encEDSegmentNat (edEndSeg n hn) =
      n :: ((List.finRange n).flatMap fun u ↦ (edVertexEnd n u).length :: edVertexEnd n u) :=
    encSeg_prefix_eq (sort_edEndSeg n hn)
  let pref : ℕ → List ℕ := fun k ↦
    n :: (((List.finRange n).take k).flatMap fun u ↦
      (edVertexEnd n u).length :: edVertexEnd n u)
  have hpref_le : ∀ k ≤ n, (pref k).length ≤ (encEDSegmentNat (edEndSeg n hn)).length := by
    intro k _
    have hsplit : encEDSegmentNat (edEndSeg n hn) =
        pref k ++ (((List.finRange n).drop k).flatMap fun u ↦
          (edVertexEnd n u).length :: edVertexEnd n u) := by
      rw [henc]
      conv_lhs => rw [← List.take_append_drop k (List.finRange n), List.flatMap_append]
      rfl
    rw [hsplit, List.length_append]; omega
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  have hfit_c1 : Fits w (cur + 1) := hfit.of_le (by omega)
  have hfit_n1 : Fits w (n + 1) := hfit.of_le (by omega)
  have hp0 : pref 0 = [n] := by simp [pref]
  have hpn : pref n = encEDSegmentNat (edEndSeg n hn) := by
    have htake : (List.finRange n).take n = List.finRange n := List.take_of_length_le (by simp)
    simp [henc, pref, htake]
  rw [show 7 * n + 26 = (7 * n + 24) + 2 by omega]
  unfold writeEDEndSegCode
  apply writeVertexSegLoop_exec pref hp0 hpn hr0 hr1 hfit1 hfit_c1
  · intro z hz hult
    obtain ⟨hz0, hz1, hzmem, hzfr⟩ := hz
    set u := z.regs 2
    have hulen : (edVertexEnd n ⟨u, hult⟩).length = n - u + 1 := by
      simp [edVertexEnd_eq]
    have hnext : pref (u + 1) = pref u ++ ((n - u + 1) :: edVertexEnd n ⟨u, hult⟩) := by
      have htake : (List.finRange n).take (u + 1) = (List.finRange n).take u ++ [⟨u, hult⟩] := by
        rw [List.take_succ_eq_append_getElem (by simp [hult])]; simp
      simp [pref, htake, List.flatMap_append, hulen]
    have hpk1 : (pref (u + 1)).length = (pref u).length + (n - u + 2) := by
      rw [hnext]; simp [hulen]
    have hpk1_le : (pref u).length + (n - u + 2) ≤ (encEDSegmentNat (edEndSeg n hn)).length := by
      rw [← hpk1]; exact hpref_le (u + 1) hult
    have hfnu : Fits w (n - u) := hfit.of_le (by omega)
    have hfnu1 : Fits w (n - u + 1) := hfit.of_le (by omega)
    have hfu1 : Fits w (u + 1) := hfit.of_le (by omega)
    have hfc1 : Fits w (cur + (pref u).length + 1) := hfit.of_le (by omega)
    wram_exec [hz0, hz1]
    apply WP.name; intro z1 hz1'
    have hz1_mem : z1.mem = Function.update z.mem (cur + (pref u).length) (n - u + 1) := by
      rw [hz1']; simp [Data.set_mem, Data.write_mem]; rfl
    obtain ⟨z2, hz2_exec, hz2_0, hz2_2, hz2_4', hz2_mem, hz2_mfr'⟩ :=
      segRangeCall_exec (w := w) (dst := cur + (pref u).length + 1) (startVal := u + 1)
        (cnt := n - u) (n := n) (u := u) (z1 := z1)
        (by rw [hz1']; wram_simp [hz0]) (by rw [hz1']; wram_simp; rfl)
        (by rw [hz1']; wram_simp) (by rw [hz1']; wram_simp; rfl) (by rw [hz1']; wram_simp; rfl)
        (hfit.of_le (by
          have := le_max_left (cur + (pref u).length + 1 + (n - u)) (u + 1 + (n - u))
          have := le_max_right (cur + (pref u).length + 1 + (n - u)) (u + 1 + (n - u))
          omega)) hfit1
    have hfc2 : Fits w (cur + (pref u).length + 1 + (n - u) + 1) := hfit.of_le (by omega)
    refine WP.of_execWithin hz2_exec ?_
    wram_exec [hz2_0, hz2_2, hz2_4']
    refine ⟨⟨by wram_simp [hz2_0], by wram_simp; rw [hpk1]; omega, ?_, ?_⟩, by wram_simp [hz2_2]⟩
    · rw [hnext, memHolds_append_iff]
      refine ⟨hzmem.of_eq_on fun a ha1 ha2 ↦ ?_, ?_⟩
      · simp only [Data.set_mem, Data.write_mem]
        rw [Function.update_of_ne (by omega), hz2_mfr' a (by omega), hz1_mem,
          Function.update_of_ne (by omega)]
      · have hcons : (n - u + 1) :: edVertexEnd n ⟨u, hult⟩ =
            ([n - u + 1] ++ List.range' (u + 1) (n - u)) ++ [n + 1] := by
          simp [edVertexEnd_eq, cliqueM_drop_eq_range']
        rw [hcons, memHolds_append_iff]
        refine ⟨?_, fun t ht ↦ ?_⟩
        · rw [memHolds_append_iff]
          refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_⟩
          · have ht0 : t = 0 := by simp at ht; omega
            subst ht0; simp only [Data.set_mem, Data.write_mem, Nat.add_zero]
            rw [Function.update_of_ne (by omega), hz2_mfr' _ (by omega), hz1_mem,
              Function.update_self]; rfl
          · simp only [List.length_range'] at ht
            simp only [Data.set_mem, Data.write_mem]
            have heq : cur + (pref u).length + [n - u + 1].length + t =
                cur + (pref u).length + 1 + t := by simp
            rw [heq, Function.update_of_ne (by omega)]
            exact hz2_mem t (by simpa using ht)
        · have ht0 : t = 0 := by simp at ht; omega
          subst ht0; simp only [Data.set_mem, Data.write_mem, Nat.add_zero]
          have heq : cur + (pref u).length + ([n - u + 1] ++ List.range' (u + 1) (n - u)).length =
              cur + (pref u).length + 1 + (n - u) := by simp; omega
          rw [heq, Function.update_self]; rfl
    · intro a ha
      rw [hpk1] at ha
      simp only [Data.set_mem, Data.write_mem]
      rw [Function.update_of_ne (by omega), hz2_mfr' a (by omega), hz1_mem,
        Function.update_of_ne (by omega)]
      exact hzfr a (by omega)

end Papers.arxiv_2607_08566
