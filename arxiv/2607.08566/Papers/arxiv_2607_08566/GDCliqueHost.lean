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

public import Papers.arxiv_2607_08566.CliquePatBuilders
public import Papers.arxiv_2607_08566.CliqueTextBuilders
import CslibFrontier.Computability.WordRAM.Call
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 4.2: Verified Word-RAM Host Subroutines for Theorem 11 (GD Indexing Lower Bound)

This module provides the deterministic `Code .standard 54` host routines and grouping combinators
used in the `$k$-clique` to GD-string indexing reduction (**Theorem 11**, `main.tex:384-401`):

* `gdGroupSize`, `gdGroupCount`: exact integer `q`-th root group size `g = max 1 ⌊n^{1/q}⌋` and
  number of vertex groups `⌈n / g⌉`, proved unique against `intRootCode_exec`.
* `gdGroupText_length_le`, `gdGroupText_size_le`: length `O(vLen * k)` and size
  `O(vLen * k * (n + 1)^3)` bounds for grouped neighborhood GD strings.
* `gdSetupPrefixCode`, `gdGroupPreCode`, `gdBodyPreCode`: verified `Code .standard 54` host
  subroutines computing layout parameters, building each group's GD text, and unpacking/checking
  each `(k - 2)`-tuple clique and its GD pattern.

## Main definitions

* `Papers.arxiv_2607_08566.gdGroupSize`, `Papers.arxiv_2607_08566.gdGroupCount`: group size
  and group count parameters for Theorem 11.
* `Papers.arxiv_2607_08566.gdSetupPrefixCode`, `Papers.arxiv_2607_08566.gdGroupPreCode`,
  `Papers.arxiv_2607_08566.gdBodyPreCode`: concrete host Word-RAM subroutines.

## Main results

* `Papers.arxiv_2607_08566.gdSetupPrefixCode_exec`,
  `Papers.arxiv_2607_08566.gdGroupPreCode_exec`,
  `Papers.arxiv_2607_08566.gdBodyPreCode_exec`: exact execution, memory framing, and step bounds.

## References

* Estéban Gabory, *Algorithms and Indexing Lower Bounds for Variable String Matching*,
  arXiv:2607.08566, Section 4.2.
-/

public section

namespace Papers.arxiv_2607_08566

open Cslib.WordRAM

/-! ### 1. Integer root group size, vertex-slice partition, and GD group bounds -/

/-- Exact integer `q`-th root group size `g = max 1 ⌊n^{1/q}⌋` (`1 ≤ q`). -/
@[expose] def gdGroupSize (n q : ℕ) : ℕ :=
  if hq : 1 ≤ q then
    if n = 0 then 1
    else Nat.find (show ∃ g, n < (g + 1) ^ q from
      ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by omega) _)⟩)
  else 1

/-- Number of vertex groups `⌈n / gdGroupSize n q⌉` (`0` when `n = 0`). -/
@[expose] def gdGroupCount (n q : ℕ) : ℕ :=
  (n + gdGroupSize n q - 1) / gdGroupSize n q

/-- Explicit ceiling-division formula for `gdGroupCount n q`. -/
theorem gdGroupCount_eq (n q : ℕ) :
    gdGroupCount n q = (n + gdGroupSize n q - 1) / gdGroupSize n q := rfl

theorem gdGroupSize_spec {n q : ℕ} (hq : 1 ≤ q) :
    1 ≤ gdGroupSize n q ∧ gdGroupSize n q ≤ max 1 n ∧
      (gdGroupSize n q) ^ q ≤ max 1 n ∧ n < (gdGroupSize n q + 1) ^ q := by
  unfold gdGroupSize
  simp only [hq, ↓reduceDIte]
  split_ifs with hn0
  · subst hn0
    refine ⟨le_rfl, le_rfl, by simp, ?_⟩
    exact lt_of_lt_of_le (by omega : 0 < 2) (Nat.le_self_pow (by omega) 2)
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn0
    have hex : ∃ g, n < (g + 1) ^ q :=
      ⟨n, lt_of_lt_of_le (Nat.lt_succ_self n) (Nat.le_self_pow (by omega) _)⟩
    set g := Nat.find hex
    have hlt : n < (g + 1) ^ q := Nat.find_spec hex
    have hg1 : 1 ≤ g := by
      by_contra h0
      have hg0 : g = 0 := by omega
      rw [hg0] at hlt; simp at hlt; omega
    have hpow : g ^ q ≤ n := by
      have hmin := Nat.find_min hex (show g - 1 < g by omega)
      have heq : g - 1 + 1 = g := by omega
      rw [heq] at hmin; omega
    have hgle : g ≤ n := le_trans (Nat.le_self_pow (by omega) g) hpow
    exact ⟨hg1, le_trans hgle (le_max_right 1 n), le_trans hpow (le_max_right 1 n), hlt⟩

theorem gdGroupSize_unique {n q g : ℕ} (hq : 1 ≤ q)
    (hg1 : 1 ≤ g) (hgpow : g ^ q ≤ max 1 n) (hglt : n < (g + 1) ^ q) :
    g = gdGroupSize n q := by
  obtain ⟨hs1, _, hspow, hslt⟩ := gdGroupSize_spec (n := n) hq
  by_cases hn0 : n = 0
  · subst hn0
    have h1 : g ≤ 1 := by
      have := Nat.le_self_pow (by omega : q ≠ 0) g; simp at hgpow; omega
    have h2 : gdGroupSize 0 q ≤ 1 := by
      have := Nat.le_self_pow (by omega : q ≠ 0) (gdGroupSize 0 q); simp at hspow; omega
    omega
  · have hmax : max 1 n = n := max_eq_right (by omega)
    rw [hmax] at hgpow hspow
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (g + 1) ^ q ≤ (gdGroupSize n q) ^ q := Nat.pow_le_pow_left hlt q
      omega
    · have : (gdGroupSize n q + 1) ^ q ≤ g ^ q := Nat.pow_le_pow_left hgt q
      omega

theorem gdGroupCount_zero (q : ℕ) : gdGroupCount 0 q = 0 := by
  unfold gdGroupCount
  have h1 : 1 ≤ gdGroupSize 0 q := by
    by_cases hq : 1 ≤ q
    · exact (gdGroupSize_spec hq).1
    · simp [gdGroupSize, hq]
  have hsub : 0 + gdGroupSize 0 q - 1 = gdGroupSize 0 q - 1 := by omega
  rw [hsub]
  exact Nat.div_eq_of_lt (by omega)

theorem gdGroupCount_mul_ge {n q : ℕ} (hq : 1 ≤ q) :
    n ≤ gdGroupCount n q * gdGroupSize n q := by
  have hg1 : 1 ≤ gdGroupSize n q := (gdGroupSize_spec hq).1
  unfold gdGroupCount
  have hdiv := Nat.div_add_mod (n + gdGroupSize n q - 1) (gdGroupSize n q)
  have hmod := Nat.mod_lt (n + gdGroupSize n q - 1) (by omega : 0 < gdGroupSize n q)
  rw [Nat.mul_comm] at hdiv
  omega

theorem gdGroupCount_start_lt {n q grp : ℕ} (hq : 1 ≤ q) (hgrp : grp < gdGroupCount n q) :
    grp * gdGroupSize n q < n := by
  have hg1 : 1 ≤ gdGroupSize n q := (gdGroupSize_spec hq).1
  by_contra hge
  have hle : n ≤ grp * gdGroupSize n q := by omega
  have hdiv : (n + gdGroupSize n q - 1) / gdGroupSize n q ≤ grp := by
    rw [Nat.div_le_iff_le_mul_add_pred (by omega)]
    have hmul : grp * gdGroupSize n q = gdGroupSize n q * grp := Nat.mul_comm _ _
    omega
  exact absurd hdiv (by unfold gdGroupCount at hgrp; omega)

theorem mem_vertexSlice_of_group {n q : ℕ} (hq : 1 ≤ q) (v : Fin n) :
    ∃ grp < gdGroupCount n q,
      v ∈ vertexSlice n (grp * gdGroupSize n q)
        (min (gdGroupSize n q) (n - grp * gdGroupSize n q)) := by
  set g := gdGroupSize n q
  have hg1 : 1 ≤ g := (gdGroupSize_spec hq).1
  set grp := v.val / g
  have hgrp_lt : grp < gdGroupCount n q := by
    have hmul : n ≤ gdGroupCount n q * g := gdGroupCount_mul_ge (n := n) hq
    by_contra hge
    have : gdGroupCount n q * g ≤ grp * g := Nat.mul_le_mul_right g (by omega)
    have hdiv : grp * g ≤ v.val := Nat.div_mul_le_self v.val g
    have hvlt : v.val < n := v.isLt
    omega
  refine ⟨grp, hgrp_lt, ?_⟩
  have hdiv := Nat.div_add_mod v.val g
  have hmod := Nat.mod_lt v.val (by omega : 0 < g)
  have hv_eq : v.val = grp * g + v.val % g := by rw [Nat.mul_comm]; exact hdiv.symm
  rw [vertexSlice_eq, List.mem_iff_getElem]
  refine ⟨v.val % g, ?_, ?_⟩
  · simp; omega
  · simp [List.getElem_take, List.getElem_drop, Fin.ext_iff]; omega

/-- Length bound for a grouped neighborhood GD string (`main.tex:391`). -/
theorem gdGroupText_length_le (G : GraphInput) {k vStart vLen : ℕ} (hk : 3 ≤ k) :
    (gdGroupText G k vStart vLen).length ≤ vLen * (k + 1) := by
  rw [gdGroupText_eq, gdConcatGroup_length]
  have hterm : ∀ T ∈ (vertexSlice G.dim vStart vLen).map
      (fun v ↦ gdCliqueText (neighborSubgraph G.toSimpleGraph v) (k - 1)),
      T.length + 1 ≤ k + 1 := by
    intro T hT
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hT
    have hle := (corollary_gd_reduction (by omega : 2 ≤ k - 1)
      (neighborSubgraph G.toSimpleGraph v)).1
    omega
  have hsum : (((vertexSlice G.dim vStart vLen).map
      fun v ↦ gdCliqueText (neighborSubgraph G.toSimpleGraph v) (k - 1)).map
      fun T ↦ T.length + 1).sum ≤
      ((vertexSlice G.dim vStart vLen).map
      fun v ↦ gdCliqueText (neighborSubgraph G.toSimpleGraph v) (k - 1)).length * (k + 1) := by
    have hgen : ∀ (ls : List (GDString ℕ)), (∀ T ∈ ls, T.length + 1 ≤ k + 1) →
        (ls.map fun T ↦ T.length + 1).sum ≤ ls.length * (k + 1) := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons T rest ih =>
        have h1 := hls T (by simp)
        have h2 := ih fun U hU ↦ hls U (List.mem_cons_of_mem _ hU)
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        nlinarith only [h1, h2]
    exact hgen _ hterm
  have hvs_len : (vertexSlice G.dim vStart vLen).length ≤ vLen := by
    simp [vertexSlice_eq]
  have hmul : (vertexSlice G.dim vStart vLen).length * (k + 1) ≤ vLen * (k + 1) :=
    Nat.mul_le_mul_right _ hvs_len
  rw [List.length_map] at hsum
  exact hsum.trans hmul

/-- Size bound for a grouped neighborhood GD string (`main.tex:391`). -/
theorem gdGroupText_size_le (G : GraphInput) {k vStart vLen : ℕ} (hk : 3 ≤ k) :
    (gdGroupText G k vStart vLen).size ≤ vLen * (4 * k * (G.dim + 1) ^ 3) := by
  rw [gdGroupText_eq, gdConcatGroup_size]
  have hterm : ∀ T ∈ (vertexSlice G.dim vStart vLen).map
      (fun v ↦ gdCliqueText (neighborSubgraph G.toSimpleGraph v) (k - 1)),
      T.size + 1 ≤ 4 * k * (G.dim + 1) ^ 3 := by
    intro T hT
    obtain ⟨v, _, rfl⟩ := List.mem_map.mp hT
    have hcor := (corollary_gd_reduction (by omega : 2 ≤ k - 1)
      (neighborSubgraph G.toSimpleGraph v)).2.1
    have h1 : 2 * G.dim ^ 2 + (k - 1 - 1) * G.dim ^ 2 * (G.dim + 3) + 1 + 1 ≤
        4 * k * (G.dim + 1) ^ 3 := by
      have hcube : (G.dim + 1) ^ 3 = G.dim ^ 3 + 3 * G.dim ^ 2 + 3 * G.dim + 1 := by ring
      have hk1 : k - 1 - 1 ≤ k := by omega
      have hsub : (k - 1 - 1) * (G.dim ^ 2 * (G.dim + 3)) ≤ k * (G.dim ^ 2 * (G.dim + 3)) :=
        Nat.mul_le_mul_right _ hk1
      have hpoly : G.dim ^ 2 * (G.dim + 3) = G.dim ^ 3 + 3 * G.dim ^ 2 := by ring
      have hnn1 : 0 ≤ G.dim := Nat.zero_le _
      have hnn2 : 0 ≤ G.dim ^ 2 := Nat.zero_le _
      have hnn3 : 0 ≤ G.dim ^ 3 := Nat.zero_le _
      rw [hcube]
      nlinarith only [hk, hsub, hpoly, hnn1, hnn2, hnn3]
    omega
  have hsum : (((vertexSlice G.dim vStart vLen).map
      fun v ↦ gdCliqueText (neighborSubgraph G.toSimpleGraph v) (k - 1)).map
      fun T ↦ T.size + 1).sum ≤
      ((vertexSlice G.dim vStart vLen).map
      fun v ↦ gdCliqueText (neighborSubgraph G.toSimpleGraph v) (k - 1)).length *
        (4 * k * (G.dim + 1) ^ 3) := by
    have hgen : ∀ (ls : List (GDString ℕ)),
        (∀ T ∈ ls, T.size + 1 ≤ 4 * k * (G.dim + 1) ^ 3) →
        (ls.map fun T ↦ T.size + 1).sum ≤ ls.length * (4 * k * (G.dim + 1) ^ 3) := by
      intro ls hls
      induction ls with
      | nil => simp
      | cons T rest ih =>
        have h1 := hls T (by simp)
        have h2 := ih fun U hU ↦ hls U (List.mem_cons_of_mem _ hU)
        simp only [List.map_cons, List.sum_cons, List.length_cons]
        nlinarith only [h1, h2]
    exact hgen _ hterm
  have hvs_len : (vertexSlice G.dim vStart vLen).length ≤ vLen := by simp [vertexSlice_eq]
  have hmul := Nat.mul_le_mul_right (4 * k * (G.dim + 1) ^ 3) hvs_len
  rw [List.length_map] at hsum
  exact hsum.trans hmul

/-! ### 2. Concrete host subroutines (`Code .standard 54`) -/

private def gdHostPowMap : Fin 5 → Fin 54 := fun i ↦ ⟨i.val + 20, by omega⟩
private def gdHostRootMap : Fin 10 → Fin 54 := fun i ↦ ⟨i.val + 20, by omega⟩
private def gdHostUnpackMap : Fin 8 → Fin 54 := fun i ↦ ⟨i.val + 20, by omega⟩
private def gdHostCheckMap : Fin 10 → Fin 54 := fun i ↦ ⟨i.val + 20, by omega⟩
private def gdHostPatMap : Fin 17 → Fin 54 := fun i ↦ ⟨i.val + 20, by omega⟩
private def gdHostGrpTextMap : Fin 34 → Fin 54 := fun i ↦ ⟨i.val + 20, by omega⟩

private theorem gdHostPowMap_inj : Function.Injective gdHostPowMap := fun _ _ h ↦
  Fin.ext (by simpa [gdHostPowMap] using congrArg Fin.val h)

private theorem gdHostRootMap_inj : Function.Injective gdHostRootMap := fun _ _ h ↦
  Fin.ext (by simpa [gdHostRootMap] using congrArg Fin.val h)

private theorem gdHostUnpackMap_inj : Function.Injective gdHostUnpackMap := fun _ _ h ↦
  Fin.ext (by simpa [gdHostUnpackMap] using congrArg Fin.val h)

private theorem gdHostCheckMap_inj : Function.Injective gdHostCheckMap := fun _ _ h ↦
  Fin.ext (by simpa [gdHostCheckMap] using congrArg Fin.val h)

private theorem gdHostPatMap_inj : Function.Injective gdHostPatMap := fun _ _ h ↦
  Fin.ext (by simpa [gdHostPatMap] using congrArg Fin.val h)

private theorem gdHostGrpTextMap_inj : Function.Injective gdHostGrpTextMap := fun _ _ h ↦
  Fin.ext (by simpa [gdHostGrpTextMap] using congrArg Fin.val h)

/-- Concrete host setup routine (`Code .standard 54`): reads `n = mem[inBase]`, lays out disjoint
buffers `tupleBase`, `patBase`, `outBase`, `textBase`, computes `r1 = spaceCoeff*(n+1)^spaceExp`,
`r10 = n^(k - 2)`, `r16 = gdGroupSize n q`, `r17 = gdGroupCount n q`, `r12 = 0`, `r18 = 0`,
`r13 = k - 2`, without modifying memory. -/
def gdSetupPrefixCode (k q spaceCoeff spaceExp : ℕ) : Code .standard 54 :=
  .seq (.op (.copy 8 0))
  (.seq (.op (.load 3 8))
  (.seq (.op (.const 13 (k - 2)))
  (.seq (.op (.bin .add 4 2 13))
  (.seq (.op (.const 19 (k - 1)))
  (.seq (.op (.bin .mul 19 19 3))
  (.seq (.op (.const 20 (3 * (k - 2) + 1)))
  (.seq (.op (.bin .add 19 19 20))
  (.seq (.op (.bin .add 5 4 19))
  (.seq (.op (.const 19 1))
  (.seq (.op (.bin .add 6 5 19))
  (.seq (.op (.bin .add 20 3 19))
  (.seq (.op (.const 21 spaceExp))
  (.seq (powCode.rename gdHostPowMap)
  (.seq (.op (.const 19 spaceCoeff))
  (.seq (.op (.bin .mul 1 19 22))
  (.seq (.op (.copy 20 3))
  (.seq (.op (.copy 21 13))
  (.seq (powCode.rename gdHostPowMap)
  (.seq (.op (.copy 10 22))
  (.seq (.op (.copy 20 3))
  (.seq (.op (.const 21 q))
  (.seq (intRootCode.rename gdHostRootMap)
  (.seq (.op (.copy 16 22))
  (.seq (.op (.bin .add 19 3 16))
  (.seq (.op (.const 20 1))
  (.seq (.op (.bin .sub 19 19 20))
  (.seq (.op (.bin .div 17 19 16))
  (.seq (.op (.const 12 0))
        (.op (.const 18 0))))))))))))))))))))))))))))))

theorem gdSetupPrefixCode_isRandFree (k q sc se : ℕ) :
    (gdSetupPrefixCode k q sc se).IsRandFree := by
  simp [gdSetupPrefixCode, Code.IsRandFree, code_isRandFree_rename, powCode_isRandFree,
    intRootCode_isRandFree]

theorem gdSetupPrefixCode_noWidth (k q sc se : ℕ) :
    ¬(gdSetupPrefixCode k q sc se).ReadsWidth := by
  simp [gdSetupPrefixCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, code_readsWidth_rename,
    powCode_noWidth, intRootCode_noWidth]

/-- Concrete host per-group builder (`Code .standard 54`): computes `vStart = grp * g`,
`vLen = min g (n - vStart)`, builds `encGDStringNat (gdGroupText G k vStart vLen)` at `textBase`,
sets `r14 = textLen`, `r7 = textBase + textLen`, `r9 = idxBase + idxSpaceCap`, `r11 = 0`. -/
def gdGroupPreCode (k : ℕ) : Code .standard 54 :=
  .seq (.op (.bin .mul 22 18 16))
  (.seq (.op (.bin .sub 19 3 22))
  (.seq (.branch (.lt 16 19) (.op (.copy 23 16)) (.op (.copy 23 19)))
  (.seq (.op (.copy 20 8))
  (.seq (.op (.copy 21 6))
  (.seq ((writeGDGroupTextCode k).rename gdHostGrpTextMap)
  (.seq (.op (.copy 14 24))
  (.seq (.op (.bin .add 7 6 14))
  (.seq (.op (.bin .add 9 7 1))
        (.op (.const 11 0))))))))))

theorem gdGroupPreCode_isRandFree (k : ℕ) : (gdGroupPreCode k).IsRandFree := by
  simp [gdGroupPreCode, Code.IsRandFree, code_isRandFree_rename, writeGDGroupTextCode_isRandFree]

theorem gdGroupPreCode_noWidth (k : ℕ) : ¬(gdGroupPreCode k).ReadsWidth := by
  simp [gdGroupPreCode, Code.ReadsWidth, Op.ReadsWidth, Op.bin, code_readsWidth_rename,
    writeGDGroupTextCode_noWidth]

/-- Concrete host per-tuple prefix (`Code .standard 54`): unpacks `iter` into `workBase`, checks
whether it forms a `(k - 2)`-clique (`r14 ∈ {0, 1}`), and if `r14 = 1`, builds
`encWordNat (gdCliquePattern n S)` at `patBase` with encoded length in `r15`. -/
def gdBodyPreCode : Code .standard 54 :=
  .seq (.op (.copy 20 11))
  (.seq (.op (.copy 21 3))
  (.seq (.op (.copy 22 2))
  (.seq (.op (.copy 23 13))
  (.seq (unpackTupleCode.rename gdHostUnpackMap)
  (.seq (.op (.copy 20 8))
  (.seq (.op (.copy 21 3))
  (.seq (.op (.copy 22 2))
  (.seq (.op (.copy 23 13))
  (.seq (checkTupleCliqueCode.rename gdHostCheckMap)
  (.seq (.op (.copy 14 24))
  (.seq (.op (.const 15 1))
  (.branch (.eq 14 15)
    (.seq (.op (.copy 20 3))
    (.seq (.op (.copy 21 2))
    (.seq (.op (.copy 22 13))
    (.seq (.op (.copy 23 4))
    (.seq (writeGDPatCode.rename gdHostPatMap)
          (.op (.copy 15 24)))))))
    (.op (.copy 15 15))))))))))))))

theorem gdBodyPreCode_isRandFree : gdBodyPreCode.IsRandFree := by
  simp [gdBodyPreCode, Code.IsRandFree, code_isRandFree_rename, unpackTupleCode_isRandFree,
    checkTupleCliqueCode_isRandFree, writeGDPatCode_isRandFree]

theorem gdBodyPreCode_noWidth : ¬gdBodyPreCode.ReadsWidth := by
  simp [gdBodyPreCode, Code.ReadsWidth, Op.ReadsWidth, code_readsWidth_rename,
    unpackTupleCode_noWidth, checkTupleCliqueCode_noWidth, writeGDPatCode_noWidth]

/-! ### 3. Verified execution theorems for the three host subroutines -/

theorem gdSetupPrefixCode_exec (G : GraphInput) {k q spaceCoeff spaceExp w inBase workBase : ℕ}
    (hk : 3 ≤ k) (hq : 1 ≤ q) (hsc : 1 ≤ spaceCoeff) {x : Data 54}
    (hr0 : x.regs 0 = inBase) (hr2 : x.regs 2 = workBase)
    (hG : MemHolds x.mem inBase G.enc)
    (hfit : Fits w (workBase + (k - 2) + ((k - 1) * G.dim + 3 * (k - 2) + 1) + 1 +
      spaceCoeff * (G.dim + 1) ^ spaceExp + G.dim ^ (k - 2) + (G.dim + 2) ^ q +
      2 * G.dim + 4 * k + q + spaceCoeff + spaceExp + 20)) :
    let patSpace := (k - 1) * G.dim + 3 * (k - 2) + 1
    ∃ y, ExecWithin w (gdSetupPrefixCode k q spaceCoeff spaceExp) x y
        (4 * spaceExp + 4 * k + (G.dim + 1) * (q * 4 + 16) + 80) ∧
      y.regs 1 = spaceCoeff * (G.dim + 1) ^ spaceExp ∧
      y.regs 2 = workBase ∧ y.regs 3 = G.dim ∧ y.regs 4 = workBase + (k - 2) ∧
      y.regs 5 = workBase + (k - 2) + patSpace ∧ y.regs 6 = workBase + (k - 2) + patSpace + 1 ∧
      y.regs 8 = inBase ∧ y.regs 10 = G.dim ^ (k - 2) ∧ y.regs 12 = 0 ∧
      y.regs 13 = k - 2 ∧ y.regs 16 = gdGroupSize G.dim q ∧
      y.regs 17 = gdGroupCount G.dim q ∧ y.regs 18 = 0 ∧ y.mem = x.mem := by
  set n := G.dim
  set patSpace := (k - 1) * n + 3 * (k - 2) + 1
  set patBase := workBase + (k - 2)
  set outBase := patBase + patSpace
  set textBase := outBase + 1
  set cap := spaceCoeff * (n + 1) ^ spaceExp
  have hm0 : x.mem inBase = n := by
    have h0 := hG 0 (by rw [GraphInput.enc_length]; omega)
    rw [Nat.add_zero, GraphInput.enc_getElem_zero] at h0; exact h0
  have hfit0 : Fits w 0 := fits_zero w
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  have hfit_r : Fits w (k - 2) := hfit.of_le (by omega)
  have hfit_k1 : Fits w (k - 1) := hfit.of_le (by omega)
  have hfit_3r1 : Fits w (3 * (k - 2) + 1) := hfit.of_le (by omega)
  have hfit_k1n : Fits w ((k - 1) * n) := hfit.of_le (by omega)
  have hfit_ps : Fits w patSpace := hfit.of_le (by omega)
  have hfit_pb : Fits w patBase := hfit.of_le (by omega)
  have hfit_ob : Fits w outBase := hfit.of_le (by omega)
  have hfit_tb : Fits w textBase := hfit.of_le (by omega)
  have hfit_n1 : Fits w (n + 1) := hfit.of_le (by omega)
  have hfit_se : Fits w spaceExp := hfit.of_le (by omega)
  have hfit_sc : Fits w spaceCoeff := hfit.of_le (by omega)
  have hfit_cap : Fits w cap := hfit.of_le (by omega)
  have hfit_q : Fits w q := hfit.of_le (by omega)
  apply WP.exists_execWithin
  unfold gdSetupPrefixCode
  wram_exec [hr0, hr2, hm0]
  apply WP.name; intro x1 hx1
  have hfit_pow1 : Fits w (max ((n + 1) ^ spaceExp) spaceExp + 1) := by
    have hpow_le : (n + 1) ^ spaceExp ≤ cap := by
      simpa [cap] using Nat.mul_le_mul_right ((n + 1) ^ spaceExp) hsc
    have := le_max_left ((n + 1) ^ spaceExp) spaceExp
    have := le_max_right ((n + 1) ^ spaceExp) spaceExp
    exact hfit.of_le (by omega)
  obtain ⟨x2, hx2_exec, hx2_post, hx2_fr⟩ :=
    ExecWithin.rename_post gdHostPowMap_inj
      (powCode_exec (w := w) (base := n + 1) (exp := spaceExp) (x := x1.comap gdHostPowMap)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1]; wram_simp) hfit_pow1)
  obtain ⟨_, _, hx2_22, hx2_mem⟩ := hx2_post
  have hx2_r : ∀ i : Fin 54, i.val < 20 → x2.regs i = x1.regs i := fun i hi ↦
    hx2_fr i (offsetMap_ne (by omega) hi)
  have hx2_2 : x2.regs 2 = workBase := by rw [hx2_r 2 (by decide), hx1]; wram_simp [hr2]
  have hx2_3 : x2.regs 3 = n := by rw [hx2_r 3 (by decide), hx1]; wram_simp
  have hx2_4 : x2.regs 4 = patBase := by rw [hx2_r 4 (by decide), hx1]; wram_simp; rfl
  have hx2_5 : x2.regs 5 = outBase := by rw [hx2_r 5 (by decide), hx1]; wram_simp; omega
  have hx2_6 : x2.regs 6 = textBase := by rw [hx2_r 6 (by decide), hx1]; wram_simp; omega
  have hx2_8 : x2.regs 8 = inBase := by rw [hx2_r 8 (by decide), hx1]; wram_simp
  have hx2_13 : x2.regs 13 = k - 2 := by rw [hx2_r 13 (by decide), hx1]; wram_simp
  have hx2_22' : x2.regs 22 = (n + 1) ^ spaceExp := by simpa [gdHostPowMap] using hx2_22
  have hx2_mem' : x2.mem = x.mem := by
    have hm1 : x1.mem = x.mem := by rw [hx1]; rfl
    have hm2 : x2.mem = x1.mem := by simpa [Data.comap_mem] using hx2_mem
    rw [hm2, hm1]
  refine WP.of_execWithin hx2_exec ?_
  wram_exec [hx2_2, hx2_3, hx2_4, hx2_5, hx2_6, hx2_8, hx2_13, hx2_22']
  apply WP.name; intro x3 hx3
  have hfit_pow2 : Fits w (max (n ^ (k - 2)) (k - 2) + 1) := by
    have := le_max_left (n ^ (k - 2)) (k - 2)
    have := le_max_right (n ^ (k - 2)) (k - 2)
    exact hfit.of_le (by omega)
  obtain ⟨x4, hx4_exec, hx4_post, hx4_fr⟩ :=
    ExecWithin.rename_post gdHostPowMap_inj
      (powCode_exec (w := w) (base := n) (exp := k - 2) (x := x3.comap gdHostPowMap)
        (by rw [Data.comap_regs, hx3]; wram_simp)
        (by rw [Data.comap_regs, hx3]; wram_simp) hfit_pow2)
  obtain ⟨_, _, hx4_22, hx4_mem⟩ := hx4_post
  have hx4_r : ∀ i : Fin 54, i.val < 20 → x4.regs i = x3.regs i := fun i hi ↦
    hx4_fr i (offsetMap_ne (by omega) hi)
  have hx4_1 : x4.regs 1 = cap := by rw [hx4_r 1 (by decide), hx3]; wram_simp; rfl
  have hx4_2 : x4.regs 2 = workBase := by rw [hx4_r 2 (by decide), hx3]; wram_simp [hx2_2]
  have hx4_3 : x4.regs 3 = n := by rw [hx4_r 3 (by decide), hx3]; wram_simp [hx2_3]
  have hx4_4 : x4.regs 4 = patBase := by rw [hx4_r 4 (by decide), hx3]; wram_simp [hx2_4]
  have hx4_5 : x4.regs 5 = outBase := by rw [hx4_r 5 (by decide), hx3]; wram_simp [hx2_5]
  have hx4_6 : x4.regs 6 = textBase := by rw [hx4_r 6 (by decide), hx3]; wram_simp [hx2_6]
  have hx4_8 : x4.regs 8 = inBase := by rw [hx4_r 8 (by decide), hx3]; wram_simp [hx2_8]
  have hx4_13 : x4.regs 13 = k - 2 := by rw [hx4_r 13 (by decide), hx3]; wram_simp [hx2_13]
  have hx4_22' : x4.regs 22 = n ^ (k - 2) := by simpa [gdHostPowMap] using hx4_22
  have hx4_mem' : x4.mem = x.mem := by
    have hm3 : x3.mem = x2.mem := by rw [hx3]; rfl
    have hm4 : x4.mem = x3.mem := by simpa [Data.comap_mem] using hx4_mem
    rw [hm4, hm3, hx2_mem']
  refine WP.of_execWithin hx4_exec ?_
  wram_exec [hx4_1, hx4_2, hx4_3, hx4_4, hx4_5, hx4_6, hx4_8, hx4_13, hx4_22']
  apply WP.name; intro x5 hx5
  have hfit_rt : Fits w (max ((n + 2) ^ q) (max n q) + 2) := by
    have := le_max_left ((n + 2) ^ q) (max n q)
    have := le_max_right ((n + 2) ^ q) (max n q)
    have := le_max_left n q
    have := le_max_right n q
    exact hfit.of_le (by omega)
  obtain ⟨x6, hx6_exec, hx6_post, hx6_fr⟩ :=
    ExecWithin.rename_post gdHostRootMap_inj
      (intRootCode_exec hq (w := w) (n := n) (x := x5.comap gdHostRootMap)
        (by rw [Data.comap_regs, hx5]; wram_simp)
        (by rw [Data.comap_regs, hx5]; wram_simp) hfit_rt)
  obtain ⟨_, _, hg1, hgle, hgpow, hglt, hx6_mem⟩ := hx6_post
  have hx6_22' : x6.regs 22 = gdGroupSize n q := by
    have h := gdGroupSize_unique hq hg1 hgpow hglt
    simpa [gdHostRootMap] using h
  have hx6_r : ∀ i : Fin 54, i.val < 20 → x6.regs i = x5.regs i := fun i hi ↦
    hx6_fr i (offsetMap_ne (by omega) hi)
  have hx6_1 : x6.regs 1 = cap := by rw [hx6_r 1 (by decide), hx5]; wram_simp [hx4_1]
  have hx6_2 : x6.regs 2 = workBase := by rw [hx6_r 2 (by decide), hx5]; wram_simp [hx4_2]
  have hx6_3 : x6.regs 3 = n := by rw [hx6_r 3 (by decide), hx5]; wram_simp [hx4_3]
  have hx6_4 : x6.regs 4 = patBase := by rw [hx6_r 4 (by decide), hx5]; wram_simp [hx4_4]
  have hx6_5 : x6.regs 5 = outBase := by rw [hx6_r 5 (by decide), hx5]; wram_simp [hx4_5]
  have hx6_6 : x6.regs 6 = textBase := by rw [hx6_r 6 (by decide), hx5]; wram_simp [hx4_6]
  have hx6_8 : x6.regs 8 = inBase := by rw [hx6_r 8 (by decide), hx5]; wram_simp [hx4_8]
  have hx6_10 : x6.regs 10 = n ^ (k - 2) := by rw [hx6_r 10 (by decide), hx5]; wram_simp
  have hx6_13 : x6.regs 13 = k - 2 := by rw [hx6_r 13 (by decide), hx5]; wram_simp [hx4_13]
  have hx6_mem' : x6.mem = x.mem := by
    have hm5 : x5.mem = x4.mem := by rw [hx5]; rfl
    have hm6 : x6.mem = x5.mem := by simpa [Data.comap_mem] using hx6_mem
    rw [hm6, hm5, hx4_mem']
  have hgs_le : gdGroupSize n q ≤ n + 1 := by
    have := (gdGroupSize_spec (n := n) hq).2.1
    have := le_max_left 1 n; have := le_max_right 1 n; omega
  have hfit_ng : Fits w (n + gdGroupSize n q) := hfit.of_le (by omega)
  have hfit_ng1 : Fits w (n + gdGroupSize n q - 1) := hfit.of_le (by omega)
  have hfit_gc : Fits w ((n + gdGroupSize n q - 1) / gdGroupSize n q) :=
    hfit.of_le (le_trans (Nat.div_le_self _ _) (by omega))
  refine WP.of_execWithin hx6_exec ?_
  wram_exec [hx6_1, hx6_2, hx6_3, hx6_4, hx6_5, hx6_6, hx6_8, hx6_10, hx6_13, hx6_22']
  refine ⟨by wram_simp [hx6_1], by wram_simp [hx6_2], by wram_simp [hx6_3], by wram_simp [hx6_4],
    by wram_simp [hx6_5]; rfl, by wram_simp [hx6_6]; rfl, by wram_simp [hx6_8],
    by wram_simp [hx6_10], by wram_simp, by wram_simp [hx6_13], by wram_simp [hx6_22'],
    by wram_simp; rfl, by wram_simp, by simpa [Data.set_mem] using hx6_mem'⟩

theorem gdGroupPreCode_exec (G : GraphInput)
    {k q w inBase workBase patBase outBase textBase idxSpaceCap total found grp : ℕ}
    (hk : 3 ≤ k) (hq : 1 ≤ q) (hgrp : grp < gdGroupCount G.dim q) {x : Data 54}
    (hr1 : x.regs 1 = idxSpaceCap) (hr2 : x.regs 2 = workBase) (hr3 : x.regs 3 = G.dim)
    (hr4 : x.regs 4 = patBase) (hr5 : x.regs 5 = outBase) (hr6 : x.regs 6 = textBase)
    (hr8 : x.regs 8 = inBase) (hr10 : x.regs 10 = total) (hr12 : x.regs 12 = found)
    (hr13 : x.regs 13 = k - 2) (hr16 : x.regs 16 = gdGroupSize G.dim q)
    (hr17 : x.regs 17 = gdGroupCount G.dim q) (hr18 : x.regs 18 = grp)
    (hG : MemHolds x.mem inBase G.enc) (hin : inBase + G.enc.length ≤ textBase)
    (hfit : Fits w (textBase +
      (encGDStringNat (gdGroupText G k (grp * gdGroupSize G.dim q)
        (min (gdGroupSize G.dim q) (G.dim - grp * gdGroupSize G.dim q)))).length +
      idxSpaceCap + 2 * G.dim + k + 20)) :
    let vStart := grp * gdGroupSize G.dim q
    let vLen := min (gdGroupSize G.dim q) (G.dim - vStart)
    let T := gdGroupText G k vStart vLen
    let textLen := (encGDStringNat T).length
    ∃ y, ExecWithin w (gdGroupPreCode k) x y
        (vLen * (16 * (k + 1) * (G.dim + 1) ^ 3 + 90 * (k + 1) * (G.dim + 1) ^ 2 +
          60 * (k + 1) + 80) + 40) ∧
      y.regs 1 = idxSpaceCap ∧ y.regs 2 = workBase ∧ y.regs 3 = G.dim ∧
      y.regs 4 = patBase ∧ y.regs 5 = outBase ∧ y.regs 6 = textBase ∧
      y.regs 7 = textBase + textLen ∧ y.regs 8 = inBase ∧
      y.regs 9 = textBase + textLen + idxSpaceCap ∧ y.regs 10 = total ∧
      y.regs 11 = 0 ∧ y.regs 12 = found ∧ y.regs 13 = k - 2 ∧ y.regs 14 = textLen ∧
      y.regs 16 = gdGroupSize G.dim q ∧ y.regs 17 = gdGroupCount G.dim q ∧
      y.regs 18 = grp ∧ MemHolds y.mem textBase (encGDStringNat T) ∧
      (∀ a, ¬(textBase ≤ a ∧ a < textBase + textLen) → y.mem a = x.mem a) := by
  set g := gdGroupSize G.dim q
  set vStart := grp * g
  set vLen := min g (G.dim - vStart)
  set T := gdGroupText G k vStart vLen
  set textLen := (encGDStringNat T).length
  have hvlt : vStart < G.dim := gdGroupCount_start_lt hq hgrp
  have hslice : vStart + vLen ≤ G.dim := by dsimp only [vLen]; omega
  have hfit0 : Fits w 0 := fits_zero w
  have hfit_vs : Fits w vStart := hfit.of_le (by omega)
  have hfit_rem : Fits w (G.dim - vStart) := hfit.of_le (by omega)
  have hfit_ib : Fits w (textBase + textLen) := hfit.of_le (by omega)
  have hfit_qw : Fits w (textBase + textLen + idxSpaceCap) := hfit.of_le (by omega)
  have hdisj : MemDisjoint inBase G.enc.length textBase textLen := Or.inl (by omega)
  have hfit_txt : Fits w (max (inBase + G.enc.length) (textBase + textLen) + G.dim + k + 12) := by
    have := le_max_left (inBase + G.enc.length) (textBase + textLen)
    have := le_max_right (inBase + G.enc.length) (textBase + textLen)
    exact hfit.of_le (by omega)
  -- Execute the first 5 host ops + branch (`min g (n - vStart)`)
  apply WP.exists_execWithin
  unfold gdGroupPreCode
  wram_exec [hr1, hr2, hr3, hr4, hr5, hr6, hr8, hr10, hr12, hr13, hr16, hr17, hr18]
  · -- `g < n - vStart`: `vLen = g`
    have hmin : vLen = g := Nat.min_eq_left (by omega)
    apply WP.name; intro x1 hx1
    obtain ⟨x2, hx2_exec, hx2_post, hx2_fr⟩ :=
      ExecWithin.rename_post gdHostGrpTextMap_inj
        (writeGDGroupTextCode_exec G hk hslice (w := w) (inBase := inBase) (dstBase := textBase)
          (vStart := vStart) (vLen := vLen) (x := x1.comap gdHostGrpTextMap)
          (by rw [Data.comap_regs, hx1]; wram_simp)
          (by rw [Data.comap_regs, hx1]; wram_simp)
          (by rw [Data.comap_regs, hx1]; wram_simp; rfl)
          (by rw [Data.comap_regs, hx1]; wram_simp [hmin])
          (by simpa [Data.comap_mem, hx1] using hG) hdisj hfit_txt)
    obtain ⟨hx2_24, hx2_mem, hx2_mfr⟩ := hx2_post
    have hx2_r : ∀ i : Fin 54, i.val < 20 → x2.regs i = x1.regs i := fun i hi ↦
      hx2_fr i (offsetMap_ne (by omega) hi)
    have hx2_1 : x2.regs 1 = idxSpaceCap := by rw [hx2_r 1 (by decide), hx1]; wram_simp [hr1]
    have hx2_2 : x2.regs 2 = workBase := by rw [hx2_r 2 (by decide), hx1]; wram_simp [hr2]
    have hx2_3 : x2.regs 3 = G.dim := by rw [hx2_r 3 (by decide), hx1]; wram_simp [hr3]
    have hx2_4 : x2.regs 4 = patBase := by rw [hx2_r 4 (by decide), hx1]; wram_simp [hr4]
    have hx2_5 : x2.regs 5 = outBase := by rw [hx2_r 5 (by decide), hx1]; wram_simp [hr5]
    have hx2_6 : x2.regs 6 = textBase := by rw [hx2_r 6 (by decide), hx1]; wram_simp [hr6]
    have hx2_8 : x2.regs 8 = inBase := by rw [hx2_r 8 (by decide), hx1]; wram_simp [hr8]
    have hx2_10 : x2.regs 10 = total := by rw [hx2_r 10 (by decide), hx1]; wram_simp [hr10]
    have hx2_12 : x2.regs 12 = found := by rw [hx2_r 12 (by decide), hx1]; wram_simp [hr12]
    have hx2_13 : x2.regs 13 = k - 2 := by rw [hx2_r 13 (by decide), hx1]; wram_simp [hr13]
    have hx2_16 : x2.regs 16 = g := by rw [hx2_r 16 (by decide), hx1]; wram_simp [hr16]
    have hx2_17 : x2.regs 17 = gdGroupCount G.dim q := by
      rw [hx2_r 17 (by decide), hx1]; wram_simp [hr17]
    have hx2_18 : x2.regs 18 = grp := by rw [hx2_r 18 (by decide), hx1]; wram_simp [hr18]
    have hx2_24' : x2.regs 24 = textLen := by simpa [gdHostGrpTextMap, textLen, T] using hx2_24
    refine WP.of_execWithin hx2_exec ?_
    wram_exec [hx2_1, hx2_2, hx2_3, hx2_4, hx2_5, hx2_6, hx2_8, hx2_10, hx2_12, hx2_13, hx2_16,
      hx2_17, hx2_18, hx2_24']
    refine ⟨by dsimp only [vLen]; omega, by wram_simp [hx2_1], by wram_simp [hx2_2],
      by wram_simp [hx2_3], by wram_simp [hx2_4], by wram_simp [hx2_5], by wram_simp [hx2_6],
      by wram_simp [hx2_6, hx2_24']; rfl, by wram_simp [hx2_8],
      by wram_simp [hx2_1, hx2_6, hx2_24']; rfl, by wram_simp [hx2_10],
      by wram_simp, by wram_simp [hx2_12], by wram_simp [hx2_13], by wram_simp [hx2_24']; rfl,
      by wram_simp [hx2_16], by wram_simp [hx2_17], by wram_simp [hx2_18],
      by simpa [Data.set_mem, Data.comap_mem, T] using hx2_mem,
      fun a ha ↦ by
        have hm1 : x1.mem = x.mem := by rw [hx1]; rfl
        simpa [Data.set_mem, Data.comap_mem, hm1, textLen, T] using
          hx2_mfr a (by simpa [textLen, T] using ha)⟩
  · -- `n - vStart ≤ g`: `vLen = n - vStart`
    have hmin : vLen = G.dim - vStart := Nat.min_eq_right (by omega)
    apply WP.name; intro x1 hx1
    obtain ⟨x2, hx2_exec, hx2_post, hx2_fr⟩ :=
      ExecWithin.rename_post gdHostGrpTextMap_inj
        (writeGDGroupTextCode_exec G hk hslice (w := w) (inBase := inBase) (dstBase := textBase)
          (vStart := vStart) (vLen := vLen) (x := x1.comap gdHostGrpTextMap)
          (by rw [Data.comap_regs, hx1]; wram_simp)
          (by rw [Data.comap_regs, hx1]; wram_simp)
          (by rw [Data.comap_regs, hx1]; wram_simp; rfl)
          (by rw [Data.comap_regs, hx1]; wram_simp [hmin]; rfl)
          (by simpa [Data.comap_mem, hx1] using hG) hdisj hfit_txt)
    obtain ⟨hx2_24, hx2_mem, hx2_mfr⟩ := hx2_post
    have hx2_r : ∀ i : Fin 54, i.val < 20 → x2.regs i = x1.regs i := fun i hi ↦
      hx2_fr i (offsetMap_ne (by omega) hi)
    have hx2_1 : x2.regs 1 = idxSpaceCap := by rw [hx2_r 1 (by decide), hx1]; wram_simp [hr1]
    have hx2_2 : x2.regs 2 = workBase := by rw [hx2_r 2 (by decide), hx1]; wram_simp [hr2]
    have hx2_3 : x2.regs 3 = G.dim := by rw [hx2_r 3 (by decide), hx1]; wram_simp [hr3]
    have hx2_4 : x2.regs 4 = patBase := by rw [hx2_r 4 (by decide), hx1]; wram_simp [hr4]
    have hx2_5 : x2.regs 5 = outBase := by rw [hx2_r 5 (by decide), hx1]; wram_simp [hr5]
    have hx2_6 : x2.regs 6 = textBase := by rw [hx2_r 6 (by decide), hx1]; wram_simp [hr6]
    have hx2_8 : x2.regs 8 = inBase := by rw [hx2_r 8 (by decide), hx1]; wram_simp [hr8]
    have hx2_10 : x2.regs 10 = total := by rw [hx2_r 10 (by decide), hx1]; wram_simp [hr10]
    have hx2_12 : x2.regs 12 = found := by rw [hx2_r 12 (by decide), hx1]; wram_simp [hr12]
    have hx2_13 : x2.regs 13 = k - 2 := by rw [hx2_r 13 (by decide), hx1]; wram_simp [hr13]
    have hx2_16 : x2.regs 16 = g := by rw [hx2_r 16 (by decide), hx1]; wram_simp [hr16]
    have hx2_17 : x2.regs 17 = gdGroupCount G.dim q := by
      rw [hx2_r 17 (by decide), hx1]; wram_simp [hr17]
    have hx2_18 : x2.regs 18 = grp := by rw [hx2_r 18 (by decide), hx1]; wram_simp [hr18]
    have hx2_24' : x2.regs 24 = textLen := by simpa [gdHostGrpTextMap, textLen, T] using hx2_24
    refine WP.of_execWithin hx2_exec ?_
    wram_exec [hx2_1, hx2_2, hx2_3, hx2_4, hx2_5, hx2_6, hx2_8, hx2_10, hx2_12, hx2_13, hx2_16,
      hx2_17, hx2_18, hx2_24']
    refine ⟨by dsimp only [vLen]; omega, by wram_simp [hx2_1], by wram_simp [hx2_2],
      by wram_simp [hx2_3], by wram_simp [hx2_4], by wram_simp [hx2_5], by wram_simp [hx2_6],
      by wram_simp [hx2_6, hx2_24']; rfl, by wram_simp [hx2_8],
      by wram_simp [hx2_1, hx2_6, hx2_24']; rfl, by wram_simp [hx2_10],
      by wram_simp, by wram_simp [hx2_12], by wram_simp [hx2_13], by wram_simp [hx2_24']; rfl,
      by wram_simp [hx2_16], by wram_simp [hx2_17], by wram_simp [hx2_18],
      by simpa [Data.set_mem, Data.comap_mem, T] using hx2_mem,
      fun a ha ↦ by
        have hm1 : x1.mem = x.mem := by rw [hx1]; rfl
        simpa [Data.set_mem, Data.comap_mem, hm1, textLen, T] using
          hx2_mfr a (by simpa [textLen, T] using ha)⟩

/-- Length-`r` list of vertices `Fin n` decoded from base-`n` integer `iter`. -/
@[expose] def gdTupleFin (n r iter : ℕ) (hn : 0 < n) : List (Fin n) :=
  (List.finRange r).map fun j ↦ ⟨(iter / n ^ j.val) % n, Nat.mod_lt _ hn⟩

/-- Explicit mapped-`finRange` form of `gdTupleFin`. -/
theorem gdTupleFin_eq (n r iter : ℕ) (hn : 0 < n) :
    gdTupleFin n r iter hn =
      (List.finRange r).map fun j ↦ ⟨(iter / n ^ j.val) % n, Nat.mod_lt _ hn⟩ := rfl

theorem gdTupleFin_length (n r iter : ℕ) (hn : 0 < n) :
    (gdTupleFin n r iter hn).length = r := by simp [gdTupleFin]

theorem gdTupleFin_map_val (n r iter : ℕ) (hn : 0 < n) :
    (gdTupleFin n r iter hn).map Fin.val = tupleOfIter n r iter := by
  apply List.ext_getElem
  · simp [gdTupleFin, tupleOfIter_eq]
  · intro j hj₁ hj₂; simp [gdTupleFin, tupleOfIter_eq]

theorem gdBodyPreCode_exec (G : GraphInput)
    {k w inBase workBase outBase textBase idxBase idxSpaceCap qWorkBase total iter found : ℕ}
    {g ng grp : ℕ}
    (hk : 3 ≤ k) (hit : iter < G.dim ^ (k - 2)) {x : Data 54}
    (hr1 : x.regs 1 = idxSpaceCap) (hr2 : x.regs 2 = workBase) (hr3 : x.regs 3 = G.dim)
    (hr4 : x.regs 4 = workBase + (k - 2)) (hr5 : x.regs 5 = outBase)
    (hr6 : x.regs 6 = textBase) (hr7 : x.regs 7 = idxBase) (hr8 : x.regs 8 = inBase)
    (hr9 : x.regs 9 = qWorkBase) (hr10 : x.regs 10 = total) (hr11 : x.regs 11 = iter)
    (hr12 : x.regs 12 = found) (hr13 : x.regs 13 = k - 2) (hr16 : x.regs 16 = g)
    (hr17 : x.regs 17 = ng) (hr18 : x.regs 18 = grp)
    (hG : MemHolds x.mem inBase G.enc) (hin : inBase + G.enc.length ≤ workBase)
    (hfit : Fits w (max iter (workBase + (k - 2) + ((k - 1) * G.dim + 3 * (k - 2) + 1)) +
      G.dim + k + 10)) :
    have hn : 0 < G.dim := by
      by_contra h
      have h0 : G.dim = 0 := by omega
      rw [h0, zero_pow (by omega)] at hit; omega
    let S := gdTupleFin G.dim (k - 2) iter hn
    let patSpace := (k - 1) * G.dim + 3 * (k - 2) + 1
    ∃ y, ExecWithin w gdBodyPreCode x y (7 * k * G.dim + 20 * k * k + 60 * k + 80) ∧
      y.regs 1 = idxSpaceCap ∧ y.regs 2 = workBase ∧ y.regs 3 = G.dim ∧
      y.regs 4 = workBase + (k - 2) ∧ y.regs 5 = outBase ∧ y.regs 6 = textBase ∧
      y.regs 7 = idxBase ∧ y.regs 8 = inBase ∧ y.regs 9 = qWorkBase ∧
      y.regs 10 = total ∧ y.regs 11 = iter ∧ y.regs 12 = found ∧ y.regs 13 = k - 2 ∧
      y.regs 16 = g ∧ y.regs 17 = ng ∧ y.regs 18 = grp ∧
      y.regs 14 ≤ 1 ∧
      (y.regs 14 = 1 ↔ G.toSimpleGraph.IsNClique (k - 2) S.toFinset) ∧
      (y.regs 14 = 1 →
        y.regs 15 = (encWordNat (gdCliquePattern G.dim S)).length ∧
        MemHolds y.mem (workBase + (k - 2)) (encWordNat (gdCliquePattern G.dim S))) ∧
      (∀ a, ¬(workBase ≤ a ∧ a < workBase + (k - 2) + patSpace) → y.mem a = x.mem a) := by
  have hn : 0 < G.dim := by
    by_contra h
    have h0 : G.dim = 0 := by omega
    rw [h0, zero_pow (by omega)] at hit; omega
  set S := gdTupleFin G.dim (k - 2) iter hn
  set patSpace := (k - 1) * G.dim + 3 * (k - 2) + 1
  have hSlen : S.length = k - 2 := gdTupleFin_length G.dim (k - 2) iter hn
  have hSmap : S.map Fin.val = tupleOfIter G.dim (k - 2) iter :=
    gdTupleFin_map_val G.dim (k - 2) iter hn
  have hpat_len : (encWordNat (gdCliquePattern G.dim S)).length = patSpace := by
    rw [encWordNat_length, gdCliquePattern_length, hSlen]
    dsimp only [patSpace]
    have : k - 2 + 1 = k - 1 := by omega
    rw [this]
  have hm1 := le_max_left iter (workBase + (k - 2) + patSpace)
  have hm2 := le_max_right iter (workBase + (k - 2) + patSpace)
  have hfit1 : Fits w 1 := hfit.of_le (by omega)
  apply WP.exists_execWithin
  unfold gdBodyPreCode
  wram_exec [hr1, hr2, hr3, hr4, hr5, hr6, hr7, hr8, hr9, hr10, hr11, hr12, hr13, hr16, hr17, hr18]
  apply WP.name; intro x1 hx1
  have hfit_unp : Fits w (max iter (max G.dim (workBase + (k - 2))) + 1) := by
    have := le_max_left G.dim (workBase + (k - 2))
    have := le_max_right G.dim (workBase + (k - 2))
    have := le_max_left iter (max G.dim (workBase + (k - 2)))
    have := le_max_right iter (max G.dim (workBase + (k - 2)))
    exact hfit.of_le (by omega)
  obtain ⟨x2, hx2_exec, hx2_post, hx2_fr⟩ :=
    ExecWithin.rename_post gdHostUnpackMap_inj
      (unpackTupleCode_exec hn (w := w) (iter := iter) (tupleBase := workBase) (r := k - 2)
        (x := x1.comap gdHostUnpackMap)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1]; wram_simp)
        (by rw [Data.comap_regs, hx1]; wram_simp) hfit_unp)
  obtain ⟨hx2_mem, hx2_mfr⟩ := hx2_post
  have hx2_r : ∀ i : Fin 54, i.val < 20 → x2.regs i = x1.regs i := fun i hi ↦
    hx2_fr i (offsetMap_ne (by omega) hi)
  have hx2_1 : x2.regs 1 = idxSpaceCap := by rw [hx2_r 1 (by decide), hx1]; wram_simp [hr1]
  have hx2_2 : x2.regs 2 = workBase := by rw [hx2_r 2 (by decide), hx1]; wram_simp [hr2]
  have hx2_3 : x2.regs 3 = G.dim := by rw [hx2_r 3 (by decide), hx1]; wram_simp [hr3]
  have hx2_4 : x2.regs 4 = workBase + (k - 2) := by rw [hx2_r 4 (by decide), hx1]; wram_simp [hr4]
  have hx2_5 : x2.regs 5 = outBase := by rw [hx2_r 5 (by decide), hx1]; wram_simp [hr5]
  have hx2_6 : x2.regs 6 = textBase := by rw [hx2_r 6 (by decide), hx1]; wram_simp [hr6]
  have hx2_7 : x2.regs 7 = idxBase := by rw [hx2_r 7 (by decide), hx1]; wram_simp [hr7]
  have hx2_8 : x2.regs 8 = inBase := by rw [hx2_r 8 (by decide), hx1]; wram_simp [hr8]
  have hx2_9 : x2.regs 9 = qWorkBase := by rw [hx2_r 9 (by decide), hx1]; wram_simp [hr9]
  have hx2_10 : x2.regs 10 = total := by rw [hx2_r 10 (by decide), hx1]; wram_simp [hr10]
  have hx2_11 : x2.regs 11 = iter := by rw [hx2_r 11 (by decide), hx1]; wram_simp [hr11]
  have hx2_12 : x2.regs 12 = found := by rw [hx2_r 12 (by decide), hx1]; wram_simp [hr12]
  have hx2_13 : x2.regs 13 = k - 2 := by rw [hx2_r 13 (by decide), hx1]; wram_simp [hr13]
  have hx2_16 : x2.regs 16 = g := by rw [hx2_r 16 (by decide), hx1]; wram_simp [hr16]
  have hx2_17 : x2.regs 17 = ng := by rw [hx2_r 17 (by decide), hx1]; wram_simp [hr17]
  have hx2_18 : x2.regs 18 = grp := by rw [hx2_r 18 (by decide), hx1]; wram_simp [hr18]
  have hx2_mfr' : ∀ a, ¬(workBase ≤ a ∧ a < workBase + (k - 2)) → x2.mem a = x.mem a := by
    intro a ha
    have hm1 : x1.mem = x.mem := by rw [hx1]; rfl
    simpa [Data.comap_mem, hm1] using hx2_mfr a ha
  have hx2_S : MemHolds x2.mem workBase (S.map Fin.val) := by
    rw [hSmap]; simpa [Data.comap_mem] using hx2_mem
  have hx2_G : MemHolds x2.mem inBase G.enc :=
    hG.of_eq_on fun a ha1 ha2 ↦ hx2_mfr' a (by omega)
  refine WP.of_execWithin hx2_exec ?_
  wram_exec [hx2_1, hx2_2, hx2_3, hx2_4, hx2_5, hx2_6, hx2_7, hx2_8, hx2_9, hx2_10, hx2_11,
    hx2_12, hx2_13, hx2_16, hx2_17, hx2_18]
  apply WP.name; intro x3 hx3
  have hfit_chk : Fits w (max (inBase + G.enc.length) (workBase + S.length) + 2) := by
    have := le_max_left (inBase + G.enc.length) (workBase + S.length)
    have := le_max_right (inBase + G.enc.length) (workBase + S.length)
    exact hfit.of_le (by omega)
  obtain ⟨x4, hx4_exec, hx4_post, hx4_fr⟩ :=
    ExecWithin.rename_post gdHostCheckMap_inj
      (checkTupleCliqueCode_exec G S (w := w) (inBase := inBase) (tupleBase := workBase)
        (x := x3.comap gdHostCheckMap)
        (by rw [Data.comap_regs, hx3]; wram_simp)
        (by rw [Data.comap_regs, hx3]; wram_simp)
        (by rw [Data.comap_regs, hx3]; wram_simp)
        (by rw [Data.comap_regs, hx3]; wram_simp; exact hSlen.symm)
        (by simpa [Data.comap_mem, hx3] using hx2_G)
        (by simpa [Data.comap_mem, hx3] using hx2_S) hfit_chk)
  obtain ⟨hx4_24le, hx4_24iff, hx4_mem⟩ := hx4_post
  have hx4_r : ∀ i : Fin 54, i.val < 20 → x4.regs i = x3.regs i := fun i hi ↦
    hx4_fr i (offsetMap_ne (by omega) hi)
  have hx4_1 : x4.regs 1 = idxSpaceCap := by rw [hx4_r 1 (by decide), hx3]; wram_simp [hx2_1]
  have hx4_2 : x4.regs 2 = workBase := by rw [hx4_r 2 (by decide), hx3]; wram_simp [hx2_2]
  have hx4_3 : x4.regs 3 = G.dim := by rw [hx4_r 3 (by decide), hx3]; wram_simp [hx2_3]
  have hx4_4 : x4.regs 4 = workBase + (k - 2) := by rw [hx4_r 4 (by decide), hx3]; wram_simp [hx2_4]
  have hx4_5 : x4.regs 5 = outBase := by rw [hx4_r 5 (by decide), hx3]; wram_simp [hx2_5]
  have hx4_6 : x4.regs 6 = textBase := by rw [hx4_r 6 (by decide), hx3]; wram_simp [hx2_6]
  have hx4_7 : x4.regs 7 = idxBase := by rw [hx4_r 7 (by decide), hx3]; wram_simp [hx2_7]
  have hx4_8 : x4.regs 8 = inBase := by rw [hx4_r 8 (by decide), hx3]; wram_simp [hx2_8]
  have hx4_9 : x4.regs 9 = qWorkBase := by rw [hx4_r 9 (by decide), hx3]; wram_simp [hx2_9]
  have hx4_10 : x4.regs 10 = total := by rw [hx4_r 10 (by decide), hx3]; wram_simp [hx2_10]
  have hx4_11 : x4.regs 11 = iter := by rw [hx4_r 11 (by decide), hx3]; wram_simp [hx2_11]
  have hx4_12 : x4.regs 12 = found := by rw [hx4_r 12 (by decide), hx3]; wram_simp [hx2_12]
  have hx4_13 : x4.regs 13 = k - 2 := by rw [hx4_r 13 (by decide), hx3]; wram_simp [hx2_13]
  have hx4_16 : x4.regs 16 = g := by rw [hx4_r 16 (by decide), hx3]; wram_simp [hx2_16]
  have hx4_17 : x4.regs 17 = ng := by rw [hx4_r 17 (by decide), hx3]; wram_simp [hx2_17]
  have hx4_18 : x4.regs 18 = grp := by rw [hx4_r 18 (by decide), hx3]; wram_simp [hx2_18]
  have hx4_24le' : x4.regs 24 ≤ 1 := by simpa [gdHostCheckMap] using hx4_24le
  have hx4_24iff' : x4.regs 24 = 1 ↔ G.toSimpleGraph.IsNClique (k - 2) S.toFinset := by
    simpa [gdHostCheckMap, hSlen] using hx4_24iff
  have hx4_mem' : x4.mem = x2.mem := by
    have hm3 : x3.mem = x2.mem := by rw [hx3]; rfl
    have hm4 : x4.mem = x3.mem := by simpa [Data.comap_mem] using hx4_mem
    rw [hm4, hm3]
  refine WP.of_execWithin hx4_exec ?_
  wram_exec [hx4_1, hx4_2, hx4_3, hx4_4, hx4_5, hx4_6, hx4_7, hx4_8, hx4_9, hx4_10, hx4_11,
    hx4_12, hx4_13, hx4_16, hx4_17, hx4_18]
  · -- `ok = 1`: build `gdCliquePattern G.dim S` at `patBase`
    have hok1 : x4.regs 24 = 1 := by assumption
    apply WP.name; intro x5 hx5
    have hdisj_pat : MemDisjoint workBase S.length (workBase + (k - 2))
        (encWordNat (gdCliquePattern G.dim S)).length := Or.inl (by omega)
    have hfit_pat : Fits w (max (workBase + S.length)
        (workBase + (k - 2) + (encWordNat (gdCliquePattern G.dim S)).length) + G.dim + 4) := by
      have := le_max_left (workBase + S.length)
        (workBase + (k - 2) + (encWordNat (gdCliquePattern G.dim S)).length)
      have := le_max_right (workBase + S.length)
        (workBase + (k - 2) + (encWordNat (gdCliquePattern G.dim S)).length)
      exact hfit.of_le (by omega)
    obtain ⟨x6, hx6_exec, hx6_post, hx6_fr⟩ :=
      ExecWithin.rename_post gdHostPatMap_inj
        (writeGDPatCode_exec S (w := w) (tupleBase := workBase) (dstBase := workBase + (k - 2))
          (x := x5.comap gdHostPatMap)
          (by rw [Data.comap_regs, hx5]; wram_simp)
          (by rw [Data.comap_regs, hx5]; wram_simp)
          (by rw [Data.comap_regs, hx5]; wram_simp; exact hSlen.symm)
          (by rw [Data.comap_regs, hx5]; wram_simp)
          (by simpa [Data.comap_mem, hx5, hx4_mem'] using hx2_S) hdisj_pat hfit_pat)
    obtain ⟨hx6_24, hx6_mem, hx6_mfr⟩ := hx6_post
    have hx6_r : ∀ i : Fin 54, i.val < 20 → x6.regs i = x5.regs i := fun i hi ↦
      hx6_fr i (offsetMap_ne (by omega) hi)
    have hx6_1 : x6.regs 1 = idxSpaceCap := by rw [hx6_r 1 (by decide), hx5]; wram_simp [hx4_1]
    have hx6_2 : x6.regs 2 = workBase := by rw [hx6_r 2 (by decide), hx5]; wram_simp [hx4_2]
    have hx6_3 : x6.regs 3 = G.dim := by rw [hx6_r 3 (by decide), hx5]; wram_simp [hx4_3]
    have hx6_4 : x6.regs 4 = workBase + (k - 2) := by
      rw [hx6_r 4 (by decide), hx5]; wram_simp [hx4_4]
    have hx6_5 : x6.regs 5 = outBase := by rw [hx6_r 5 (by decide), hx5]; wram_simp [hx4_5]
    have hx6_6 : x6.regs 6 = textBase := by rw [hx6_r 6 (by decide), hx5]; wram_simp [hx4_6]
    have hx6_7 : x6.regs 7 = idxBase := by rw [hx6_r 7 (by decide), hx5]; wram_simp [hx4_7]
    have hx6_8 : x6.regs 8 = inBase := by rw [hx6_r 8 (by decide), hx5]; wram_simp [hx4_8]
    have hx6_9 : x6.regs 9 = qWorkBase := by rw [hx6_r 9 (by decide), hx5]; wram_simp [hx4_9]
    have hx6_10 : x6.regs 10 = total := by rw [hx6_r 10 (by decide), hx5]; wram_simp [hx4_10]
    have hx6_11 : x6.regs 11 = iter := by rw [hx6_r 11 (by decide), hx5]; wram_simp [hx4_11]
    have hx6_12 : x6.regs 12 = found := by rw [hx6_r 12 (by decide), hx5]; wram_simp [hx4_12]
    have hx6_13 : x6.regs 13 = k - 2 := by rw [hx6_r 13 (by decide), hx5]; wram_simp [hx4_13]
    have hx6_14 : x6.regs 14 = 1 := by rw [hx6_r 14 (by decide), hx5]; wram_simp [hok1]
    have hx6_16 : x6.regs 16 = g := by rw [hx6_r 16 (by decide), hx5]; wram_simp [hx4_16]
    have hx6_17 : x6.regs 17 = ng := by rw [hx6_r 17 (by decide), hx5]; wram_simp [hx4_17]
    have hx6_18 : x6.regs 18 = grp := by rw [hx6_r 18 (by decide), hx5]; wram_simp [hx4_18]
    have hx6_24' : x6.regs 24 = (encWordNat (gdCliquePattern G.dim S)).length := by
      simpa [gdHostPatMap] using hx6_24
    have hx6_mfr' : ∀ a, ¬(workBase + (k - 2) ≤ a ∧ a < workBase + (k - 2) + patSpace) →
        x6.mem a = x2.mem a := by
      intro a ha
      have hm5 : x5.mem = x2.mem := by rw [hx5]; simp [Data.set_mem, hx4_mem']
      simpa [Data.comap_mem, hm5] using hx6_mfr a (by omega)
    refine WP.of_execWithin hx6_exec ?_
    wram_exec [hx6_1, hx6_2, hx6_3, hx6_4, hx6_5, hx6_6, hx6_7, hx6_8, hx6_9, hx6_10, hx6_11,
      hx6_12, hx6_13, hx6_14, hx6_16, hx6_17, hx6_18, hx6_24']
    refine ⟨?_, by wram_simp [hx6_1], by wram_simp [hx6_2], by wram_simp [hx6_3],
      by wram_simp [hx6_4], by wram_simp [hx6_5], by wram_simp [hx6_6], by wram_simp [hx6_7],
      by wram_simp [hx6_8], by wram_simp [hx6_9], by wram_simp [hx6_10], by wram_simp [hx6_11],
      by wram_simp [hx6_12], by wram_simp [hx6_13], by wram_simp [hx6_16], by wram_simp [hx6_17],
      by wram_simp [hx6_18], by wram_simp [hx6_14],
      by wram_simp [hx6_14]; exact iff_of_true trivial (hx4_24iff'.mp hok1),
      fun _ ↦ ⟨by wram_simp [hx6_24']; rfl, by simpa [Data.set_mem, Data.comap_mem] using hx6_mem⟩,
      fun a ha ↦ by
        simp only [Data.set_mem]
        rw [hx6_mfr' a (fun ⟨h1, h2⟩ ↦ ha ⟨Nat.le_trans (Nat.le_add_right _ _) h1, h2⟩),
          hx2_mfr' a (fun ⟨h1, h2⟩ ↦ ha ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _)⟩)]⟩
    · have hk2 : k - 2 + 2 = k := Nat.sub_add_cancel (Nat.le_of_succ_le hk)
      rw [hSlen]
      nlinarith only [hk, hk2, Nat.zero_le G.dim, Nat.zero_le (k - 2)]
  · -- `ok ≠ 1`: skip pattern construction
    have hok0 : x4.regs 24 ≠ 1 := by assumption
    refine ⟨?_, by wram_simp [hx4_1], by wram_simp [hx4_2], by wram_simp [hx4_3],
      by wram_simp [hx4_4], by wram_simp [hx4_5], by wram_simp [hx4_6], by wram_simp [hx4_7],
      by wram_simp [hx4_8], by wram_simp [hx4_9], by wram_simp [hx4_10], by wram_simp [hx4_11],
      by wram_simp [hx4_12], by wram_simp [hx4_13], by wram_simp [hx4_16], by wram_simp [hx4_17],
      by wram_simp [hx4_18], by wram_simp; exact hx4_24le',
      by wram_simp; exact hx4_24iff',
      fun h ↦ absurd (by wram_simp at h; exact h) hok0,
      fun a ha ↦ by
        simp only [Data.set_mem]
        rw [hx4_mem',
          hx2_mfr' a (fun ⟨h1, h2⟩ ↦ ha ⟨h1, Nat.lt_of_lt_of_le h2 (Nat.le_add_right _ _)⟩)]⟩
    · have hk2 : k - 2 + 2 = k := Nat.sub_add_cancel (Nat.le_of_succ_le hk)
      rw [hSlen]
      nlinarith only [hk, hk2, Nat.zero_le G.dim, Nat.zero_le (k - 2)]

end Papers.arxiv_2607_08566
