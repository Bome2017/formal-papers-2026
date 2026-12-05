module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fred Sun, Anton Borissov, "A
   Logarithmic-Depth Quantum Multiplier", arXiv:2604.09847, https://arxiv.org/abs/2604.09847.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2604_09847.FastCopy
public import Papers.arxiv_2604_09847.ModifiedAdder
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Parallel Adder Tree Geometry and Static Wire Layout

This module formalizes the binary tree geometry and static wire allocation inside
`[2n, 2n + 3n^2)` for the `parallel_adder_tree` submodule of Section 2.4 of Sun and Borissov
(`arXiv:2604.09847`), proving pairwise wire disjointness across every level and proving that all
intermediate outputs plus the shared per-level scratch workspace fit statically inside Pool C
`[4n, 2n + 2n^2)` for every `n ≥ 2`.

## Main definitions

* `Papers.arxiv_2604_09847.totalWires`, `Papers.arxiv_2604_09847.outputReg`,
  `Papers.arxiv_2604_09847.partialProdReg`, `Papers.arxiv_2604_09847.nodeReg`:
  static wire registers for the `n`-bit multiplier and binary adder tree.
* `Papers.arxiv_2604_09847.treeNodeCount`, `Papers.arxiv_2604_09847.treeNodeSize`,
  `Papers.arxiv_2604_09847.levelAdderCount`: balanced binary tree indexing for arbitrary `n ≥ 1`.

## Main results

* `Papers.arxiv_2604_09847.scratch_end_le`: all intermediate outputs and shared scratch fit
  statically inside `[4n, 2n + 2n^2)` for every `n ≥ 2`.
* `Papers.arxiv_2604_09847.nodeReg_length`, `Papers.arxiv_2604_09847.nodeReg_disjoint`,
  `Papers.arxiv_2604_09847.adderWireBlock_nodup`,
  `Papers.arxiv_2604_09847.adderWireBlock_disjoint`: register widths and disjointness.
-/

public section

namespace Papers.arxiv_2604_09847

open Cslib.Quantum

/-! ### Global wire map and balanced binary tree geometry -/

/-- Total qubits in the `n`-bit quantum multiplier (`2n` input + `2n` output + `3n^2 - 2n`
ancillas = `2n + 3n^2`). -/
def totalWires (n : ℕ) : ℕ := 2 * n + 3 * n ^ 2

/-- Output register `[2n, 4n)` holding the `2n`-bit product `xy`. -/
def outputReg (n : ℕ) : List ℕ := regRange (2 * n) (2 * n)

/-- Partial-product register `α^{(0, r)}` at `[2n + 2n^2 + r * n, 2n + 2n^2 + (r + 1) * n)`. -/
def partialProdReg (n r : ℕ) : List ℕ := regRange (2 * n + 2 * n ^ 2 + r * n) n

/-- Number of nodes at level `d` of the `n`-leaf binary adder tree: `⌈n / 2^d⌉`. -/
def treeNodeCount (n d : ℕ) : ℕ := (n + 2 ^ d - 1) / 2 ^ d

/-- Starting leaf index `r * 2^d` of node `(d, r)`. -/
def treeNodeStart (d r : ℕ) : ℕ := r * 2 ^ d

/-- Number of leaves covered by node `(d, r)`. -/
def treeNodeSize (n d r : ℕ) : ℕ := min (2 ^ d) (n - r * 2 ^ d)

/-- Number of active binary adders at level `d ≥ 1` (`⌊treeNodeCount n (d - 1) / 2⌋`). -/
def levelAdderCount (n d : ℕ) : ℕ := treeNodeCount n (d - 1) / 2

theorem treeNodeCount_eq {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    treeNodeCount n d = (n - 1) / 2 ^ d + 1 := by
  unfold treeNodeCount
  have hpos := Nat.two_pow_pos d
  rw [show n + 2 ^ d - 1 = (n - 1) + 2 ^ d by omega, Nat.add_div_right _ hpos]

theorem treeNodeCount_zero (n : ℕ) : treeNodeCount n 0 = n := by
  simp [treeNodeCount]

theorem treeNodeCount_pos {n : ℕ} (hn : 1 ≤ n) (d : ℕ) : 1 ≤ treeNodeCount n d := by
  rw [treeNodeCount_eq hn]; exact Nat.le_add_left 1 _

theorem treeNodeCount_le {n : ℕ} (hn : 1 ≤ n) (d : ℕ) : treeNodeCount n d ≤ n := by
  rw [treeNodeCount_eq hn]
  have := Nat.div_le_self (n - 1) (2 ^ d)
  omega

theorem treeNodeCount_succ {n : ℕ} (hn : 1 ≤ n) (d : ℕ) :
    treeNodeCount n (d + 1) = (treeNodeCount n d + 1) / 2 := by
  rw [treeNodeCount_eq hn (d + 1), treeNodeCount_eq hn d, pow_succ, ← Nat.div_div_eq_div_mul]
  omega

theorem treeNodeCount_clog {n : ℕ} (hn : 1 ≤ n) : treeNodeCount n (Nat.clog 2 n) = 1 := by
  rw [treeNodeCount_eq hn]
  have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) n
  rw [Nat.div_eq_of_lt (by omega)]

theorem treeNodeCount_clog_pred {n : ℕ} (hn : 2 ≤ n) :
    treeNodeCount n (Nat.clog 2 n - 1) = 2 := by
  set k := Nat.clog 2 n
  have hk1 : 1 ≤ k := by
    have : 0 < k := Nat.clog_pos (by omega) (by omega)
    omega
  have hlt : 2 ^ (k - 1) < n := by
    have := Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
    simpa [k] using this
  have hle : n ≤ 2 ^ k := Nat.le_pow_clog (by omega) n
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    rw [← pow_succ', show k - 1 + 1 = k by omega]
  rw [treeNodeCount_eq (by omega)]
  have hdiv : (n - 1) / 2 ^ (k - 1) = 1 := by
    apply Nat.div_eq_of_lt_le
    · rw [one_mul]; omega
    · rw [show 1 + 1 = 2 by rfl]; omega
  omega

theorem levelAdderCount_eq_sub {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    levelAdderCount n d = treeNodeCount n (d - 1) - treeNodeCount n d := by
  have hd1 : d = (d - 1) + 1 := by omega
  have hsucc : treeNodeCount n d = (treeNodeCount n (d - 1) + 1) / 2 := by
    conv_lhs => rw [hd1]
    exact treeNodeCount_succ hn (d - 1)
  unfold levelAdderCount
  omega

theorem levelAdderCount_le_treeNodeCount {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    levelAdderCount n d ≤ treeNodeCount n d := by
  have hd1 : d = (d - 1) + 1 := by omega
  have hsucc : treeNodeCount n d = (treeNodeCount n (d - 1) + 1) / 2 := by
    conv_lhs => rw [hd1]
    exact treeNodeCount_succ hn (d - 1)
  unfold levelAdderCount
  omega

theorem levelAdderCount_le_half {n d : ℕ} (hn : 1 ≤ n) : levelAdderCount n d ≤ n / 2 := by
  unfold levelAdderCount
  exact Nat.div_le_div_right (treeNodeCount_le hn (d - 1))

theorem levelAdderCount_clog {n : ℕ} (hn : 2 ≤ n) :
    levelAdderCount n (Nat.clog 2 n) = 1 := by
  unfold levelAdderCount
  rw [treeNodeCount_clog_pred hn]

theorem sum_levelAdderCount {n : ℕ} (hn : 1 ≤ n) (m : ℕ) :
    ((List.range' 1 m).map (levelAdderCount n)).sum = n - treeNodeCount n m := by
  induction m with
  | zero => simp [treeNodeCount_zero]
  | succ m ih =>
    rw [List.range'_concat, one_mul, List.map_append, List.sum_append, ih, List.map_singleton,
      List.sum_singleton, show 1 + m = m + 1 by omega,
      levelAdderCount_eq_sub hn (by omega)]
    have hmono : treeNodeCount n (m + 1) ≤ treeNodeCount n m := by
      rw [treeNodeCount_succ hn]; omega
    have hle : treeNodeCount n m ≤ n := treeNodeCount_le hn m
    simp only [Nat.add_sub_cancel]
    omega

theorem lt_treeNodeCount_iff {n d r : ℕ} (hn : 1 ≤ n) :
    r < treeNodeCount n d ↔ r * 2 ^ d < n := by
  rw [treeNodeCount_eq hn]
  have hpos := Nat.two_pow_pos d
  constructor
  · intro hr
    have hle : r ≤ (n - 1) / 2 ^ d := by omega
    have := (Nat.le_div_iff_mul_le hpos).mp hle
    omega
  · intro hr
    have := (Nat.le_div_iff_mul_le hpos).mpr (show r * 2 ^ d ≤ n - 1 by omega)
    omega

theorem lt_levelAdderCount_iff {n d r : ℕ} (hn : 1 ≤ n) :
    r < levelAdderCount n d ↔ (2 * r + 1) * 2 ^ (d - 1) < n := by
  unfold levelAdderCount
  have hiff : r < treeNodeCount n (d - 1) / 2 ↔ 2 * r + 1 < treeNodeCount n (d - 1) := by omega
  rw [hiff, lt_treeNodeCount_iff hn]

theorem treeNodeSize_left {n d r : ℕ} (hn : 1 ≤ n) (hr : r < levelAdderCount n d) :
    treeNodeSize n (d - 1) (2 * r) = 2 ^ (d - 1) := by
  have hlt := (lt_levelAdderCount_iff hn).mp hr
  unfold treeNodeSize
  have h1 : 2 * r * 2 ^ (d - 1) + 2 ^ (d - 1) = (2 * r + 1) * 2 ^ (d - 1) := by ring
  omega

theorem treeNodeSize_right_bounds {n d r : ℕ} (hn : 1 ≤ n)
    (hr : r < levelAdderCount n d) :
    1 ≤ treeNodeSize n (d - 1) (2 * r + 1) ∧
    treeNodeSize n (d - 1) (2 * r + 1) ≤ 2 ^ (d - 1) := by
  have hlt := (lt_levelAdderCount_iff hn).mp hr
  unfold treeNodeSize
  have hpos := Nat.two_pow_pos (d - 1)
  omega

theorem treeNodeSize_add {n d r : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) (hr : r < levelAdderCount n d) :
    treeNodeSize n (d - 1) (2 * r) + treeNodeSize n (d - 1) (2 * r + 1) = treeNodeSize n d r := by
  have hlt := (lt_levelAdderCount_iff hn).mp hr
  rw [treeNodeSize_left hn hr]
  unfold treeNodeSize
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', show d - 1 + 1 = d by omega]
  have hmul : r * 2 ^ d = 2 * r * 2 ^ (d - 1) := by rw [hpow]; ring
  have hmul2 : (2 * r + 1) * 2 ^ (d - 1) = r * 2 ^ d + 2 ^ (d - 1) := by rw [hmul]; ring
  omega

theorem treeNodeSize_pass {n d r : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d)
    (hnot : ¬(r < levelAdderCount n d)) :
    treeNodeSize n d r = treeNodeSize n (d - 1) (2 * r) := by
  have hge : n ≤ (2 * r + 1) * 2 ^ (d - 1) := by
    have := (lt_levelAdderCount_iff hn).not.mp hnot; omega
  unfold treeNodeSize
  have hpow : 2 ^ d = 2 * 2 ^ (d - 1) := by rw [← pow_succ', show d - 1 + 1 = d by omega]
  have hmul : r * 2 ^ d = 2 * r * 2 ^ (d - 1) := by rw [hpow]; ring
  have hmul2 : (2 * r + 1) * 2 ^ (d - 1) = r * 2 ^ d + 2 ^ (d - 1) := by rw [hmul]; ring
  omega

theorem sum_treeNodeSize_eq {n d m : ℕ} (hn : 1 ≤ n) (hm : m ≤ treeNodeCount n d) :
    ((List.range m).map (treeNodeSize n d)).sum = min (m * 2 ^ d) n := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hlt : m * 2 ^ d < n := (lt_treeNodeCount_iff hn).mp (by omega)
    rw [List.range_succ, List.map_append, List.sum_append, ih (by omega), List.map_singleton,
      List.sum_singleton]
    unfold treeNodeSize
    have hmul : (m + 1) * 2 ^ d = m * 2 ^ d + 2 ^ d := by ring
    omega

theorem sum_treeNodeSize_le {n d m : ℕ} (hn : 1 ≤ n) (hm : m ≤ treeNodeCount n d) :
    ((List.range m).map (treeNodeSize n d)).sum ≤ n := by
  rw [sum_treeNodeSize_eq hn hm]; exact Nat.min_le_right _ _

theorem sum_right_sizes_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    2 * ((List.range (levelAdderCount n d)).map
      fun r => treeNodeSize n (d - 1) (2 * r + 1)).sum ≤ n := by
  have hle_sum : ∀ m ≤ levelAdderCount n d,
      2 * ((List.range m).map fun r => treeNodeSize n (d - 1) (2 * r + 1)).sum ≤
        ((List.range m).map (treeNodeSize n d)).sum := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, List.map_singleton, List.sum_singleton]
      have h1 := ih (by omega)
      have hadd := treeNodeSize_add hn hd (show m < levelAdderCount n d by omega)
      have hL := treeNodeSize_left hn (show m < levelAdderCount n d by omega)
      have hR := (treeNodeSize_right_bounds hn (show m < levelAdderCount n d by omega)).2
      omega
  exact le_trans (hle_sum _ le_rfl)
    (sum_treeNodeSize_le hn (levelAdderCount_le_treeNodeCount hn hd))

/-! ### Static wire allocation inside `[2n, 2n + 3n^2)` -/

/-- Total qubits allocated for new outputs at level `d`. -/
def levelOutSize (n d : ℕ) : ℕ :=
  ((List.range (levelAdderCount n d)).map fun r => n + treeNodeSize n d r).sum

/-- Base wire index for newly allocated outputs at level `d` (`1 ≤ d < Nat.clog 2 n`). -/
def levelOutBase (n d : ℕ) : ℕ :=
  4 * n + ((List.range' 1 (d - 1)).map fun d' => levelOutSize n d').sum

/-- Offset of node `(d, r)` within level `d`'s output block. -/
def nodeOutOffset (n d r : ℕ) : ℕ :=
  ((List.range r).map fun j => n + treeNodeSize n d j).sum

/-- Total qubits allocated for intermediate tree outputs across levels `1 .. Nat.clog 2 n - 1`. -/
def totalIntermOut (n : ℕ) : ℕ :=
  ((List.range' 1 (Nat.clog 2 n - 1)).map fun d => levelOutSize n d).sum

/-- Base wire index of the shared per-level scratch workspace inside Pool C `[4n, 2n + 2n^2)`. -/
def scratchBase (n : ℕ) : ℕ := 4 * n + totalIntermOut n

/-- Carry wire for adder `r` (`r < n / 2`) in the shared per-level scratch workspace. -/
def adderCarry (n r : ℕ) : ℕ := scratchBase n + r * n

/-- `(n - 1)`-qubit QCLA / carry-propagation ancilla register for adder `r` (`r < n / 2`). -/
def adderAnc (n r : ℕ) : List ℕ := regRange (scratchBase n + r * n + 1) (n - 1)

/-- Static wire register assigned to node `(d, r)` of the `n`-bit parallel adder tree.
Level 0 maps to Pool A (`partialProdReg`), the root `(Nat.clog 2 n, 0)` maps to `outputReg n`,
combining nodes at intermediate levels `1 ≤ d < Nat.clog 2 n` receive disjoint blocks in
`[4n, scratchBase n)`, and odd pass-through nodes reuse their left child's register. -/
def nodeReg (n : ℕ) : ℕ → ℕ → List ℕ
  | 0, r => partialProdReg n r
  | d + 1, r =>
    if d + 1 = Nat.clog 2 n ∧ r = 0 then outputReg n
    else if r < levelAdderCount n (d + 1) then
      regRange (levelOutBase n (d + 1) + nodeOutOffset n (d + 1) r)
        (n + treeNodeSize n (d + 1) r)
    else
      nodeReg n d (2 * r)

theorem levelOutBase_succ {n d : ℕ} (hd : 1 ≤ d) :
    levelOutBase n (d + 1) = levelOutBase n d + levelOutSize n d := by
  unfold levelOutBase
  have h1 : d + 1 - 1 = (d - 1) + 1 := by omega
  rw [h1, List.range'_concat, one_mul, List.map_append, List.sum_append, List.map_singleton,
    List.sum_singleton, show 1 + (d - 1) = d by omega]
  omega

theorem levelOutBase_mono {n d₁ d₂ : ℕ} (h : d₁ ≤ d₂) :
    levelOutBase n d₁ ≤ levelOutBase n d₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih =>
    by_cases hm0 : m = 0
    · subst hm0; simpa [levelOutBase] using ih
    · rw [levelOutBase_succ (by omega)]; omega

theorem levelOutBase_clog (n : ℕ) : levelOutBase n (Nat.clog 2 n) = scratchBase n := by
  rfl

theorem nodeOutOffset_succ (n d r : ℕ) :
    nodeOutOffset n d (r + 1) = nodeOutOffset n d r + (n + treeNodeSize n d r) := by
  unfold nodeOutOffset
  rw [List.range_succ, List.map_append, List.sum_append, List.map_singleton, List.sum_singleton]

theorem nodeOutOffset_mono {n d r₁ r₂ : ℕ} (h : r₁ ≤ r₂) :
    nodeOutOffset n d r₁ ≤ nodeOutOffset n d r₂ := by
  induction h with
  | refl => exact le_rfl
  | @step m _ ih => rw [nodeOutOffset_succ]; omega

theorem nodeOutOffset_le {n d r : ℕ} (hr : r ≤ levelAdderCount n d) :
    nodeOutOffset n d r ≤ levelOutSize n d := by
  exact nodeOutOffset_mono hr

theorem levelOutSize_le {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    levelOutSize n d ≤ levelAdderCount n d * n + n := by
  unfold levelOutSize
  have hsplit : ∀ m, ((List.range m).map fun r => n + treeNodeSize n d r).sum =
      m * n + ((List.range m).map (treeNodeSize n d)).sum := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.sum_append, List.map_append, List.sum_append,
        List.map_singleton, List.sum_singleton, List.map_singleton, List.sum_singleton, ih]
      ring
  rw [hsplit]
  have hs := sum_treeNodeSize_le hn (levelAdderCount_le_treeNodeCount hn hd)
  omega

/-- All intermediate tree outputs plus the shared per-level scratch workspace fit statically
inside Pool C `[4n, 2n + 2n^2)` for every `n ≥ 2`. -/
theorem scratch_end_le {n : ℕ} (hn : 2 ≤ n) :
    scratchBase n + (n / 2) * n ≤ 2 * n + 2 * n ^ 2 := by
  set k := Nat.clog 2 n
  have hk1 : 1 ≤ k := Nat.clog_pos (by omega) (by omega)
  have hsum_le : ∀ m, ((List.range' 1 m).map (levelOutSize n)).sum ≤
      ((List.range' 1 m).map (levelAdderCount n)).sum * n + m * n := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range'_concat, one_mul, List.map_append, List.sum_append, List.map_append,
        List.sum_append, List.map_singleton, List.sum_singleton, List.map_singleton,
        List.sum_singleton]
      have h1 := levelOutSize_le (n := n) (by omega) (show 1 ≤ 1 + m by omega)
      nlinarith
  have htot : totalIntermOut n ≤ (n - 2) * n + (k - 1) * n := by
    unfold totalIntermOut
    have h1 := hsum_le (k - 1)
    rw [sum_levelAdderCount (by omega), treeNodeCount_clog_pred hn] at h1
    exact h1
  have hk_bound : 2 * (k - 1) ≤ n := by
    have hlt : 2 ^ (k - 1) < n := by
      simpa [k] using Nat.pow_pred_clog_lt_self 2 (show 1 < n by omega)
    have hpow2 : ∀ t, 2 ≤ t → 2 * t ≤ 2 ^ t := by
      intro t ht
      induction t with
      | zero => omega
      | succ t ih =>
        by_cases ht2 : 2 ≤ t
        · have := ih ht2
          rw [pow_succ]; omega
        · have ht1 : t = 1 := by omega
          subst ht1; decide
    by_cases hk2 : 2 ≤ k - 1
    · have := hpow2 (k - 1) hk2; omega
    · by_cases hk0 : k - 1 = 0
      · omega
      · have hk1' : k - 1 = 1 := by omega
        rw [hk1'] at hlt ⊢; omega
  unfold scratchBase
  have hdiv : 2 * (n / 2) ≤ n := Nat.mul_div_le n 2
  have hcoeff : 4 + (n - 2) + (k - 1) + n / 2 ≤ 2 + 2 * n := by omega
  have hmul : (4 + (n - 2) + (k - 1) + n / 2) * n ≤ (2 + 2 * n) * n :=
    Nat.mul_le_mul_right n hcoeff
  have hL : 4 * n + ((n - 2) * n + (k - 1) * n) + n / 2 * n =
      (4 + (n - 2) + (k - 1) + n / 2) * n := by ring
  have hR : (2 + 2 * n) * n = 2 * n + 2 * n ^ 2 := by ring
  omega

theorem nodeReg_length {n d r : ℕ} (hn : 2 ≤ n) (hd : d ≤ Nat.clog 2 n)
    (hr : r < treeNodeCount n d) :
    (nodeReg n d r).length = regLen n (treeNodeSize n d r) := by
  induction d generalizing r with
  | zero =>
    have hrn : r < n := by simpa [treeNodeCount_zero] using hr
    have hs : treeNodeSize n 0 r = 1 := by unfold treeNodeSize; omega
    rw [hs, regLen_one]
    simp [nodeReg, partialProdReg]
  | succ d ih =>
    unfold nodeReg
    split_ifs with hroot hcomb
    · obtain ⟨hdk, rfl⟩ := hroot
      have hle : n ≤ 2 ^ (d + 1) := hdk ▸ Nat.le_pow_clog (by omega) n
      have hs : treeNodeSize n (d + 1) 0 = n := by unfold treeNodeSize; simp; omega
      rw [hs, regLen_of_ne_one (by omega)]
      simp [outputReg]; omega
    · have hs_ge2 : 2 ≤ treeNodeSize n (d + 1) r := by
        have hadd := treeNodeSize_add (by omega) (by omega) hcomb
        have hL := treeNodeSize_left (by omega) hcomb
        simp only [Nat.add_sub_cancel] at hadd hL
        have hR := (treeNodeSize_right_bounds (by omega) hcomb).1
        simp only [Nat.add_sub_cancel] at hR
        have hpos := Nat.two_pow_pos d
        omega
      rw [regLen_of_ne_one (by omega)]
      simp
    · have h2r : 2 * r < treeNodeCount n d := by
        have hlt := (lt_treeNodeCount_iff (by omega)).mp hr
        rw [lt_treeNodeCount_iff (by omega)]
        rw [pow_succ'] at hlt; linarith
      rw [ih (by omega) h2r, treeNodeSize_pass (by omega) (by omega) hcomb]
      simp only [Nat.add_sub_cancel]

theorem nodeReg_nodup {n d r : ℕ} : (nodeReg n d r).Nodup := by
  induction d generalizing r with
  | zero => exact nodup_regRange _ _
  | succ d ih =>
    unfold nodeReg
    split_ifs
    · exact nodup_regRange _ _
    · exact nodup_regRange _ _
    · exact ih

theorem nodeReg_mem_bounds {n d r : ℕ} (hn : 2 ≤ n) (hd : d < Nat.clog 2 n)
    (hr : r < treeNodeCount n d) :
    ∀ w ∈ nodeReg n d r,
      (4 * n ≤ w ∧ w < levelOutBase n (d + 1)) ∨
      (2 * n + 2 * n ^ 2 ≤ w ∧ w < 2 * n + 3 * n ^ 2) := by
  induction d generalizing r with
  | zero =>
    intro w hw
    have hrn : r < n := by simpa [treeNodeCount_zero] using hr
    simp only [nodeReg, partialProdReg, mem_regRange] at hw
    right
    have hmul : r * n + n ≤ n ^ 2 := by
      rw [sq]
      have : (r + 1) * n ≤ n * n := Nat.mul_le_mul_right n hrn
      linarith
    omega
  | succ d ih =>
    intro w hw
    unfold nodeReg at hw
    have hne : ¬(d + 1 = Nat.clog 2 n ∧ r = 0) := by omega
    simp only [hne, ↓reduceIte] at hw
    split_ifs at hw with hcomb
    · left
      rw [mem_regRange] at hw
      have hbase : 4 * n ≤ levelOutBase n (d + 1) := by unfold levelOutBase; omega
      have hnext := levelOutBase_succ (n := n) (d := d + 1) (by omega)
      have hoff := nodeOutOffset_succ n (d + 1) r
      have hle := nodeOutOffset_le (n := n) (d := d + 1) (r := r + 1) (by omega)
      omega
    · have h2r : 2 * r < treeNodeCount n d := by
        have hlt := (lt_treeNodeCount_iff (by omega)).mp hr
        rw [lt_treeNodeCount_iff (by omega)]
        rw [pow_succ'] at hlt; linarith
      rcases ih (by omega) h2r w hw with ⟨h1, h2⟩ | hA
      · left
        have hmono := levelOutBase_mono (n := n) (show d + 1 ≤ d + 1 + 1 by omega)
        omega
      · exact Or.inr hA

theorem nodeReg_disjoint {n d r₁ r₂ : ℕ} (hn : 2 ≤ n) (hd : d < Nat.clog 2 n)
    (hr₁ : r₁ < treeNodeCount n d) (hr₂ : r₂ < treeNodeCount n d) (hne : r₁ ≠ r₂) :
    ∀ w ∈ nodeReg n d r₁, w ∉ nodeReg n d r₂ := by
  induction d generalizing r₁ r₂ with
  | zero =>
    intro w hw1 hw2
    simp only [nodeReg, partialProdReg, mem_regRange] at hw1 hw2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (r₁ + 1) * n ≤ r₂ * n := Nat.mul_le_mul_right n hlt
      linarith
    · have : (r₂ + 1) * n ≤ r₁ * n := Nat.mul_le_mul_right n hgt
      linarith
  | succ d ih =>
    intro w hw1 hw2
    have hnotr : ∀ r, ¬(d + 1 = Nat.clog 2 n ∧ r = 0) := fun _ h => by omega
    unfold nodeReg at hw1 hw2
    simp only [hnotr, ↓reduceIte] at hw1 hw2
    have hbase_le : levelOutBase n (d + 1) ≤ scratchBase n := by
      rw [← levelOutBase_clog]; exact levelOutBase_mono (by omega)
    have hscr_le : scratchBase n ≤ 2 * n + 2 * n ^ 2 := by
      have := scratch_end_le hn; omega
    split_ifs at hw1 hw2 with hc1 hc2 hc2
    · rw [mem_regRange] at hw1 hw2
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have h1 := nodeOutOffset_succ n (d + 1) r₁
        have h2 := nodeOutOffset_mono (n := n) (d := d + 1) (show r₁ + 1 ≤ r₂ by omega)
        omega
      · have h1 := nodeOutOffset_succ n (d + 1) r₂
        have h2 := nodeOutOffset_mono (n := n) (d := d + 1) (show r₂ + 1 ≤ r₁ by omega)
        omega
    · rw [mem_regRange] at hw1
      have h2r₂ : 2 * r₂ < treeNodeCount n d := by
        have hlt := (lt_treeNodeCount_iff (by omega)).mp hr₂
        rw [lt_treeNodeCount_iff (by omega)]; rw [pow_succ'] at hlt; linarith
      have hnext := levelOutBase_succ (n := n) (d := d + 1) (by omega)
      have hoff := nodeOutOffset_succ n (d + 1) r₁
      have hle := nodeOutOffset_le (n := n) (d := d + 1) (r := r₁ + 1) (by omega)
      have hnext_le : levelOutBase n (d + 1 + 1) ≤ scratchBase n := by
        rw [← levelOutBase_clog]; exact levelOutBase_mono (by omega)
      rcases nodeReg_mem_bounds hn (by omega) h2r₂ w hw2 with ⟨_, hlt⟩ | ⟨hge, _⟩
      · omega
      · omega
    · rw [mem_regRange] at hw2
      have h2r₁ : 2 * r₁ < treeNodeCount n d := by
        have hlt := (lt_treeNodeCount_iff (by omega)).mp hr₁
        rw [lt_treeNodeCount_iff (by omega)]; rw [pow_succ'] at hlt; linarith
      have hnext := levelOutBase_succ (n := n) (d := d + 1) (by omega)
      have hoff := nodeOutOffset_succ n (d + 1) r₂
      have hle := nodeOutOffset_le (n := n) (d := d + 1) (r := r₂ + 1) (by omega)
      have hnext_le : levelOutBase n (d + 1 + 1) ≤ scratchBase n := by
        rw [← levelOutBase_clog]; exact levelOutBase_mono (by omega)
      rcases nodeReg_mem_bounds hn (by omega) h2r₁ w hw1 with ⟨_, hlt⟩ | ⟨hge, _⟩
      · omega
      · omega
    · have h2r₁ : 2 * r₁ < treeNodeCount n d := by
        have hlt := (lt_treeNodeCount_iff (by omega)).mp hr₁
        rw [lt_treeNodeCount_iff (by omega)]; rw [pow_succ'] at hlt; linarith
      have h2r₂ : 2 * r₂ < treeNodeCount n d := by
        have hlt := (lt_treeNodeCount_iff (by omega)).mp hr₂
        rw [lt_treeNodeCount_iff (by omega)]; rw [pow_succ'] at hlt; linarith
      exact ih (by omega) h2r₁ h2r₂ (by omega) w hw1 hw2

theorem nodeReg_new_bounds {n d r : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hd : d ≤ Nat.clog 2 n) (hr : r < levelAdderCount n d) :
    ∀ w ∈ nodeReg n d r,
      if d = Nat.clog 2 n then 2 * n ≤ w ∧ w < 4 * n
      else levelOutBase n d + nodeOutOffset n d r ≤ w ∧
        w < levelOutBase n d + nodeOutOffset n d (r + 1) := by
  cases d with
  | zero => omega
  | succ d =>
    intro w hw
    unfold nodeReg at hw
    by_cases hroot : d + 1 = Nat.clog 2 n
    · have hr0 : r = 0 := by rw [hroot, levelAdderCount_clog hn] at hr; omega
      simp only [hroot, hr0, and_self, ↓reduceIte, outputReg, mem_regRange] at hw ⊢
      omega
    · simp only [hroot, false_and, ↓reduceIte, hr, mem_regRange] at hw ⊢
      rw [nodeOutOffset_succ]
      omega

private theorem adderAnc_end_eq {n : ℕ} (hn : 1 ≤ n) (r : ℕ) :
    scratchBase n + r * n + 1 + (n - 1) = scratchBase n + (r + 1) * n := by
  rw [add_mul, one_mul]; omega

/-- All wires touched by adder `(d, r)`: left input, right input, output, carry, ancillas. -/
def adderWireBlock (n d r : ℕ) : List ℕ :=
  nodeReg n (d - 1) (2 * r) ++ nodeReg n (d - 1) (2 * r + 1) ++
    nodeReg n d r ++ [adderCarry n r] ++ adderAnc n r

theorem adderWireBlock_nodup {n d r : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hd : d ≤ Nat.clog 2 n) (hr : r < levelAdderCount n d) :
    (adderWireBlock n d r).Nodup := by
  have h2r : 2 * r < treeNodeCount n (d - 1) := by unfold levelAdderCount at hr; omega
  have h2r1 : 2 * r + 1 < treeNodeCount n (d - 1) := by unfold levelAdderCount at hr; omega
  have hbase_le : levelOutBase n d ≤ scratchBase n := by
    rw [← levelOutBase_clog]; exact levelOutBase_mono hd
  have hscr_le : scratchBase n + (n / 2) * n ≤ 2 * n + 2 * n ^ 2 := scratch_end_le hn
  have hr_half : r < n / 2 := lt_of_lt_of_le hr (levelAdderCount_le_half (by omega))
  have hscr_lt_A : scratchBase n + (r + 1) * n ≤ 2 * n + 2 * n ^ 2 := by
    have : (r + 1) * n ≤ (n / 2) * n := Nat.mul_le_mul_right n hr_half
    omega
  have hlr : (nodeReg n (d - 1) (2 * r) ++ nodeReg n (d - 1) (2 * r + 1)).Nodup :=
    List.nodup_append.mpr ⟨nodeReg_nodup, nodeReg_nodup, fun a ha b hb heq =>
      nodeReg_disjoint hn (by omega) h2r h2r1 (by omega) a ha (heq ▸ hb)⟩
  have hchild_bounds : ∀ w ∈ nodeReg n (d - 1) (2 * r) ++ nodeReg n (d - 1) (2 * r + 1),
      (4 * n ≤ w ∧ w < levelOutBase n d) ∨
      (2 * n + 2 * n ^ 2 ≤ w ∧ w < 2 * n + 3 * n ^ 2) := by
    intro w hw
    have hd_eq : d - 1 + 1 = d := by omega
    rcases List.mem_append.mp hw with h1 | h2
    · simpa [hd_eq] using nodeReg_mem_bounds hn (by omega) h2r w h1
    · simpa [hd_eq] using nodeReg_mem_bounds hn (by omega) h2r1 w h2
  have hlro : (nodeReg n (d - 1) (2 * r) ++ nodeReg n (d - 1) (2 * r + 1) ++
      nodeReg n d r).Nodup := by
    refine List.nodup_append.mpr ⟨hlr, nodeReg_nodup, fun a ha b hb heq => ?_⟩
    subst heq
    have hout := nodeReg_new_bounds hn hd1 hd hr a hb
    rcases hchild_bounds a ha with ⟨h1, h2⟩ | ⟨h1, _⟩
    · split_ifs at hout <;> omega
    · split_ifs at hout with hdk
      · nlinarith
      · have hle := nodeOutOffset_le (n := n) (d := d) (r := r + 1) (by omega)
        have hnext := levelOutBase_succ (n := n) (d := d) hd1
        have hnext_le : levelOutBase n (d + 1) ≤ scratchBase n := by
          rw [← levelOutBase_clog]; exact levelOutBase_mono (by omega)
        omega
  have h_not_scr : ∀ w ∈ nodeReg n (d - 1) (2 * r) ++ nodeReg n (d - 1) (2 * r + 1) ++
      nodeReg n d r, w < scratchBase n ∨ 2 * n + 2 * n ^ 2 ≤ w := by
    intro w hw
    rcases List.mem_append.mp hw with hch | ho
    · rcases hchild_bounds w hch with ⟨_, h2⟩ | ⟨h1, _⟩
      · left; omega
      · right; omega
    · have hout := nodeReg_new_bounds hn hd1 hd hr w ho
      split_ifs at hout with hdk
      · left; unfold scratchBase; omega
      · left
        have hle := nodeOutOffset_le (n := n) (d := d) (r := r + 1) (by omega)
        have hnext := levelOutBase_succ (n := n) (d := d) hd1
        have hnext_le : levelOutBase n (d + 1) ≤ scratchBase n := by
          rw [← levelOutBase_clog]; exact levelOutBase_mono (by omega)
        omega
  have hlroc : (nodeReg n (d - 1) (2 * r) ++ nodeReg n (d - 1) (2 * r + 1) ++
      nodeReg n d r ++ [adderCarry n r]).Nodup := by
    refine List.nodup_append.mpr ⟨hlro, List.nodup_singleton _, fun a ha b hb heq => ?_⟩
    rw [List.mem_singleton.mp hb] at heq; subst heq
    unfold adderCarry at *
    rcases h_not_scr _ ha with h1 | h2 <;> nlinarith
  refine List.nodup_append.mpr ⟨hlroc, nodup_regRange _ _, fun a ha b hb heq => ?_⟩
  subst heq
  simp only [adderAnc, mem_regRange] at hb
  have hend := adderAnc_end_eq (by omega : 1 ≤ n) r
  rcases List.mem_append.mp ha with hlro' | hc'
  · rcases h_not_scr a hlro' with h1 | h2 <;> omega
  · rw [List.mem_singleton.mp hc'] at hb; unfold adderCarry at hb; omega

theorem adderWireBlock_lt {n d r : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hd : d ≤ Nat.clog 2 n) (hr : r < levelAdderCount n d) :
    ∀ w ∈ adderWireBlock n d r, w < totalWires n := by
  have h2r : 2 * r < treeNodeCount n (d - 1) := by unfold levelAdderCount at hr; omega
  have h2r1 : 2 * r + 1 < treeNodeCount n (d - 1) := by unfold levelAdderCount at hr; omega
  have hscr_le : scratchBase n + (n / 2) * n ≤ 2 * n + 2 * n ^ 2 := scratch_end_le hn
  have hr_half : r < n / 2 := lt_of_lt_of_le hr (levelAdderCount_le_half (by omega))
  have hscr_lt_A : scratchBase n + (r + 1) * n ≤ 2 * n + 2 * n ^ 2 := by
    have : (r + 1) * n ≤ (n / 2) * n := Nat.mul_le_mul_right n hr_half
    omega
  intro w hw
  unfold adderWireBlock at hw
  simp only [List.mem_append, List.mem_singleton] at hw
  unfold totalWires
  rcases hw with (((h1 | h2) | h3) | rfl) | h5
  · rcases nodeReg_mem_bounds hn (by omega) h2r w h1 with ⟨_, hlt⟩ | ⟨_, hlt⟩
    · have : levelOutBase n (d - 1 + 1) ≤ scratchBase n := by
        rw [← levelOutBase_clog]; exact levelOutBase_mono (by omega)
      nlinarith
    · nlinarith
  · rcases nodeReg_mem_bounds hn (by omega) h2r1 w h2 with ⟨_, hlt⟩ | ⟨_, hlt⟩
    · have : levelOutBase n (d - 1 + 1) ≤ scratchBase n := by
        rw [← levelOutBase_clog]; exact levelOutBase_mono (by omega)
      nlinarith
    · nlinarith
  · have hout := nodeReg_new_bounds hn hd1 hd hr w h3
    split_ifs at hout with hdk
    · nlinarith
    · have hle := nodeOutOffset_le (n := n) (d := d) (r := r + 1) (by omega)
      have hnext := levelOutBase_succ (n := n) (d := d) hd1
      have hnext_le : levelOutBase n (d + 1) ≤ scratchBase n := by
        rw [← levelOutBase_clog]; exact levelOutBase_mono (by omega)
      nlinarith
  · unfold adderCarry; nlinarith
  · simp only [adderAnc, mem_regRange] at h5
    have hend := adderAnc_end_eq (by omega : 1 ≤ n) r
    nlinarith

theorem adderWireBlock_disjoint {n d r₁ r₂ : ℕ} (hn : 2 ≤ n) (hd1 : 1 ≤ d)
    (hd : d ≤ Nat.clog 2 n) (hr₁ : r₁ < levelAdderCount n d) (hr₂ : r₂ < levelAdderCount n d)
    (hne : r₁ ≠ r₂) :
    ∀ w ∈ adderWireBlock n d r₁, w ∉ adderWireBlock n d r₂ := by
  have h2r₁ : 2 * r₁ < treeNodeCount n (d - 1) := by unfold levelAdderCount at hr₁; omega
  have h2r₁' : 2 * r₁ + 1 < treeNodeCount n (d - 1) := by unfold levelAdderCount at hr₁; omega
  have h2r₂ : 2 * r₂ < treeNodeCount n (d - 1) := by unfold levelAdderCount at hr₂; omega
  have h2r₂' : 2 * r₂ + 1 < treeNodeCount n (d - 1) := by unfold levelAdderCount at hr₂; omega
  have hnd_out : ∀ w ∈ nodeReg n d r₁, w ∉ nodeReg n d r₂ := by
    by_cases hdk : d = Nat.clog 2 n
    · rw [hdk, levelAdderCount_clog hn] at hr₁ hr₂; omega
    · have ha_le := levelAdderCount_le_treeNodeCount (by omega : 1 ≤ n) hd1
      exact nodeReg_disjoint hn (by omega) (lt_of_lt_of_le hr₁ ha_le)
        (lt_of_lt_of_le hr₂ ha_le) hne
  have hscr_disj : ∀ w ∈ adderCarry n r₁ :: adderAnc n r₁,
      w ∉ adderCarry n r₂ :: adderAnc n r₂ := by
    intro w hw1 hw2
    have hb (r : ℕ) (hw : w ∈ adderCarry n r :: adderAnc n r) :
        scratchBase n + r * n ≤ w ∧ w < scratchBase n + (r + 1) * n := by
      have hend := adderAnc_end_eq (by omega : 1 ≤ n) r
      rcases List.mem_cons.mp hw with rfl | ha
      · unfold adderCarry; rw [add_mul, one_mul]; omega
      · simp only [adderAnc, mem_regRange] at ha; omega
    have ⟨a1, b1⟩ := hb r₁ hw1
    have ⟨a2, b2⟩ := hb r₂ hw2
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have : (r₁ + 1) * n ≤ r₂ * n := Nat.mul_le_mul_right n hlt; omega
    · have : (r₂ + 1) * n ≤ r₁ * n := Nat.mul_le_mul_right n hgt; omega
  have hparts (r : ℕ) (hr : r < levelAdderCount n d) (w : ℕ) :
      (w ∈ nodeReg n (d - 1) (2 * r) ++ nodeReg n (d - 1) (2 * r + 1) →
        (4 * n ≤ w ∧ w < levelOutBase n d) ∨
        (2 * n + 2 * n ^ 2 ≤ w ∧ w < 2 * n + 3 * n ^ 2)) ∧
      (w ∈ nodeReg n d r →
        if d = Nat.clog 2 n then 2 * n ≤ w ∧ w < 4 * n
        else levelOutBase n d ≤ w ∧ w < scratchBase n) ∧
      (w ∈ adderCarry n r :: adderAnc n r →
        scratchBase n ≤ w ∧ w < 2 * n + 2 * n ^ 2) := by
    have h2r : 2 * r < treeNodeCount n (d - 1) := by unfold levelAdderCount at hr; omega
    have h2r' : 2 * r + 1 < treeNodeCount n (d - 1) := by unfold levelAdderCount at hr; omega
    refine ⟨fun hw => ?_, fun hw => ?_, fun hw => ?_⟩
    · have hd_eq : d - 1 + 1 = d := by omega
      rcases List.mem_append.mp hw with h1 | h2
      · simpa [hd_eq] using nodeReg_mem_bounds hn (by omega) h2r w h1
      · simpa [hd_eq] using nodeReg_mem_bounds hn (by omega) h2r' w h2
    · have hout := nodeReg_new_bounds hn hd1 hd hr w hw
      split_ifs at hout ⊢ with hdk
      · exact hout
      · have hle := nodeOutOffset_le (n := n) (d := d) (r := r + 1) (by omega)
        have hnext := levelOutBase_succ (n := n) (d := d) hd1
        have hnext_le : levelOutBase n (d + 1) ≤ scratchBase n := by
          rw [← levelOutBase_clog]; exact levelOutBase_mono (by omega)
        omega
    · have hr_half : r < n / 2 := lt_of_lt_of_le hr (levelAdderCount_le_half (by omega))
      have hscr_lt : scratchBase n + (r + 1) * n ≤ 2 * n + 2 * n ^ 2 := by
        have := scratch_end_le hn
        have : (r + 1) * n ≤ (n / 2) * n := Nat.mul_le_mul_right n hr_half
        omega
      have hend := adderAnc_end_eq (by omega : 1 ≤ n) r
      rcases List.mem_cons.mp hw with rfl | ha
      · unfold adderCarry; rw [add_mul, one_mul] at hscr_lt; omega
      · simp only [adderAnc, mem_regRange] at ha; omega
  have hbase_le : levelOutBase n d ≤ scratchBase n := by
    rw [← levelOutBase_clog]; exact levelOutBase_mono hd
  have hscr_ge : 4 * n ≤ scratchBase n := by unfold scratchBase; omega
  have hscr_le : scratchBase n ≤ 2 * n + 2 * n ^ 2 := by have := scratch_end_le hn; omega
  intro w hw1 hw2
  have hclass (r : ℕ) (hw : w ∈ adderWireBlock n d r) :
      w ∈ nodeReg n (d - 1) (2 * r) ++ nodeReg n (d - 1) (2 * r + 1) ∨
      w ∈ nodeReg n d r ∨ w ∈ adderCarry n r :: adderAnc n r := by
    unfold adderWireBlock at hw
    simp only [List.mem_append, List.mem_cons] at hw ⊢
    tauto
  rcases hclass r₁ hw1 with hc1 | ho1 | hs1 <;> rcases hclass r₂ hw2 with hc2 | ho2 | hs2
  · rcases List.mem_append.mp hc1 with h1 | h1 <;> rcases List.mem_append.mp hc2 with h2 | h2
    · exact nodeReg_disjoint hn (by omega) h2r₁ h2r₂ (by omega) w h1 h2
    · exact nodeReg_disjoint hn (by omega) h2r₁ h2r₂' (by omega) w h1 h2
    · exact nodeReg_disjoint hn (by omega) h2r₁' h2r₂ (by omega) w h1 h2
    · exact nodeReg_disjoint hn (by omega) h2r₁' h2r₂' (by omega) w h1 h2
  · have p1 := (hparts r₁ hr₁ w).1 hc1
    have p2 := (hparts r₂ hr₂ w).2.1 ho2
    rcases p1 with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs at p2 <;> omega
  · have p1 := (hparts r₁ hr₁ w).1 hc1
    have p2 := (hparts r₂ hr₂ w).2.2 hs2
    rcases p1 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · have p1 := (hparts r₁ hr₁ w).2.1 ho1
    have p2 := (hparts r₂ hr₂ w).1 hc2
    rcases p2 with ⟨_, _⟩ | ⟨_, _⟩ <;> split_ifs at p1 <;> omega
  · exact hnd_out w ho1 ho2
  · have p1 := (hparts r₁ hr₁ w).2.1 ho1
    have p2 := (hparts r₂ hr₂ w).2.2 hs2
    split_ifs at p1 <;> omega
  · have p1 := (hparts r₁ hr₁ w).2.2 hs1
    have p2 := (hparts r₂ hr₂ w).1 hc2
    rcases p2 with ⟨_, _⟩ | ⟨_, _⟩ <;> omega
  · have p1 := (hparts r₁ hr₁ w).2.2 hs1
    have p2 := (hparts r₂ hr₂ w).2.1 ho2
    split_ifs at p2 <;> omega
  · exact hscr_disj w hs1 hs2


theorem totalWires_eq (n : ℕ) : totalWires n = 2 * n + 3 * n ^ 2 := by rfl

theorem outputReg_eq (n : ℕ) : outputReg n = regRange (2 * n) (2 * n) := by rfl

theorem partialProdReg_eq (n r : ℕ) :
    partialProdReg n r = regRange (2 * n + 2 * n ^ 2 + r * n) n := by rfl

theorem treeNodeStart_eq (d r : ℕ) : treeNodeStart d r = r * 2 ^ d := by rfl

theorem treeNodeSize_le_self (n d r : ℕ) : treeNodeSize n d r ≤ n := by
  unfold treeNodeSize; omega

theorem treeNodeSize_zero {n r : ℕ} (hr : r < n) : treeNodeSize n 0 r = 1 := by
  unfold treeNodeSize; omega

theorem treeNodeSize_root (n : ℕ) : treeNodeSize n (Nat.clog 2 n) 0 = n := by
  have hle : n ≤ 2 ^ Nat.clog 2 n := Nat.le_pow_clog (by omega) n
  unfold treeNodeSize; simp; omega

theorem levelAdderCount_eq_half (n d : ℕ) :
    levelAdderCount n d = treeNodeCount n (d - 1) / 2 := by rfl

theorem levelOutBase_ge_four_mul (n d : ℕ) : 4 * n ≤ levelOutBase n d := by
  unfold levelOutBase; omega

theorem scratchBase_ge_four_mul (n : ℕ) : 4 * n ≤ scratchBase n := by
  unfold scratchBase; omega

theorem adderCarry_eq (n r : ℕ) : adderCarry n r = scratchBase n + r * n := by rfl

theorem adderAnc_eq (n r : ℕ) :
    adderAnc n r = regRange (scratchBase n + r * n + 1) (n - 1) := by rfl

theorem adderWireBlock_eq (n d r : ℕ) :
    adderWireBlock n d r = nodeReg n (d - 1) (2 * r) ++ nodeReg n (d - 1) (2 * r + 1) ++
      nodeReg n d r ++ [adderCarry n r] ++ adderAnc n r := by rfl

theorem nodeReg_zero (n r : ℕ) : nodeReg n 0 r = partialProdReg n r := by rfl

theorem nodeReg_root {n : ℕ} (hn : 2 ≤ n) : nodeReg n (Nat.clog 2 n) 0 = outputReg n := by
  have hk1 : 1 ≤ Nat.clog 2 n := Nat.clog_pos (by omega) (by omega)
  cases hk : Nat.clog 2 n with
  | zero => omega
  | succ k' => simp [nodeReg, ← hk]

theorem nodeReg_pass {n d r : ℕ} (hd1 : 1 ≤ d) (hdk : d ≠ Nat.clog 2 n)
    (hnot : ¬(r < levelAdderCount n d)) :
    nodeReg n d r = nodeReg n (d - 1) (2 * r) := by
  cases d with
  | zero => omega
  | succ d =>
    conv_lhs => unfold nodeReg
    have h1' : ¬(d + 1 = Nat.clog 2 n ∧ r = 0) := fun h => hdk h.1
    simp only [h1', ↓reduceIte, hnot, Nat.add_sub_cancel]

end Papers.arxiv_2604_09847
