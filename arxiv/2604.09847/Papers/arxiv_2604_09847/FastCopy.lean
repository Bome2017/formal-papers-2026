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

public import Papers.arxiv_2604_09847.Circuits
public import Mathlib.Data.Nat.Log
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.List.GetD
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Partial Products, Fast Copying (Algorithm 1), and Partial Products (Algorithm 2)

This module formalizes Sections 2.1–2.3 of Sun and Borissov (`arXiv:2604.09847`):
* Section 2.1 (`subsec:math`): binary partial products `α^{(0, i)} = y_i x`, partial sums
  `α^{(d, r)}` (`eq:DefnAlpha`), bit-length bounds (`< 2 ^ (n + 2 ^ d)`), and the binary-tree
  recurrence (`eq9`).
* Section 2.2 (`subsec:fast_copy`): `fast_copy` (Algorithm 1, `algo:fastcopy`) and **Claim 1**
  (`main.tex:494-496`), producing `n` computational-basis copies of an `n`-qubit register in exact
  depth `Nat.clog 2 n` (`O(log n)`), Toffoli depth `0`, and `n * (n - 1)` `CNOT` gates. We also
  prove `fastCopy_self_compose_ne_zero_n4` witnessing that uncomputing `fast_copy` requires the
  reversed layer schedule `LayeredCircuit.rev` (as in Step 7) rather than repeating `fast_copy`
  in forward order (Step 3 prose, `main.tex:1223`).
* Section 2.3 (`subsec:partial_prod`): `conditional_copy` and `partial_products` (Algorithm 2,
  `algo:itwopowermultiples`), computing all `n` partial products `α^{(0, i)}` in parallel in depth
  `1`, Toffoli depth `1`, and `n ^ 2` Toffoli gates.

## Main definitions

* `Papers.arxiv_2604_09847.partialProd`, `Papers.arxiv_2604_09847.partialSum`,
  `Papers.arxiv_2604_09847.rangePartialSum`: partial products and partial sums.
* `Papers.arxiv_2604_09847.fastCopyCircuit`: Algorithm 1 (`fast_copy`).
* `Papers.arxiv_2604_09847.partialProductsCircuit`: Algorithm 2 (`partial_products`).

## Main results

* `Papers.arxiv_2604_09847.partialSum_recurrence`, `Papers.arxiv_2604_09847.partialSum_lt`,
  `Papers.arxiv_2604_09847.partialSum_root_eq_mul`: Section 2.1 arithmetic identities.
* `Papers.arxiv_2604_09847.claim_fast_copy`: Claim 1 (`main.tex:494-496`).
* `Papers.arxiv_2604_09847.fastCopy_self_compose_ne_zero_n4`: counterexample to forward
  self-uncomputation of `fast_copy` at `n = 4`.
* `Papers.arxiv_2604_09847.partialProductsCircuit_exec`,
  `Papers.arxiv_2604_09847.partialProductsCircuit_counts`: correctness and resource bounds of
  Algorithm 2.
-/

public section

namespace Papers.arxiv_2604_09847

open Cslib.Quantum Cslib.Quantum.GateCode Finset

private theorem getD_eq {α : Type*} (l : List α) (d : α) {i : ℕ} (hi : i < l.length) :
    l.getD i d = l[i] := by
  simp [List.getD_eq_getElem?_getD, hi]

/-! ### Section 2.1: Partial products and partial sums -/

/-- The `i`-th partial product `α^{(0, i)} := y_i x` (`main.tex:291`). -/
def partialProd (x y i : ℕ) : ℕ :=
  if y.testBit i then x else 0

/-- General contiguous partial sum `∑_{k=0}^{len-1} 2 ^ k * α^{(0, lo + k)}`. For `lo = r * 2 ^ d`
and `len = 2 ^ d` this equals `α^{(d, r)}` (`eq:DefnAlpha`); it also handles arbitrary
non-power-of-2 tree subtrees cleanly. -/
def rangePartialSum (x y lo len : ℕ) : ℕ :=
  ∑ k ∈ range len, 2 ^ k * partialProd x y (lo + k)

/-- The partial sum `α^{(d, r)}` of `Eq. (eq:DefnAlpha)` (`main.tex:295-299`). -/
def partialSum (x y d r : ℕ) : ℕ :=
  rangePartialSum x y (r * 2 ^ d) (2 ^ d)

theorem partialProd_testBit (x y i k : ℕ) :
    (partialProd x y i).testBit k = (y.testBit i && x.testBit k) := by
  unfold partialProd
  cases y.testBit i <;> simp

theorem partialProd_lt {n x y : ℕ} (hx : x < 2 ^ n) (i : ℕ) : partialProd x y i < 2 ^ n := by
  unfold partialProd
  split_ifs
  · exact hx
  · positivity

theorem partialSum_zero (x y r : ℕ) : partialSum x y 0 r = partialProd x y r := by
  simp [partialSum, rangePartialSum]

/-- `rangePartialSum` factors as the product of a `len`-bit slice of `y` with `x`. -/
theorem rangePartialSum_eq_mul_slice (x y lo len : ℕ) :
    rangePartialSum x y lo len =
      (∑ k ∈ range len, if y.testBit (lo + k) then 2 ^ k else 0) * x := by
  simp only [rangePartialSum, partialProd, sum_mul]
  refine sum_congr rfl fun k _ => ?_
  cases y.testBit (lo + k) <;> simp

/-- Upper bound `α^{(lo, len)} ≤ (2 ^ len - 1) * (2 ^ n - 1)`. -/
theorem rangePartialSum_le_prod {n x : ℕ} (hx : x < 2 ^ n) (y lo len : ℕ) :
    rangePartialSum x y lo len ≤ (2 ^ len - 1) * (2 ^ n - 1) := by
  rw [rangePartialSum_eq_mul_slice]
  have hslice : (∑ k ∈ range len, if y.testBit (lo + k) then 2 ^ k else 0) ≤ 2 ^ len - 1 := by
    have hsum : (∑ k ∈ range len, 2 ^ k) = 2 ^ len - 1 := by
      induction len with
      | zero => simp
      | succ m ih =>
        rw [sum_range_succ, ih, pow_succ]
        have hpos : 1 ≤ 2 ^ m := Nat.one_le_two_pow
        omega
    rw [← hsum]
    refine sum_le_sum fun k _ => ?_
    split_ifs
    · exact le_rfl
    · exact Nat.zero_le _
  exact Nat.mul_le_mul hslice (by omega)

/-- Bit-length bound (`main.tex:301-303`): `rangePartialSum x y lo len < 2 ^ (n + len)`. -/
theorem rangePartialSum_lt {n x : ℕ} (hx : x < 2 ^ n) (y lo len : ℕ) :
    rangePartialSum x y lo len < 2 ^ (n + len) := by
  have hle := rangePartialSum_le_prod hx y lo len
  have h1 : 1 ≤ 2 ^ len := Nat.one_le_two_pow
  have h2 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hprod : (2 ^ len - 1) * (2 ^ n - 1) < 2 ^ (n + len) := by
    rw [pow_add, mul_comm (2 ^ n)]
    calc (2 ^ len - 1) * (2 ^ n - 1)
        ≤ (2 ^ len - 1) * 2 ^ n := Nat.mul_le_mul_left _ (by omega)
      _ < 2 ^ len * 2 ^ n := Nat.mul_lt_mul_of_pos_right (by omega) (by omega)
  exact lt_of_le_of_lt hle hprod

/-- Upper-bits bound: for `len ≥ 1`, `rangePartialSum x y lo len / 2 ^ n + 1 < 2 ^ len`, so
adding a `1`-bit carry into the upper `len` bits never overflows. -/
theorem rangePartialSum_div_add_one_lt {n x : ℕ} (hx : x < 2 ^ n) (y : ℕ) {lo len : ℕ}
    (hlen : 1 ≤ len) :
    rangePartialSum x y lo len / 2 ^ n + 1 < 2 ^ len := by
  have hle := rangePartialSum_le_prod hx y lo len
  have hpow_n : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  have hpow_l : 2 ≤ 2 ^ len := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ len := Nat.pow_le_pow_right (by omega) hlen
  have hlt : rangePartialSum x y lo len < (2 ^ len - 1) * 2 ^ n := by
    have hstrict : (2 ^ len - 1) * (2 ^ n - 1) < (2 ^ len - 1) * 2 ^ n :=
      Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact lt_of_le_of_lt hle hstrict
  have hdiv : rangePartialSum x y lo len / 2 ^ n < 2 ^ len - 1 :=
    Nat.div_lt_of_lt_mul (by rwa [mul_comm])
  omega

/-- Bit-length bound for `α^{(d, r)}` (`main.tex:301-303`): `α^{(d, r)} < 2 ^ (n + 2 ^ d)`. -/
theorem partialSum_lt {n x : ℕ} (hx : x < 2 ^ n) (y d r : ℕ) :
    partialSum x y d r < 2 ^ (n + 2 ^ d) :=
  rangePartialSum_lt hx y (r * 2 ^ d) (2 ^ d)

/-- Splitting recurrence for contiguous partial sums. -/
theorem rangePartialSum_add (x y lo sL sR : ℕ) :
    rangePartialSum x y lo (sL + sR) =
      rangePartialSum x y lo sL + 2 ^ sL * rangePartialSum x y (lo + sL) sR := by
  simp only [rangePartialSum, sum_range_add, mul_sum]
  congr 1
  refine sum_congr rfl fun k _ => ?_
  rw [pow_add, mul_assoc, add_assoc]

/-- Binary-tree recurrence `Eq. (eq9)` (`main.tex:734`):
`α^{(d + 1, r)} = α^{(d, 2r)} + 2 ^ (2 ^ d) * α^{(d, 2r + 1)}`. -/
theorem partialSum_recurrence (x y d r : ℕ) :
    partialSum x y (d + 1) r =
      partialSum x y d (2 * r) + 2 ^ (2 ^ d) * partialSum x y d (2 * r + 1) := by
  unfold partialSum
  have hpow : 2 ^ (d + 1) = 2 ^ d + 2 ^ d := by rw [pow_succ]; omega
  have h1 : r * 2 ^ (d + 1) = 2 * r * 2 ^ d := by rw [pow_succ]; ring
  have h2 : 2 * r * 2 ^ d + 2 ^ d = (2 * r + 1) * 2 ^ d := by ring
  rw [h1, hpow, rangePartialSum_add, h2]

private theorem sum_testBit_two_pow {n y : ℕ} (hy : y < 2 ^ n) :
    (∑ k ∈ range n, if y.testBit k then 2 ^ k else 0) = y := by
  induction n generalizing y with
  | zero => simp at hy; simp [hy]
  | succ m ih =>
    have hdiv : y / 2 < 2 ^ m := by
      rw [pow_succ'] at hy
      omega
    rw [sum_range_succ']
    have hshift : (∑ k ∈ range m, if y.testBit (k + 1) then 2 ^ (k + 1) else 0) =
        2 * ∑ k ∈ range m, if (y / 2).testBit k then 2 ^ k else 0 := by
      rw [mul_sum]
      refine sum_congr rfl fun k _ => ?_
      rw [Nat.testBit_succ, pow_succ']
      split_ifs <;> ring
    rw [hshift, ih hdiv, pow_zero, Nat.testBit_zero]
    have hmod : y % 2 = 0 ∨ y % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]; omega
    · simp [h1]; omega

/-- `Eq. (Eq1)` (`main.tex:286`): `rangePartialSum x y 0 n = x * y` for `n`-bit `y`. -/
theorem rangePartialSum_full_eq_mul {n x y : ℕ} (hy : y < 2 ^ n) :
    rangePartialSum x y 0 n = x * y := by
  rw [rangePartialSum_eq_mul_slice]
  simp only [zero_add, sum_testBit_two_pow hy, mul_comm]

/-- Root identity (`main.tex:305-306`):
`α^{(k, 0)} = x * y` whenever `y < 2 ^ n` and `n ≤ 2 ^ k`. -/
theorem partialSum_root_eq_mul {n k x y : ℕ} (hy : y < 2 ^ n) (hn : n ≤ 2 ^ k) :
    partialSum x y k 0 = x * y := by
  unfold partialSum
  simp only [zero_mul]
  exact rangePartialSum_full_eq_mul (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by omega) hn))

/-! ### Section 2.2: Fast Copying (Algorithm 1 & Claim 1) -/

/-- Copy register `src` bitwise onto register `dst` using parallel `CNOT`s (`main.tex:492`). -/
def copyRegLayer (src dst : List ℕ) : RevLayer :=
  (src.zip dst).map fun p => RevGate.cnot p.1 p.2

/-- Round `t` of `fast_copy`: in parallel for every `i < 2 ^ t` with `i + 2 ^ t < regs.length`,
copy `regs[i]` onto `regs[i + 2 ^ t]` (`Algorithm 1`, `main.tex:475-479`). -/
def fastCopyRound (regs : List (List ℕ)) (t : ℕ) : RevLayer :=
  (List.range (2 ^ t)).flatMap fun i =>
    if i + 2 ^ t < regs.length then
      copyRegLayer (regs.getD i []) (regs.getD (i + 2 ^ t) [])
    else []

/-- **Algorithm 1 (`fast_copy`, `main.tex:462-490`)**: produces `m = regs.length`
computational-basis copies of `regs[0]` in exact depth `Nat.clog 2 m` (`⌈log₂ m⌉`) and `0`
Toffoli depth. -/
def fastCopyCircuit (regs : List (List ℕ)) : LayeredCircuit :=
  (List.range (Nat.clog 2 regs.length)).map (fastCopyRound regs)

private theorem copyRegLayer_wires (src dst : List ℕ) (hlen : src.length = dst.length) :
    ∀ w ∈ RevLayer.wires (copyRegLayer src dst), w ∈ src ∨ w ∈ dst := by
  induction src generalizing dst with
  | nil => intro w hw; simp [copyRegLayer] at hw
  | cons a as ih =>
    cases dst with
    | nil => simp at hlen
    | cons b bs =>
      intro w hw
      simp only [copyRegLayer, List.zip_cons_cons, List.map_cons, RevLayer.wires_cons,
        RevGate.wires_cnot, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with (rfl | rfl) | hw'
      · exact Or.inr (List.mem_cons_self ..)
      · exact Or.inl (List.mem_cons_self ..)
      · rcases ih bs (Nat.succ.inj hlen) w hw' with h | h
        · exact Or.inl (List.mem_cons_of_mem _ h)
        · exact Or.inr (List.mem_cons_of_mem _ h)

private theorem copyRegLayer_nodup {src dst : List ℕ} (hlen : src.length = dst.length)
    (hsrc : src.Nodup) (hdst : dst.Nodup) (hdisj : ∀ a ∈ src, ∀ b ∈ dst, a ≠ b) :
    (RevLayer.wires (copyRegLayer src dst)).Nodup := by
  induction src generalizing dst with
  | nil => simp [copyRegLayer]
  | cons a as ih =>
    cases dst with
    | nil => simp at hlen
    | cons b bs =>
      rw [List.nodup_cons] at hsrc hdst
      simp only [copyRegLayer, List.zip_cons_cons, List.map_cons, RevLayer.wires_cons,
        RevGate.wires_cnot, List.nodup_append]
      refine ⟨?_, ih (Nat.succ.inj hlen) hsrc.2 hdst.2
        (fun x hx y hy => hdisj x (List.mem_cons_of_mem _ hx) y (List.mem_cons_of_mem _ hy)), ?_⟩
      · simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil,
          and_true, not_false_eq_true]
        exact (hdisj a (List.mem_cons_self ..) b (List.mem_cons_self ..)).symm
      · intro x hx y hy hxy
        subst hxy
        have hy' := copyRegLayer_wires as bs (Nat.succ.inj hlen) x hy
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl
        · rcases hy' with h1 | h2
          · exact hdisj x (List.mem_cons_of_mem _ h1) x (List.mem_cons_self ..) rfl
          · exact hdst.1 h2
        · rcases hy' with h1 | h2
          · exact hsrc.1 h1
          · exact hdisj x (List.mem_cons_self ..) x (List.mem_cons_of_mem _ h2) rfl

private theorem copyRegLayer_length (src dst : List ℕ) (hlen : src.length = dst.length) :
    (copyRegLayer src dst).length = src.length := by
  simp [copyRegLayer, hlen]

private theorem getD_nodup_of_flatten_nodup {regs : List (List ℕ)} (hnd : regs.flatten.Nodup)
    {i : ℕ} (hi : i < regs.length) : (regs.getD i []).Nodup := by
  rw [getD_eq _ _ hi]
  exact (List.nodup_flatten.mp hnd).1 regs[i] (List.getElem_mem hi)

private theorem getD_disjoint_of_flatten_nodup {regs : List (List ℕ)} (hnd : regs.flatten.Nodup)
    {i j : ℕ} (hi : i < regs.length) (hj : j < regs.length) (hne : i ≠ j) :
    ∀ a ∈ regs.getD i [], ∀ b ∈ regs.getD j [], a ≠ b := by
  rw [getD_eq _ _ hi, getD_eq _ _ hj]
  have hpw := (List.nodup_flatten.mp hnd).2
  have hdisj : List.Disjoint regs[i] regs[j] := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact List.pairwise_iff_getElem.mp hpw i j hi hj hlt
    · exact (List.pairwise_iff_getElem.mp hpw j i hj hi hgt).symm
  intro a ha b hb hab
  exact hdisj ha (hab ▸ hb)

theorem fastCopyCircuit_wires_subset (regs : List (List ℕ)) {w : ℕ}
    (hlen : ∀ r ∈ regs, r.length = w) :
    ∀ q ∈ LayeredCircuit.wires (fastCopyCircuit regs), q ∈ regs.flatten := by
  intro q hq
  rw [LayeredCircuit.mem_wires_iff] at hq
  obtain ⟨L, hL, hqL⟩ := hq
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hL
  rw [RevLayer.mem_wires_iff] at hqL
  obtain ⟨g, hg, hqg⟩ := hqL
  rw [fastCopyRound, List.mem_flatMap] at hg
  obtain ⟨i, _, hgi⟩ := hg
  split_ifs at hgi with hlt
  · have hi : i < regs.length := Nat.lt_of_add_right_lt hlt
    have hsrc : (regs.getD i []).length = w := by
      rw [getD_eq regs [] hi]; exact hlen _ (List.getElem_mem hi)
    have hdst : (regs.getD (i + 2 ^ t) []).length = w := by
      rw [getD_eq regs [] hlt]; exact hlen _ (List.getElem_mem hlt)
    have hmem := copyRegLayer_wires _ _ (hsrc.trans hdst.symm) q
      (RevLayer.mem_wires_iff.mpr ⟨g, hgi, hqg⟩)
    rcases hmem with h1 | h2
    · rw [getD_eq regs [] hi] at h1
      exact List.mem_flatten.mpr ⟨regs[i], List.getElem_mem hi, h1⟩
    · rw [getD_eq regs [] hlt] at h2
      exact List.mem_flatten.mpr ⟨regs[i + 2 ^ t], List.getElem_mem hlt, h2⟩
  · simp at hgi

theorem fastCopyCircuit_valid {W w : ℕ} {regs : List (List ℕ)}
    (hlen : ∀ r ∈ regs, r.length = w)
    (hnd : regs.flatten.Nodup)
    (hlt : ∀ q ∈ regs.flatten, q < W) :
    LayeredCircuit.Valid W (fastCopyCircuit regs) := by
  rw [LayeredCircuit.valid_iff]
  intro L hL
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hL
  rw [RevLayer.valid_iff]
  refine ⟨?_, fun q hq => hlt q (fastCopyCircuit_wires_subset regs hlen q
    (LayeredCircuit.mem_wires_iff.mpr ⟨fastCopyRound regs t, hL, hq⟩))⟩
  have hpiece : ∀ (is : List ℕ), is.Nodup → (∀ i ∈ is, i < 2 ^ t) →
      (RevLayer.wires (is.flatMap fun i =>
        if i + 2 ^ t < regs.length then
          copyRegLayer (regs.getD i []) (regs.getD (i + 2 ^ t) [])
        else [])).Nodup := by
    intro is his hlt_is
    induction is with
    | nil => simp
    | cons i is ih =>
      rw [List.nodup_cons] at his
      have hi_lt : i < 2 ^ t := hlt_is i (List.mem_cons_self ..)
      have his_lt : ∀ j ∈ is, j < 2 ^ t := fun j hj => hlt_is j (List.mem_cons_of_mem _ hj)
      rw [List.flatMap_cons, RevLayer.wires_append, List.nodup_append]
      refine ⟨?_, ih his.2 his_lt, ?_⟩
      · split_ifs with hbound
        · have hi_r : i < regs.length := Nat.lt_of_add_right_lt hbound
          have hlen1 : (regs.getD i []).length = w := by
            rw [getD_eq regs [] hi_r]; exact hlen _ (List.getElem_mem hi_r)
          have hlen2 : (regs.getD (i + 2 ^ t) []).length = w := by
            rw [getD_eq regs [] hbound]; exact hlen _ (List.getElem_mem hbound)
          exact copyRegLayer_nodup (hlen1.trans hlen2.symm)
            (getD_nodup_of_flatten_nodup hnd hi_r)
            (getD_nodup_of_flatten_nodup hnd hbound)
            (getD_disjoint_of_flatten_nodup hnd hi_r hbound (by
              have : 0 < 2 ^ t := Nat.two_pow_pos t; omega))
        · simp
      · intro a ha b hb hab
        subst hab
        split_ifs at ha with hbound
        · have hi_r : i < regs.length := Nat.lt_of_add_right_lt hbound
          have hlen1 : (regs.getD i []).length = w := by
            rw [getD_eq regs [] hi_r]; exact hlen _ (List.getElem_mem hi_r)
          have hlen2 : (regs.getD (i + 2 ^ t) []).length = w := by
            rw [getD_eq regs [] hbound]; exact hlen _ (List.getElem_mem hbound)
          have ha_mem := copyRegLayer_wires _ _ (hlen1.trans hlen2.symm) a ha
          rw [RevLayer.mem_wires_iff] at hb
          obtain ⟨g, hg, hag⟩ := hb
          rw [List.mem_flatMap] at hg
          obtain ⟨j, hj, hgj⟩ := hg
          split_ifs at hgj with hj_bound
          · have hj_r : j < regs.length := Nat.lt_of_add_right_lt hj_bound
            have hj_lt : j < 2 ^ t := his_lt j hj
            have hne_ij : i ≠ j := fun h => his.1 (h ▸ hj)
            have hlenj1 : (regs.getD j []).length = w := by
              rw [getD_eq regs [] hj_r]; exact hlen _ (List.getElem_mem hj_r)
            have hlenj2 : (regs.getD (j + 2 ^ t) []).length = w := by
              rw [getD_eq regs [] hj_bound]; exact hlen _ (List.getElem_mem hj_bound)
            have hb_mem := copyRegLayer_wires _ _ (hlenj1.trans hlenj2.symm) a
              (RevLayer.mem_wires_iff.mpr ⟨g, hgj, hag⟩)
            rcases ha_mem with ha1 | ha2 <;> rcases hb_mem with hb1 | hb2
            · exact getD_disjoint_of_flatten_nodup hnd hi_r hj_r hne_ij a ha1 a hb1 rfl
            · exact getD_disjoint_of_flatten_nodup hnd hi_r hj_bound (by omega) a ha1 a hb2 rfl
            · exact getD_disjoint_of_flatten_nodup hnd hbound hj_r (by omega) a ha2 a hb1 rfl
            · exact getD_disjoint_of_flatten_nodup hnd hbound hj_bound (by omega) a ha2 a hb2 rfl
          · simp at hgj
        · simp at ha
  exact hpiece (List.range (2 ^ t)) List.nodup_range (fun i hi => List.mem_range.mp hi)

theorem fastCopyCircuit_depth (regs : List (List ℕ)) :
    LayeredCircuit.depth (fastCopyCircuit regs) = Nat.clog 2 regs.length := by
  have hlen : ∀ (C : LayeredCircuit), LayeredCircuit.depth C = C.length := by
    intro C
    induction C with
    | nil => simp
    | cons L Cs ih => simp [ih]
  rw [hlen, fastCopyCircuit, List.length_map, List.length_range]

theorem fastCopyCircuit_hasToffoli_false (regs : List (List ℕ)) :
    ∀ L ∈ fastCopyCircuit regs, RevLayer.hasToffoli L = false := by
  intro L hL
  obtain ⟨t, _, rfl⟩ := List.mem_map.mp hL
  refine RevLayer.hasToffoli_eq_false_of_forall fun g hg => ?_
  rw [fastCopyRound, List.mem_flatMap] at hg
  obtain ⟨i, _, hgi⟩ := hg
  split_ifs at hgi
  · obtain ⟨p, _, rfl⟩ := List.mem_map.mp hgi; simp
  · simp at hgi

theorem fastCopyCircuit_toffoliDepth (regs : List (List ℕ)) :
    LayeredCircuit.toffoliDepth (fastCopyCircuit regs) = 0 := by
  refine Nat.le_zero.mp (LayeredCircuit.toffoliDepth_le_of_forall_ge fun i hi _ => ?_)
  exact fastCopyCircuit_hasToffoli_false regs _ (List.getElem_mem hi)

theorem fastCopyCircuit_toffoliCount (regs : List (List ℕ)) :
    LayeredCircuit.toffoliCount (fastCopyCircuit regs) = 0 := by
  have hzero (L : RevLayer) (h : RevLayer.hasToffoli L = false) :
      RevLayer.toffoliCount L = 0 := by
    induction L with
    | nil => simp
    | cons g gs ih =>
      simp only [RevLayer.hasToffoli_cons, Bool.or_eq_false_iff] at h
      rw [RevLayer.toffoliCount_cons, h.1, ih h.2]
      rfl
  have hall := fastCopyCircuit_hasToffoli_false regs
  generalize fastCopyCircuit regs = C at hall
  induction C with
  | nil => simp
  | cons L Cs ih =>
    rw [LayeredCircuit.toffoliCount_cons, hzero L (hall L (List.mem_cons_self ..)),
      ih (fun L' hL' => hall L' (List.mem_cons_of_mem _ hL'))]

theorem fastCopyCircuit_gateCount {w : ℕ} {regs : List (List ℕ)}
    (hlen : ∀ r ∈ regs, r.length = w) :
    LayeredCircuit.gateCount (fastCopyCircuit regs) = (regs.length - 1) * w := by
  have hgc_eq : ∀ (C : LayeredCircuit), LayeredCircuit.gateCount C = (C.map List.length).sum := by
    intro C
    induction C with
    | nil => simp
    | cons L Cs ih => simp [ih]
  have hround_len (t : ℕ) :
      (fastCopyRound regs t).length =
        (min (2 ^ t) (regs.length - 2 ^ t)) * w := by
    have hsum : ∀ (k : ℕ),
        ((List.range k).flatMap fun i =>
          if i + 2 ^ t < regs.length then
            copyRegLayer (regs.getD i []) (regs.getD (i + 2 ^ t) [])
          else []).length = min k (regs.length - 2 ^ t) * w := by
      intro k
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, ih, List.flatMap_singleton]
        split_ifs with hlt
        · have hk : k < regs.length := Nat.lt_of_add_right_lt hlt
          have h1 : (regs.getD k []).length = w := by
            rw [getD_eq regs [] hk]; exact hlen _ (List.getElem_mem hk)
          have h2 : (regs.getD (k + 2 ^ t) []).length = w := by
            rw [getD_eq regs [] hlt]; exact hlen _ (List.getElem_mem hlt)
          rw [copyRegLayer_length _ _ (h1.trans h2.symm), h1]
          have hmin1 : min (k + 1) (regs.length - 2 ^ t) = k + 1 := by omega
          have hmin2 : min k (regs.length - 2 ^ t) = k := by omega
          rw [hmin1, hmin2]; ring
        · simp only [List.length_nil, add_zero]
          have hmin : min (k + 1) (regs.length - 2 ^ t) = min k (regs.length - 2 ^ t) := by omega
          rw [hmin]
    exact hsum (2 ^ t)
  have hgeom (m k : ℕ) :
      ((List.range k).map fun t => min (2 ^ t) (m - 2 ^ t)).sum = min (2 ^ k - 1) (m - 1) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih, List.map_singleton,
        List.sum_singleton, pow_succ]
      have hpos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
  rw [hgc_eq, fastCopyCircuit, List.map_map]
  have hmap : ((List.range (Nat.clog 2 regs.length)).map (List.length ∘ fastCopyRound regs)) =
      ((List.range (Nat.clog 2 regs.length)).map fun t =>
        min (2 ^ t) (regs.length - 2 ^ t) * w) :=
    List.map_congr_left fun t _ => hround_len t
  rw [hmap]
  have hmul : ∀ (ls : List ℕ), (ls.map (· * w)).sum = ls.sum * w := by
    intro ls
    induction ls with
    | nil => simp
    | cons a as ih => simp [ih, add_mul]
  have hmap2 : ((List.range (Nat.clog 2 regs.length)).map fun t =>
      min (2 ^ t) (regs.length - 2 ^ t) * w) =
      (((List.range (Nat.clog 2 regs.length)).map fun t =>
        min (2 ^ t) (regs.length - 2 ^ t)).map (· * w)) := by
    rw [List.map_map]; rfl
  rw [hmap2, hmul, hgeom]
  cases hn : regs.length with
  | zero => simp
  | succ m =>
    have hpow : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by omega) (m + 1)
    have hmin : min (2 ^ Nat.clog 2 (m + 1) - 1) (m + 1 - 1) = m := by omega
    rw [hmin]
    simp

private theorem exec_fastCopy_prefix {W w : ℕ} {regs : List (List ℕ)}
    (hlen : ∀ r ∈ regs, r.length = w)
    (hnd : regs.flatten.Nodup)
    (hlt : ∀ q ∈ regs.flatten, q < W)
    (hpos : 0 < regs.length)
    (x : Fin W → Bool)
    (hzero : ∀ j (hj : j < regs.length), 0 < j → ∀ q ∈ regs[j], readBit x q = false)
    (k : ℕ) (hk : k ≤ Nat.clog 2 regs.length) :
    let y := LayeredCircuit.exec ((List.range k).map (fastCopyRound regs)) x
    (∀ j (hj : j < regs.length), j < 2 ^ k → ∀ b < w,
      readBit y (regs[j].getD b 0) = readBit x (regs[0].getD b 0)) ∧
    (∀ j (hj : j < regs.length), 2 ^ k ≤ j → ∀ q ∈ regs[j], readBit y q = false) ∧
    (∀ q, q ∉ regs.flatten → readBit y q = readBit x q) := by
  induction k with
  | zero =>
    refine ⟨?_, ?_, ?_⟩
    · intro j hj hj1 b _
      have hj0 : j = 0 := by omega
      subst hj0
      simp [LayeredCircuit.exec_nil]
    · intro j hj hj1 q hq
      simpa [LayeredCircuit.exec_nil] using hzero j hj (by omega) q hq
    · intro q _
      simp [LayeredCircuit.exec_nil]
  | succ k ih =>
    obtain ⟨ih_filled, ih_zero, ih_out⟩ := ih (Nat.le_of_succ_le hk)
    set yk := LayeredCircuit.exec ((List.range k).map (fastCopyRound regs)) x
    have hvalid_k : RevLayer.Valid W (fastCopyRound regs k) := by
      have hmem : fastCopyRound regs k ∈ fastCopyCircuit regs :=
        List.mem_map.mpr ⟨k, List.mem_range.mpr (by omega), rfl⟩
      exact (fastCopyCircuit_valid hlen hnd hlt).mem hmem
    have hstep : LayeredCircuit.exec ((List.range (k + 1)).map (fastCopyRound regs)) x =
        LayeredCircuit.exec [fastCopyRound regs k] yk := by
      rw [List.range_succ, List.map_append, List.map_singleton, LayeredCircuit.exec_append]
    rw [hstep]
    have hmem_gate {i b : ℕ} (hi_pow : i < 2 ^ k) (hi_dst : i + 2 ^ k < regs.length) (hb : b < w) :
        RevGate.cnot ((regs[i]'(Nat.lt_of_add_right_lt hi_dst)).getD b 0)
          (regs[i + 2 ^ k].getD b 0) ∈ fastCopyRound regs k := by
      have hi_r : i < regs.length := Nat.lt_of_add_right_lt hi_dst
      rw [fastCopyRound, List.mem_flatMap]
      refine ⟨i, List.mem_range.mpr hi_pow, ?_⟩
      simp only [hi_dst, ↓reduceIte, copyRegLayer, List.mem_map]
      have h1 : (regs.getD i []).length = w := by
        rw [getD_eq regs [] hi_r]; exact hlen _ (List.getElem_mem hi_r)
      have h2 : (regs.getD (i + 2 ^ k) []).length = w := by
        rw [getD_eq regs [] hi_dst]; exact hlen _ (List.getElem_mem hi_dst)
      refine ⟨((regs.getD i []).getD b 0, (regs.getD (i + 2 ^ k) []).getD b 0), ?_, ?_⟩
      · have hlen_zip : ((regs.getD i []).zip (regs.getD (i + 2 ^ k) [])).length = w := by
          rw [List.length_zip, h1, h2, min_self]
        have hb_zip : b < ((regs.getD i []).zip (regs.getD (i + 2 ^ k) [])).length := by omega
        have hget : ((regs.getD i []).zip (regs.getD (i + 2 ^ k) []))[b]'hb_zip =
            ((regs.getD i []).getD b 0, (regs.getD (i + 2 ^ k) []).getD b 0) := by
          rw [List.getElem_zip, getD_eq (regs.getD i []) 0 (by omega),
            getD_eq (regs.getD (i + 2 ^ k) []) 0 (by omega)]
        rw [← hget]
        exact List.getElem_mem hb_zip
      · rw [getD_eq regs [] hi_r, getD_eq regs [] hi_dst]
    have htarg_mem {g : RevGate} (hg : g ∈ fastCopyRound regs k) :
        ∃ i, i < 2 ^ k ∧ ∃ hbound : i + 2 ^ k < regs.length, g.target ∈ regs[i + 2 ^ k] := by
      rw [fastCopyRound, List.mem_flatMap] at hg
      obtain ⟨i, hi, hgi⟩ := hg
      split_ifs at hgi with hbound
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hgi
        have hp2 := (List.of_mem_zip hp).2
        rw [getD_eq regs [] hbound] at hp2
        exact ⟨i, List.mem_range.mp hi, hbound, by rw [RevGate.target_cnot]; exact hp2⟩
      · simp at hgi
    refine ⟨?_, ?_, ?_⟩
    · intro j hj hj_pow b hb
      by_cases hlow : j < 2 ^ k
      · have hne : ∀ g ∈ fastCopyRound regs k, g.target ≠ regs[j].getD b 0 := by
          intro g hg heq
          obtain ⟨i, hi_pow, hi_dst, hmem⟩ := htarg_mem hg
          have hlen_j : regs[j].length = w := hlen _ (List.getElem_mem hj)
          have hmem_j : regs[j].getD b 0 ∈ regs[j] := by
            rw [getD_eq _ _ (by omega)]; exact List.getElem_mem (by omega)
          have hdisj := getD_disjoint_of_flatten_nodup hnd hi_dst hj (by omega)
          rw [getD_eq _ _ hi_dst, getD_eq _ _ hj] at hdisj
          exact hdisj _ hmem _ hmem_j heq
        rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne hne]
        exact ih_filled j hj hlow b hb
      · have hi_pow : j - 2 ^ k < 2 ^ k := by rw [pow_succ] at hj_pow; omega
        have hi_eq : j - 2 ^ k + 2 ^ k = j := by omega
        have hgate := hmem_gate hi_pow (hi_eq.symm ▸ hj) hb
        have hread := LayeredCircuit.readBit_exec_singleton_of_mem hvalid_k hgate yk
        simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
          Bool.and_true] at hread
        have hlen_j : regs[j].length = w := hlen _ (List.getElem_mem hj)
        have hmem_j : regs[j].getD b 0 ∈ regs[j] := by
          rw [getD_eq _ _ (by omega)]; exact List.getElem_mem (by omega)
        have hdst_zero : readBit yk (regs[j].getD b 0) = false :=
          ih_zero j hj (by omega) _ hmem_j
        have hsrc_val : readBit yk ((regs[j - 2 ^ k]'(by omega)).getD b 0) =
            readBit x (regs[0].getD b 0) :=
          ih_filled (j - 2 ^ k) (by omega) hi_pow b hb
        have heq_reg : regs[j - 2 ^ k + 2 ^ k]'(hi_eq.symm ▸ hj) = regs[j] := by
          congr 1
        rw [heq_reg] at hread
        rw [hread, hdst_zero, hsrc_val, Bool.false_xor]
    · intro j hj hj_ge q hq
      have hne : ∀ g ∈ fastCopyRound regs k, g.target ≠ q := by
        intro g hg heq
        obtain ⟨i, hi_pow, hi_dst, hmem⟩ := htarg_mem hg
        have hdisj := getD_disjoint_of_flatten_nodup hnd hi_dst hj
          (by rw [pow_succ] at hj_ge; omega)
        rw [getD_eq _ _ hi_dst, getD_eq _ _ hj] at hdisj
        exact hdisj _ hmem _ hq heq
      rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne hne]
      exact ih_zero j hj (by rw [pow_succ] at hj_ge; omega) q hq
    · intro q hq
      have hne : ∀ g ∈ fastCopyRound regs k, g.target ≠ q := by
        intro g hg heq
        obtain ⟨i, _, hi_dst, hmem⟩ := htarg_mem hg
        exact hq (List.mem_flatten.mpr ⟨regs[i + 2 ^ k], List.getElem_mem hi_dst, heq ▸ hmem⟩)
      rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne hne]
      exact ih_out q hq

/-- **Basis-state correctness of Algorithm 1 (`fast_copy`)**: copies `regs[0]` onto all `regs[j]`
(`0 ≤ j < regs.length`) while leaving all wires outside `regs.flatten` unchanged. -/
theorem fastCopyCircuit_exec {W w : ℕ} {regs : List (List ℕ)}
    (hlen : ∀ r ∈ regs, r.length = w)
    (hnd : regs.flatten.Nodup)
    (hlt : ∀ q ∈ regs.flatten, q < W)
    (hpos : 0 < regs.length)
    (x : Fin W → Bool)
    (hzero : ∀ j (hj : j < regs.length), 0 < j → ∀ q ∈ regs[j], readBit x q = false) :
    (∀ j (hj : j < regs.length), ∀ (b : ℕ) (_hb : b < w),
      readBit (LayeredCircuit.exec (fastCopyCircuit regs) x) (regs[j].getD b 0) =
        readBit x (regs[0].getD b 0)) ∧
    (∀ q, q ∉ regs.flatten →
      readBit (LayeredCircuit.exec (fastCopyCircuit regs) x) q = readBit x q) := by
  have h := exec_fastCopy_prefix hlen hnd hlt hpos x hzero (Nat.clog 2 regs.length) le_rfl
  refine ⟨fun j hj b hb => ?_, h.2.2⟩
  have hlt_pow : j < 2 ^ Nat.clog 2 regs.length :=
    lt_of_lt_of_le hj (Nat.le_pow_clog (by omega) regs.length)
  exact h.1 j hj hlt_pow b hb

/-- Standard layout of `n` contiguous `n`-qubit registers for `fast_copy` (Claim 1). -/
def fastCopyRegs (base n : ℕ) : List (List ℕ) :=
  (List.range n).map fun i => regRange (base + i * n) n

theorem fastCopyRegs_length (base n : ℕ) : (fastCopyRegs base n).length = n := by
  simp [fastCopyRegs]

theorem fastCopyRegs_elem_length (base n : ℕ) : ∀ r ∈ fastCopyRegs base n, r.length = n := by
  intro r hr
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hr
  exact length_regRange _ _

theorem fastCopyRegs_flatten (base n : ℕ) :
    (fastCopyRegs base n).flatten = regRange base (n * n) := by
  have h (m : ℕ) : ((List.range m).map fun i => regRange (base + i * n) n).flatten =
      regRange base (m * n) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [List.range_succ, List.map_append, List.flatten_append, ih, List.map_singleton,
        List.flatten_singleton, Nat.succ_mul, regRange_append]
  exact h n

/-- **Claim 1 (`main.tex:494-496`)**: Algorithm 1 (`fast_copy`) produces `n` computational-basis
copies of an `n`-qubit register `|x⟩` in exact depth `Nat.clog 2 n` (`O(log n)`), `0` Toffoli
depth, and `n * (n - 1)` `CNOT` gates. -/
theorem claim_fast_copy (n : ℕ) (hn : 0 < n) (x : Fin (n * n) → Bool)
    (hzero : ∀ j : ℕ, 1 ≤ j → j < n → ∀ b < n, readBit x (j * n + b) = false) :
    let regs := fastCopyRegs 0 n
    let C := fastCopyCircuit regs
    LayeredCircuit.Valid (n * n) C ∧
    LayeredCircuit.depth C = Nat.clog 2 n ∧
    LayeredCircuit.toffoliDepth C = 0 ∧
    LayeredCircuit.gateCount C = n * (n - 1) ∧
    (LayeredCircuit.toCircuit (n * n) C).eval (ket x) =
      ket (fun q : Fin (n * n) => x ⟨q.val % n, by
        have hlt : q.val % n < n := Nat.mod_lt _ hn
        exact lt_of_lt_of_le hlt (Nat.le_mul_of_pos_left n hn)⟩) := by
  intro regs C
  have hlen : ∀ r ∈ regs, r.length = n := fastCopyRegs_elem_length 0 n
  have hflat : regs.flatten = regRange 0 (n * n) := fastCopyRegs_flatten 0 n
  have hnd : regs.flatten.Nodup := hflat ▸ nodup_regRange 0 (n * n)
  have hlt : ∀ q ∈ regs.flatten, q < n * n := by
    intro q hq
    rw [hflat, mem_regRange] at hq
    omega
  have hvalid : LayeredCircuit.Valid (n * n) C := fastCopyCircuit_valid hlen hnd hlt
  have hdepth : LayeredCircuit.depth C = Nat.clog 2 n := by
    rw [fastCopyCircuit_depth, fastCopyRegs_length]
  have htd : LayeredCircuit.toffoliDepth C = 0 := fastCopyCircuit_toffoliDepth regs
  have hgc : LayeredCircuit.gateCount C = n * (n - 1) := by
    rw [fastCopyCircuit_gateCount hlen, fastCopyRegs_length, mul_comm]
  have hzero' : ∀ j (hj : j < regs.length), 0 < j → ∀ q ∈ regs[j], readBit x q = false := by
    intro j hj hjpos q hq
    have hjn : j < n := by rwa [fastCopyRegs_length] at hj
    have hreg : regs[j] = regRange (0 + j * n) n := by simp [regs, fastCopyRegs]
    rw [hreg, mem_regRange] at hq
    have hq_eq : q = j * n + (q - j * n) := by omega
    rw [hq_eq]
    exact hzero j (by omega) hjn (q - j * n) (by omega)
  have hexec := (fastCopyCircuit_exec hlen hnd hlt (by rw [fastCopyRegs_length]; exact hn)
    x hzero').1
  refine ⟨hvalid, hdepth, htd, hgc, ?_⟩
  rw [hvalid.eval_ket]
  congr 1
  apply funext_readBit
  intro q
  by_cases hq : q < n * n
  · set j := q / n
    set b := q % n
    have hb : b < n := Nat.mod_lt q hn
    have hj : j < n := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hj_len : j < regs.length := by rwa [fastCopyRegs_length]
    have hreg_j : regs[j].getD b 0 = q := by
      have hreg : regs[j] = regRange (0 + j * n) n := by simp [regs, fastCopyRegs]
      rw [hreg, getD_eq _ _ (by simp [hb]), getElem_regRange]
      have hdm := Nat.div_add_mod q n
      have hmul : j * n + b = q := by rw [mul_comm]; exact hdm
      omega
    have hreg_0 : (regs[0]'(by rw [fastCopyRegs_length]; exact hn)).getD b 0 = b := by
      have hreg : regs[0]'(by rw [fastCopyRegs_length]; exact hn) = regRange (0 + 0 * n) n := by
        simp [regs, fastCopyRegs]
      rw [hreg, getD_eq _ _ (by simp [hb]), getElem_regRange]
      omega
    have hbit := hexec j hj_len b hb
    rw [hreg_j, hreg_0] at hbit
    rw [hbit, readBit_of_lt _ hq, readBit_of_lt _ (lt_of_lt_of_le hb (Nat.le_mul_of_pos_left n hn))]
  · rw [readBit_of_le _ (not_lt.mp hq), readBit_of_le _ (not_lt.mp hq)]

/-- **Formalization note witness (`main.tex:1223`, Step 3)**: applying `fast_copy` twice in the
same forward order fails to uncompute register `3` for `n = 4` (on input `x = 1`, bit `0` of
register `3` remains `true`), whereas `C ++ C.rev` (reversing layer order, as in Step 7) always
restores all copied registers to `|0⟩` (`LayeredCircuit.Valid.exec_rev_exec`). -/
theorem fastCopy_self_compose_ne_zero_n4 :
    let regs := fastCopyRegs 0 4
    let C := fastCopyCircuit regs
    let x : Fin 16 → Bool := fun i => decide (i.val = 0)
    readBit (LayeredCircuit.exec (C ++ C) x) 12 = true := by
  intro regs C x
  have hlen : ∀ r ∈ regs, r.length = 4 := fastCopyRegs_elem_length 0 4
  have hflat : regs.flatten = regRange 0 16 := fastCopyRegs_flatten 0 4
  have hnd : regs.flatten.Nodup := hflat ▸ nodup_regRange 0 16
  have hlt : ∀ q ∈ regs.flatten, q < 16 := fun q hq => by rw [hflat, mem_regRange] at hq; omega
  have hvalid : LayeredCircuit.Valid 16 C := fastCopyCircuit_valid hlen hnd hlt
  have hzero : ∀ j (hj : j < regs.length), 0 < j → ∀ q ∈ regs[j], readBit x q = false := by
    intro j hj hjpos q hq
    have hj4 : j < 4 := by simpa [regs, fastCopyRegs] using hj
    have hreg : regs[j]'hj = regRange (0 + j * 4) 4 := by
      simp [regs, fastCopyRegs]
    rw [hreg, mem_regRange] at hq
    rw [readBit_of_lt _ (by omega)]
    simp only [x, decide_eq_false_iff_not]
    omega
  set y := LayeredCircuit.exec C x
  have hy := (fastCopyCircuit_exec hlen hnd hlt (by simp [regs, fastCopyRegs]) x hzero).1
  have hregs0 : (regs[0]'(by simp [regs, fastCopyRegs])).getD 0 0 = 0 := by
    simp [regs, fastCopyRegs]
  have hregs1 : (regs[1]'(by simp [regs, fastCopyRegs])).getD 0 0 = 4 := by
    simp [regs, fastCopyRegs]
  have hregs3 : (regs[3]'(by simp [regs, fastCopyRegs])).getD 0 0 = 12 := by
    simp [regs, fastCopyRegs]
  have hx0 : readBit x 0 = true := by rw [readBit_of_lt _ (by omega)]; rfl
  have hy0 : readBit y 0 = true := by
    have h := hy 0 (by simp [regs, fastCopyRegs]) 0 (by omega)
    rwa [hregs0, hx0] at h
  have hy4 : readBit y 4 = true := by
    have h := hy 1 (by simp [regs, fastCopyRegs]) 0 (by omega)
    rwa [hregs1, hregs0, hx0] at h
  have hy12 : readBit y 12 = true := by
    have h := hy 3 (by simp [regs, fastCopyRegs]) 0 (by omega)
    rwa [hregs3, hregs0, hx0] at h
  have hC_eq : C = [fastCopyRound regs 0, fastCopyRound regs 1] := by
    have hclog : Nat.clog 2 regs.length = 2 := by
      rw [fastCopyRegs_length]
      decide
    simp [C, fastCopyCircuit, hclog, List.range_succ]
  have hL0 : RevLayer.Valid 16 (fastCopyRound regs 0) :=
    hvalid.mem (by rw [hC_eq]; exact List.mem_cons_self ..)
  have hL1 : RevLayer.Valid 16 (fastCopyRound regs 1) :=
    hvalid.mem (by rw [hC_eq]; exact List.mem_cons_of_mem _ (List.mem_cons_self ..))
  have hg0 : RevGate.cnot 0 4 ∈ fastCopyRound regs 0 := by
    simp [fastCopyRound, regs, fastCopyRegs, copyRegLayer]
  have hne0_12 : ∀ g ∈ fastCopyRound regs 0, g.target ≠ 12 := by
    intro g hg
    have h0 : fastCopyRound regs 0 =
        [RevGate.cnot 0 4, RevGate.cnot 1 5, RevGate.cnot 2 6, RevGate.cnot 3 7] := by
      simp [fastCopyRound, regs, fastCopyRegs, copyRegLayer]
    rw [h0] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> simp
  have hg1 : RevGate.cnot 4 12 ∈ fastCopyRound regs 1 := by
    simp [fastCopyRound, regs, fastCopyRegs, copyRegLayer, List.range_succ]
  rw [LayeredCircuit.exec_append]
  change readBit (LayeredCircuit.exec C y) 12 = true
  rw [hC_eq, LayeredCircuit.exec_cons, LayeredCircuit.exec_cons, LayeredCircuit.exec_nil]
  set z := LayeredCircuit.exec [fastCopyRound regs 0] y
  have hz4 : readBit z 4 = false := by
    have hr := LayeredCircuit.readBit_exec_singleton_of_mem hL0 hg0 y
    simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
      Bool.and_true, hy4, hy0] at hr
    exact hr
  have hz12 : readBit z 12 = true := by
    rw [LayeredCircuit.readBit_exec_singleton_of_forall_ne hne0_12 y, hy12]
  have hfin := LayeredCircuit.readBit_exec_singleton_of_mem hL1 hg1 z
  simp only [RevGate.target_cnot, RevGate.controls_cnot, List.all_cons, List.all_nil,
    Bool.and_true, hz4, hz12] at hfin
  exact hfin

/-! ### Section 2.3: Conditional Copying and Partial Products (Algorithm 2) -/

/-- `conditional_copy` (`main.tex:581-591`): bitwise Toffoli gates computing `α^{(0, i)} = y_i x`
from indicator register `yReg` (`|y_i⟩^{⊗ n}`) and control register `xReg` (`|x⟩`) into
`outReg`. -/
def conditionalCopyLayer (yReg xReg outReg : List ℕ) : RevLayer :=
  ((yReg.zip xReg).zip outReg).map fun ((yc, xc), oc) => RevGate.toffoli yc xc oc

/-- **Algorithm 2 (`partial_products`, `main.tex:662-678`)**: applies `conditional_copy(i)` in
parallel across all `i = 0, …, n - 1` in a single Toffoli layer (`depth = 1`, `toffoliDepth = 1`),
using `yCopies[k][i]` as the `k`-th copy of bit `y_i` (`main.tex:512`). -/
def partialProductsCircuit (n : ℕ) (yCopies xCopies outRegs : List (List ℕ)) : LayeredCircuit :=
  [(List.range n).flatMap fun i =>
    conditionalCopyLayer
      ((List.range n).map fun k => (yCopies.getD k []).getD i 0)
      (xCopies.getD i [])
      (outRegs.getD i [])]

theorem partialProductsCircuit_depth (n : ℕ) (yCopies xCopies outRegs : List (List ℕ)) :
    LayeredCircuit.depth (partialProductsCircuit n yCopies xCopies outRegs) = 1 := by
  simp [partialProductsCircuit]

theorem partialProductsCircuit_toffoliDepth {n : ℕ} (hn : 0 < n)
    (yCopies xCopies outRegs : List (List ℕ))
    (hxlen : ∀ r ∈ xCopies, r.length = n) (hx : xCopies.length = n)
    (holen : ∀ r ∈ outRegs, r.length = n) (ho : outRegs.length = n) :
    LayeredCircuit.toffoliDepth (partialProductsCircuit n yCopies xCopies outRegs) = 1 := by
  have hmem0 : 0 ∈ List.range n := List.mem_range.mpr hn
  have hnonempty :
      RevLayer.hasToffoli ((List.range n).flatMap fun i =>
        conditionalCopyLayer
          ((List.range n).map fun k => (yCopies.getD k []).getD i 0)
          (xCopies.getD i [])
          (outRegs.getD i [])) = true := by
    have hx0 : (xCopies.getD 0 []).length = n := by
      rw [getD_eq xCopies [] (by omega)]; exact hxlen _ (List.getElem_mem _)
    have ho0 : (outRegs.getD 0 []).length = n := by
      rw [getD_eq outRegs [] (by omega)]; exact holen _ (List.getElem_mem _)
    have hgate : RevGate.toffoli ((yCopies.getD 0 []).getD 0 0)
        ((xCopies.getD 0 []).getD 0 0) ((outRegs.getD 0 []).getD 0 0) ∈
        (List.range n).flatMap fun i =>
          conditionalCopyLayer
            ((List.range n).map fun k => (yCopies.getD k []).getD i 0)
            (xCopies.getD i [])
            (outRegs.getD i []) := by
      rw [List.mem_flatMap]
      refine ⟨0, hmem0, ?_⟩
      simp only [conditionalCopyLayer, List.mem_map]
      have hzlen : ((((List.range n).map fun k => (yCopies.getD k []).getD 0 0).zip
          (xCopies.getD 0 [])).zip (outRegs.getD 0 [])).length = n := by
        rw [List.length_zip, List.length_zip, List.length_map, List.length_range, hx0, ho0]
        simp
      refine ⟨(((yCopies.getD 0 []).getD 0 0, (xCopies.getD 0 []).getD 0 0),
          (outRegs.getD 0 []).getD 0 0), ?_, rfl⟩
      have h0z : 0 < ((((List.range n).map fun k => (yCopies.getD k []).getD 0 0).zip
          (xCopies.getD 0 [])).zip (outRegs.getD 0 [])).length := by omega
      have hget : ((((List.range n).map fun k => (yCopies.getD k []).getD 0 0).zip
          (xCopies.getD 0 [])).zip (outRegs.getD 0 []))[0]'h0z =
          (((yCopies.getD 0 []).getD 0 0, (xCopies.getD 0 []).getD 0 0),
            (outRegs.getD 0 []).getD 0 0) := by
        simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
        rw [getD_eq (xCopies.getD 0 []) 0 (by omega), getD_eq (outRegs.getD 0 []) 0 (by omega)]
      rw [← hget]
      exact List.getElem_mem h0z
    have hhas : ∀ (L : RevLayer), ∀ g ∈ L, g.isToffoli = true → RevLayer.hasToffoli L = true := by
      intro L
      induction L with
      | nil => intro g hg; simp at hg
      | cons g' gs ih =>
        intro g hg ht
        rw [RevLayer.hasToffoli_cons]
        rcases List.mem_cons.mp hg with rfl | hg'
        · simp [ht]
        · simp [ih g hg' ht]
    exact hhas _ _ hgate (RevGate.isToffoli_toffoli _ _ _)
  rw [partialProductsCircuit, LayeredCircuit.toffoliDepth_cons, hnonempty]
  simp

theorem partialProductsCircuit_counts {n : ℕ} {yCopies xCopies outRegs : List (List ℕ)}
    (hxlen : ∀ r ∈ xCopies, r.length = n) (hx : xCopies.length = n)
    (holen : ∀ r ∈ outRegs, r.length = n) (ho : outRegs.length = n) :
    LayeredCircuit.gateCount (partialProductsCircuit n yCopies xCopies outRegs) = n * n ∧
    LayeredCircuit.toffoliCount (partialProductsCircuit n yCopies xCopies outRegs) = n * n := by
  have hpiece (i : ℕ) (hi : i < n) :
      (conditionalCopyLayer
        ((List.range n).map fun k => (yCopies.getD k []).getD i 0)
        (xCopies.getD i []) (outRegs.getD i [])).length = n ∧
      RevLayer.toffoliCount (conditionalCopyLayer
        ((List.range n).map fun k => (yCopies.getD k []).getD i 0)
        (xCopies.getD i []) (outRegs.getD i [])) = n := by
    have hxi : (xCopies.getD i []).length = n := by
      rw [getD_eq xCopies [] (by omega)]; exact hxlen _ (List.getElem_mem _)
    have hoi : (outRegs.getD i []).length = n := by
      rw [getD_eq outRegs [] (by omega)]; exact holen _ (List.getElem_mem _)
    have hlen : (conditionalCopyLayer
        ((List.range n).map fun k => (yCopies.getD k []).getD i 0)
        (xCopies.getD i []) (outRegs.getD i [])).length = n := by
      rw [conditionalCopyLayer, List.length_map, List.length_zip, List.length_zip,
        List.length_map, List.length_range, hxi, hoi]
      simp
    have htc : ∀ (L : RevLayer), (∀ g ∈ L, g.isToffoli = true) →
        RevLayer.toffoliCount L = L.length := by
      intro L hL
      induction L with
      | nil => simp
      | cons g gs ih =>
        rw [RevLayer.toffoliCount_cons, hL g (List.mem_cons_self ..),
          ih (fun g' hg' => hL g' (List.mem_cons_of_mem _ hg')), List.length_cons]
        simp; omega
    refine ⟨hlen, ?_⟩
    rw [htc _ (fun g hg => by obtain ⟨_, _, rfl⟩ := List.mem_map.mp hg; simp), hlen]
  have hsum : ∀ (m : ℕ), m ≤ n →
      ((List.range m).flatMap fun i =>
        conditionalCopyLayer
          ((List.range n).map fun k => (yCopies.getD k []).getD i 0)
          (xCopies.getD i []) (outRegs.getD i [])).length = m * n ∧
      RevLayer.toffoliCount ((List.range m).flatMap fun i =>
        conditionalCopyLayer
          ((List.range n).map fun k => (yCopies.getD k []).getD i 0)
          (xCopies.getD i []) (outRegs.getD i [])) = m * n := by
    intro m hm
    induction m with
    | zero => simp
    | succ m ih =>
      obtain ⟨ih1, ih2⟩ := ih (by omega)
      obtain ⟨h1, h2⟩ := hpiece m (by omega)
      rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, List.length_append,
        RevLayer.toffoliCount_append, ih1, ih2, h1, h2]
      exact ⟨by ring, by ring⟩
  obtain ⟨h1, h2⟩ := hsum n le_rfl
  exact ⟨by simpa [partialProductsCircuit] using h1, by simpa [partialProductsCircuit] using h2⟩

theorem partialProductsCircuit_wires_subset {n : ℕ} {yCopies xCopies outRegs : List (List ℕ)}
    (hylen : ∀ r ∈ yCopies, r.length = n) (hy : yCopies.length = n)
    (hx : xCopies.length = n) (ho : outRegs.length = n) :
    ∀ q ∈ LayeredCircuit.wires (partialProductsCircuit n yCopies xCopies outRegs),
      q ∈ yCopies.flatten ++ xCopies.flatten ++ outRegs.flatten := by
  intro q hq
  rw [LayeredCircuit.mem_wires_iff] at hq
  obtain ⟨L, hL, hqL⟩ := hq
  obtain rfl := List.mem_singleton.mp hL
  rw [RevLayer.mem_wires_iff] at hqL
  obtain ⟨g, hg, hqg⟩ := hqL
  rw [List.mem_flatMap] at hg
  obtain ⟨i, hi, hgi⟩ := hg
  have hin : i < n := List.mem_range.mp hi
  obtain ⟨⟨⟨yc, xc⟩, oc⟩, hzip, rfl⟩ := List.mem_map.mp hgi
  have h1 := List.of_mem_zip hzip
  have h2 := List.of_mem_zip h1.1
  simp only [RevGate.wires_toffoli, List.mem_cons, List.not_mem_nil, or_false] at hqg
  rcases hqg with rfl | rfl | rfl
  · rw [getD_eq outRegs [] (by omega)] at h1
    exact List.mem_append_right _ (List.mem_flatten.mpr ⟨outRegs[i]'(by omega),
      List.getElem_mem _, h1.2⟩)
  · obtain ⟨k, hk, rfl⟩ := List.mem_map.mp h2.1
    have hkn : k < n := List.mem_range.mp hk
    have hyk : (yCopies[k]'(by omega)).length = n := hylen _ (List.getElem_mem _)
    rw [getD_eq yCopies [] (by omega), getD_eq (yCopies[k]'(by omega)) 0 (by omega)]
    exact List.mem_append_left _ (List.mem_append_left _
      (List.mem_flatten.mpr ⟨yCopies[k]'(by omega), List.getElem_mem _, List.getElem_mem _⟩))
  · rw [getD_eq xCopies [] (by omega)] at h2
    exact List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatten.mpr ⟨xCopies[i]'(by omega), List.getElem_mem _, h2.2⟩))

theorem partialProductsCircuit_valid {W n : ℕ} {yCopies xCopies outRegs : List (List ℕ)}
    (hylen : ∀ r ∈ yCopies, r.length = n) (hy : yCopies.length = n)
    (hxlen : ∀ r ∈ xCopies, r.length = n) (hx : xCopies.length = n)
    (holen : ∀ r ∈ outRegs, r.length = n) (ho : outRegs.length = n)
    (hnd : (yCopies.flatten ++ xCopies.flatten ++ outRegs.flatten).Nodup)
    (hlt : ∀ q ∈ yCopies.flatten ++ xCopies.flatten ++ outRegs.flatten, q < W) :
    LayeredCircuit.Valid W (partialProductsCircuit n yCopies xCopies outRegs) := by
  have hnd_yx : (yCopies.flatten ++ xCopies.flatten).Nodup := (List.nodup_append.mp hnd).1
  have hnd_y : yCopies.flatten.Nodup := (List.nodup_append.mp hnd_yx).1
  have hnd_x : xCopies.flatten.Nodup := (List.nodup_append.mp hnd_yx).2.1
  have hnd_o : outRegs.flatten.Nodup := (List.nodup_append.mp hnd).2.1
  have hdisj_yx : ∀ a ∈ yCopies.flatten, ∀ b ∈ xCopies.flatten, a ≠ b :=
    (List.nodup_append.mp hnd_yx).2.2
  have hdisj_yx_o : ∀ a ∈ yCopies.flatten ++ xCopies.flatten, ∀ b ∈ outRegs.flatten, a ≠ b :=
    (List.nodup_append.mp hnd).2.2
  have hcell_y {k i : ℕ} (hk : k < n) (hi : i < n) :
      (yCopies[k]'(by omega))[i]'(by rw [hylen _ (List.getElem_mem _)]; exact hi) ∈
        yCopies.flatten :=
    List.mem_flatten.mpr ⟨yCopies[k]'(by omega), List.getElem_mem _, List.getElem_mem _⟩
  have hcell_x {i k : ℕ} (hi : i < n) (hk : k < n) :
      (xCopies[i]'(by omega))[k]'(by rw [hxlen _ (List.getElem_mem _)]; exact hk) ∈
        xCopies.flatten :=
    List.mem_flatten.mpr ⟨xCopies[i]'(by omega), List.getElem_mem _, List.getElem_mem _⟩
  have hcell_o {i k : ℕ} (hi : i < n) (hk : k < n) :
      (outRegs[i]'(by omega))[k]'(by rw [holen _ (List.getElem_mem _)]; exact hk) ∈
        outRegs.flatten :=
    List.mem_flatten.mpr ⟨outRegs[i]'(by omega), List.getElem_mem _, List.getElem_mem _⟩
  have hlayer_eq :
      ((List.range n).flatMap fun i =>
        conditionalCopyLayer
          ((List.range n).map fun k => (yCopies.getD k []).getD i 0)
          (xCopies.getD i []) (outRegs.getD i [])) =
      ((List.range n).flatMap fun i =>
        (List.range n).map fun k =>
          RevGate.toffoli ((yCopies.getD k []).getD i 0)
            ((xCopies.getD i []).getD k 0) ((outRegs.getD i []).getD k 0)) := by
    refine List.flatMap_congr fun i hi => ?_
    have hin : i < n := List.mem_range.mp hi
    have hxi : (xCopies.getD i []).length = n := by
      rw [getD_eq xCopies [] (by omega)]; exact hxlen _ (List.getElem_mem _)
    have hoi : (outRegs.getD i []).length = n := by
      rw [getD_eq outRegs [] (by omega)]; exact holen _ (List.getElem_mem _)
    refine List.ext_getElem (by
      rw [conditionalCopyLayer, List.length_map, List.length_zip, List.length_zip,
        List.length_map, List.length_range, hxi, hoi, List.length_map, List.length_range]
      simp) fun k hk1 hk2 => ?_
    have hkn : k < n := by
      simp only [List.length_map, List.length_range] at hk2
      exact hk2
    simp only [conditionalCopyLayer, List.getElem_map, List.getElem_zip, List.getElem_range]
    rw [getD_eq (xCopies.getD i []) 0 (by omega), getD_eq (outRegs.getD i []) 0 (by omega)]
  have hinj_y : ∀ {k₁ i₁ k₂ i₂ : ℕ}, k₁ < n → i₁ < n → k₂ < n → i₂ < n →
      (yCopies.getD k₁ []).getD i₁ 0 = (yCopies.getD k₂ []).getD i₂ 0 → k₁ = k₂ ∧ i₁ = i₂ := by
    intro k₁ i₁ k₂ i₂ hk₁ hi₁ hk₂ hi₂ heq
    have hlen1 : (yCopies[k₁]'(by omega)).length = n := hylen _ (List.getElem_mem _)
    have hlen2 : (yCopies[k₂]'(by omega)).length = n := hylen _ (List.getElem_mem _)
    rw [getD_eq yCopies [] (by omega), getD_eq yCopies [] (by omega),
      getD_eq (yCopies[k₁]'(by omega)) 0 (by omega),
      getD_eq (yCopies[k₂]'(by omega)) 0 (by omega)] at heq
    by_cases hk : k₁ = k₂
    · subst hk
      have hnd_row := getD_nodup_of_flatten_nodup hnd_y (i := k₁) (by omega)
      rw [getD_eq yCopies [] (by omega)] at hnd_row
      exact ⟨rfl, (List.Nodup.getElem_inj_iff hnd_row).mp heq⟩
    · exfalso
      have hdisj := getD_disjoint_of_flatten_nodup hnd_y (i := k₁) (j := k₂)
        (by omega) (by omega) hk
      rw [getD_eq yCopies [] (by omega), getD_eq yCopies [] (by omega)] at hdisj
      exact hdisj _ (List.getElem_mem _) _ (List.getElem_mem _) heq
  have hinj_x : ∀ {i₁ k₁ i₂ k₂ : ℕ}, i₁ < n → k₁ < n → i₂ < n → k₂ < n →
      (xCopies.getD i₁ []).getD k₁ 0 = (xCopies.getD i₂ []).getD k₂ 0 → i₁ = i₂ ∧ k₁ = k₂ := by
    intro i₁ k₁ i₂ k₂ hi₁ hk₁ hi₂ hk₂ heq
    have hlen1 : (xCopies[i₁]'(by omega)).length = n := hxlen _ (List.getElem_mem _)
    have hlen2 : (xCopies[i₂]'(by omega)).length = n := hxlen _ (List.getElem_mem _)
    rw [getD_eq xCopies [] (by omega), getD_eq xCopies [] (by omega),
      getD_eq (xCopies[i₁]'(by omega)) 0 (by omega),
      getD_eq (xCopies[i₂]'(by omega)) 0 (by omega)] at heq
    by_cases hi : i₁ = i₂
    · subst hi
      have hnd_row := getD_nodup_of_flatten_nodup hnd_x (i := i₁) (by omega)
      rw [getD_eq xCopies [] (by omega)] at hnd_row
      exact ⟨rfl, (List.Nodup.getElem_inj_iff hnd_row).mp heq⟩
    · exfalso
      have hdisj := getD_disjoint_of_flatten_nodup hnd_x (i := i₁) (j := i₂)
        (by omega) (by omega) hi
      rw [getD_eq xCopies [] (by omega), getD_eq xCopies [] (by omega)] at hdisj
      exact hdisj _ (List.getElem_mem _) _ (List.getElem_mem _) heq
  have hinj_o : ∀ {i₁ k₁ i₂ k₂ : ℕ}, i₁ < n → k₁ < n → i₂ < n → k₂ < n →
      (outRegs.getD i₁ []).getD k₁ 0 = (outRegs.getD i₂ []).getD k₂ 0 → i₁ = i₂ ∧ k₁ = k₂ := by
    intro i₁ k₁ i₂ k₂ hi₁ hk₁ hi₂ hk₂ heq
    have hlen1 : (outRegs[i₁]'(by omega)).length = n := holen _ (List.getElem_mem _)
    have hlen2 : (outRegs[i₂]'(by omega)).length = n := holen _ (List.getElem_mem _)
    rw [getD_eq outRegs [] (by omega), getD_eq outRegs [] (by omega),
      getD_eq (outRegs[i₁]'(by omega)) 0 (by omega),
      getD_eq (outRegs[i₂]'(by omega)) 0 (by omega)] at heq
    by_cases hi : i₁ = i₂
    · subst hi
      have hnd_row := getD_nodup_of_flatten_nodup hnd_o (i := i₁) (by omega)
      rw [getD_eq outRegs [] (by omega)] at hnd_row
      exact ⟨rfl, (List.Nodup.getElem_inj_iff hnd_row).mp heq⟩
    · exfalso
      have hdisj := getD_disjoint_of_flatten_nodup hnd_o (i := i₁) (j := i₂)
        (by omega) (by omega) hi
      rw [getD_eq outRegs [] (by omega), getD_eq outRegs [] (by omega)] at hdisj
      exact hdisj _ (List.getElem_mem _) _ (List.getElem_mem _) heq
  rw [LayeredCircuit.valid_iff]
  intro L hL
  obtain rfl := List.mem_singleton.mp hL
  rw [RevLayer.valid_iff]
  refine ⟨?_, fun q hq => hlt q (partialProductsCircuit_wires_subset hylen hy hx ho q
    (LayeredCircuit.mem_wires_iff.mpr ⟨_, List.mem_singleton_self _, hq⟩))⟩
  rw [hlayer_eq]
  let mkGate (p : ℕ × ℕ) : RevGate :=
    RevGate.toffoli ((yCopies.getD p.2 []).getD p.1 0)
      ((xCopies.getD p.1 []).getD p.2 0) ((outRegs.getD p.1 []).getD p.2 0)
  have hpair_eq :
      ((List.range n).flatMap fun i => (List.range n).map fun k => mkGate (i, k)) =
      (((List.range n).flatMap fun i => (List.range n).map fun k => (i, k)).map mkGate) := by
    simp [List.map_flatMap, List.map_map, Function.comp_def]
  change (RevLayer.wires ((List.range n).flatMap fun i =>
      (List.range n).map fun k => mkGate (i, k))).Nodup
  rw [hpair_eq]
  have hpairs_nodup :
      ((List.range n).flatMap fun i => (List.range n).map fun k => (i, k)).Nodup := by
    rw [List.nodup_flatMap]
    refine ⟨fun i _ => List.nodup_range.map (fun _ _ h => (Prod.mk.inj h).2), ?_⟩
    refine List.nodup_range.pairwise_of_forall_ne fun i₁ _ i₂ _ hne => ?_
    intro p hp1 hp2
    obtain ⟨k₁, _, rfl⟩ := List.mem_map.mp hp1
    obtain ⟨k₂, _, heq⟩ := List.mem_map.mp hp2
    exact hne (Prod.mk.inj heq).1.symm
  have hpairs_lt : ∀ p ∈ ((List.range n).flatMap fun i => (List.range n).map fun k => (i, k)),
      p.1 < n ∧ p.2 < n := by
    intro p hp
    rw [List.mem_flatMap] at hp
    obtain ⟨i, hi, hp'⟩ := hp
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hp'
    exact ⟨List.mem_range.mp hi, List.mem_range.mp hk⟩
  have hgen : ∀ (ps : List (ℕ × ℕ)), ps.Nodup → (∀ p ∈ ps, p.1 < n ∧ p.2 < n) →
      (RevLayer.wires (ps.map mkGate)).Nodup := by
    intro ps hps_nd hps_lt
    induction ps with
    | nil => simp
    | cons p ps ih =>
      rw [List.nodup_cons] at hps_nd
      obtain ⟨hp1, hp2⟩ := hps_lt p (List.mem_cons_self ..)
      have hps_lt' : ∀ q ∈ ps, q.1 < n ∧ q.2 < n := fun q hq => hps_lt q (List.mem_cons_of_mem _ hq)
      have hpy : (yCopies.getD p.2 []).getD p.1 0 ∈ yCopies.flatten := by
        have hlen1 : (yCopies[p.2]'(by omega)).length = n := hylen _ (List.getElem_mem _)
        rw [getD_eq yCopies [] (by omega), getD_eq (yCopies[p.2]'(by omega)) 0 (by omega)]
        exact hcell_y hp2 hp1
      have hpx : (xCopies.getD p.1 []).getD p.2 0 ∈ xCopies.flatten := by
        have hlen1 : (xCopies[p.1]'(by omega)).length = n := hxlen _ (List.getElem_mem _)
        rw [getD_eq xCopies [] (by omega), getD_eq (xCopies[p.1]'(by omega)) 0 (by omega)]
        exact hcell_x hp1 hp2
      have hpo : (outRegs.getD p.1 []).getD p.2 0 ∈ outRegs.flatten := by
        have hlen1 : (outRegs[p.1]'(by omega)).length = n := holen _ (List.getElem_mem _)
        rw [getD_eq outRegs [] (by omega), getD_eq (outRegs[p.1]'(by omega)) 0 (by omega)]
        exact hcell_o hp1 hp2
      rw [List.map_cons, RevLayer.wires_cons, List.nodup_append]
      refine ⟨?_, ih hps_nd.2 hps_lt', ?_⟩
      · simp only [mkGate, RevGate.wires_toffoli, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, or_false, not_or, List.nodup_nil, and_true, not_false_eq_true]
        refine ⟨⟨(hdisj_yx_o _ (List.mem_append_left _ hpy) _ hpo).symm,
          (hdisj_yx_o _ (List.mem_append_right _ hpx) _ hpo).symm⟩,
          hdisj_yx _ hpy _ hpx⟩
      · intro a ha b hb hab
        subst hab
        rw [RevLayer.mem_wires_iff] at hb
        obtain ⟨g, hg, hag⟩ := hb
        obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hg
        obtain ⟨hq1, hq2⟩ := hps_lt' q hq
        have hqy : (yCopies.getD q.2 []).getD q.1 0 ∈ yCopies.flatten := by
          have hlen1 : (yCopies[q.2]'(by omega)).length = n := hylen _ (List.getElem_mem _)
          rw [getD_eq yCopies [] (by omega), getD_eq (yCopies[q.2]'(by omega)) 0 (by omega)]
          exact hcell_y hq2 hq1
        have hqx : (xCopies.getD q.1 []).getD q.2 0 ∈ xCopies.flatten := by
          have hlen1 : (xCopies[q.1]'(by omega)).length = n := hxlen _ (List.getElem_mem _)
          rw [getD_eq xCopies [] (by omega), getD_eq (xCopies[q.1]'(by omega)) 0 (by omega)]
          exact hcell_x hq1 hq2
        have hqo : (outRegs.getD q.1 []).getD q.2 0 ∈ outRegs.flatten := by
          have hlen1 : (outRegs[q.1]'(by omega)).length = n := holen _ (List.getElem_mem _)
          rw [getD_eq outRegs [] (by omega), getD_eq (outRegs[q.1]'(by omega)) 0 (by omega)]
          exact hcell_o hq1 hq2
        simp only [mkGate, RevGate.wires_toffoli, List.mem_cons, List.not_mem_nil,
          or_false] at ha hag
        rcases ha with rfl | rfl | rfl <;> rcases hag with heq | heq | heq
        · obtain ⟨h1, h2⟩ := hinj_o hp1 hp2 hq1 hq2 heq
          exact hps_nd.1 (Prod.ext h1 h2 ▸ hq)
        · exact hdisj_yx_o _ (List.mem_append_left _ hqy) _ hpo heq.symm
        · exact hdisj_yx_o _ (List.mem_append_right _ hqx) _ hpo heq.symm
        · exact hdisj_yx_o _ (List.mem_append_left _ hpy) _ hqo heq
        · obtain ⟨h2, h1⟩ := hinj_y hp2 hp1 hq2 hq1 heq
          exact hps_nd.1 (Prod.ext h1 h2 ▸ hq)
        · exact hdisj_yx _ hpy _ hqx heq
        · exact hdisj_yx_o _ (List.mem_append_right _ hpx) _ hqo heq
        · exact hdisj_yx _ hqy _ hpx heq.symm
        · obtain ⟨h1, h2⟩ := hinj_x hp1 hp2 hq1 hq2 heq
          exact hps_nd.1 (Prod.ext h1 h2 ▸ hq)
  exact hgen _ hpairs_nodup hpairs_lt

/-- **Correctness of Algorithm 2 (`partial_products`)**: given `n` copies of `|x⟩` and `|y⟩`,
`partialProductsCircuit` writes `α^{(0, i)} = y_i x` into each `outRegs[i]` while leaving all
other wires unchanged. -/
theorem partialProductsCircuit_exec {W n xVal yVal : ℕ}
    {yCopies xCopies outRegs : List (List ℕ)}
    (hylen : ∀ r ∈ yCopies, r.length = n) (hy : yCopies.length = n)
    (hxlen : ∀ r ∈ xCopies, r.length = n) (hx : xCopies.length = n)
    (holen : ∀ r ∈ outRegs, r.length = n) (ho : outRegs.length = n)
    (hnd : (yCopies.flatten ++ xCopies.flatten ++ outRegs.flatten).Nodup)
    (hlt : ∀ q ∈ yCopies.flatten ++ xCopies.flatten ++ outRegs.flatten, q < W)
    (hxVal : xVal < 2 ^ n)
    (s : Fin W → Bool)
    (hreadX : ∀ i < n, ∀ k < n, readBit s ((xCopies.getD i []).getD k 0) = xVal.testBit k)
    (hreadY : ∀ k < n, ∀ i < n, readBit s ((yCopies.getD k []).getD i 0) = yVal.testBit i)
    (hzeroOut : ∀ q ∈ outRegs.flatten, readBit s q = false) :
    let s' := LayeredCircuit.exec (partialProductsCircuit n yCopies xCopies outRegs) s
    (∀ i < n, readReg s' (outRegs.getD i []) = partialProd xVal yVal i) ∧
    (∀ q, q ∉ outRegs.flatten → readBit s' q = readBit s q) := by
  have hvalid := partialProductsCircuit_valid hylen hy hxlen hx holen ho hnd hlt
  have hLv : RevLayer.Valid W ((List.range n).flatMap fun i =>
      conditionalCopyLayer
        ((List.range n).map fun k => (yCopies.getD k []).getD i 0)
        (xCopies.getD i []) (outRegs.getD i [])) := hvalid.mem (List.mem_singleton_self _)
  refine ⟨?_, ?_⟩
  · intro i hi
    have hoi : (outRegs.getD i []).length = n := by
      rw [getD_eq outRegs [] (by omega)]; exact holen _ (List.getElem_mem _)
    refine readReg_eq_of_testBit _ _ _ (hoi ▸ partialProd_lt hxVal i) fun k hk => ?_
    have hkn : k < n := by omega
    have hxi : (xCopies.getD i []).length = n := by
      rw [getD_eq xCopies [] (by omega)]; exact hxlen _ (List.getElem_mem _)
    have hgate : RevGate.toffoli ((yCopies.getD k []).getD i 0)
        ((xCopies.getD i []).getD k 0) ((outRegs.getD i [])[k]'hk) ∈
        (List.range n).flatMap fun i' =>
          conditionalCopyLayer
            ((List.range n).map fun k' => (yCopies.getD k' []).getD i' 0)
            (xCopies.getD i' []) (outRegs.getD i' []) := by
      rw [List.mem_flatMap]
      refine ⟨i, List.mem_range.mpr hi, ?_⟩
      simp only [conditionalCopyLayer, List.mem_map]
      have hzlen : ((((List.range n).map fun k' => (yCopies.getD k' []).getD i 0).zip
          (xCopies.getD i [])).zip (outRegs.getD i [])).length = n := by
        rw [List.length_zip, List.length_zip, List.length_map, List.length_range, hxi, hoi]
        simp
      have hkz : k < ((((List.range n).map fun k' => (yCopies.getD k' []).getD i 0).zip
          (xCopies.getD i [])).zip (outRegs.getD i [])).length := by omega
      refine ⟨(((yCopies.getD k []).getD i 0, (xCopies.getD i []).getD k 0),
          (outRegs.getD i [])[k]'hk), ?_, rfl⟩
      have hget : ((((List.range n).map fun k' => (yCopies.getD k' []).getD i 0).zip
          (xCopies.getD i [])).zip (outRegs.getD i []))[k]'hkz =
          (((yCopies.getD k []).getD i 0, (xCopies.getD i []).getD k 0),
            (outRegs.getD i [])[k]'hk) := by
        simp only [List.getElem_zip, List.getElem_map, List.getElem_range]
        rw [getD_eq (xCopies.getD i []) 0 (by omega)]
      rw [← hget]
      exact List.getElem_mem hkz
    have hread := LayeredCircuit.readBit_exec_singleton_of_mem hLv hgate s
    simp only [RevGate.target_toffoli, RevGate.controls_toffoli, List.all_cons, List.all_nil,
      Bool.and_true] at hread
    have hmem_o : (outRegs.getD i [])[k]'hk ∈ outRegs.flatten := by
      have hi_o : i < outRegs.length := by omega
      have hlen_o : (outRegs[i]'hi_o).length = n := holen _ (List.getElem_mem _)
      have hget : (outRegs.getD i [])[k]'hk = (outRegs[i]'hi_o)[k]'(by omega) := by
        congr 1
        exact getD_eq outRegs [] hi_o
      rw [hget]
      exact List.mem_flatten.mpr ⟨outRegs[i]'hi_o, List.getElem_mem _, List.getElem_mem _⟩
    rw [partialProductsCircuit, hread, hzeroOut _ hmem_o, hreadY k hkn i hi, hreadX i hi k hkn,
      Bool.false_xor, partialProd_testBit]
  · intro q hq
    refine LayeredCircuit.readBit_exec_singleton_of_forall_ne (fun g hg heq => ?_) s
    rw [List.mem_flatMap] at hg
    obtain ⟨i, hi, hgi⟩ := hg
    have hin : i < n := List.mem_range.mp hi
    obtain ⟨⟨⟨yc, xc⟩, oc⟩, hzip, rfl⟩ := List.mem_map.mp hgi
    simp only [RevGate.target_toffoli] at heq
    subst heq
    have hmem := (List.of_mem_zip hzip).2
    rw [getD_eq outRegs [] (by omega)] at hmem
    exact hq (List.mem_flatten.mpr ⟨outRegs[i]'(by omega), List.getElem_mem _, hmem⟩)

end Papers.arxiv_2604_09847
