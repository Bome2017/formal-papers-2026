module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Julius A. Zeiss, "A counterexample to the
   quantum Hedetniemi conjecture", arXiv:2609.20690, https://arxiv.org/abs/2609.20690v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Combinatorics.SimpleGraph.AdjMatrix
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Data.Nat.Bitwise
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# The 1024-Vertex Base Cayley Graph (`arXiv:2609.20690`, Section 3)

This module formalizes the base graph $F$ on $\mathbb{F}_2^{10}$ (represented as `Fin 1024`
with bitwise exclusive-or) and its spectral and sum-of-squares certificates from Section 3 of
Julius A. Zeiss, *"A counterexample to the quantum Hedetniemi conjecture"* (`arXiv:2609.20690`).

## Main declarations

* `Papers.arxiv_2609_20690.baseStepsList`, `Papers.arxiv_2609_20690.baseSteps`: the 22-element
  connection set $S \subseteq [1024] \setminus \{0\}$.
* `Papers.arxiv_2609_20690.baseGraph`: the Cayley graph $F$ on `Fin 1024` with adjacency
  $u \sim v \iff u \oplus v \in S$, together with `baseGraph_def`, `baseGraph_adj`, and
  `DecidableRel baseGraph.Adj`.
* `Papers.arxiv_2609_20690.baseGraph_regular`: $F$ is $22$-regular.
* `Papers.arxiv_2609_20690.baseGraph_no_closed_walk_three_or_five`: $F$ has no closed walk of
  length $3$ or $5$.
* `Papers.arxiv_2609_20690.walshChar`, `Papers.arxiv_2609_20690.whtVal`,
  `Papers.arxiv_2609_20690.walshChar_orthog`,
  `Papers.arxiv_2609_20690.baseAdjMatrix_mulVec_walshChar`: the Walsh–Hadamard eigenbasis of
  $A = A(F)$ with eigenvalues $22$ and $\{-10, -2, 6\}$.
* `Papers.arxiv_2609_20690.baseAdjMatrix_cubic`: $(A + 10I)(A + 2I)(A - 6I) = 12J$.
* `Papers.arxiv_2609_20690.walkTupleCount`, `Papers.arxiv_2609_20690.base_eq_pointwise`:
  walk-tuple counting $N_\ell(x)$ and the pointwise identity
  $N_3(x) + 6N_2(x) - 52N_1(x) - 120N_0(x) = 12$.
* `Papers.arxiv_2609_20690.baseMatrix`, `Papers.arxiv_2609_20690.baseRemMatrix`,
  `Papers.arxiv_2609_20690.base_rem_sos`: $M = A + 10I$ and $R = M^2 - 28M = A^2 - 8A - 180I$
  satisfy $R^2 + 112M^2 = 4096M$ and $(M + 4I)R + 240M = 12J$.
* `Papers.arxiv_2609_20690.baseMatrix_posSemidef`,
  `Papers.arxiv_2609_20690.baseMatrix_supported`, `Papers.arxiv_2609_20690.baseMatrix_trace`,
  `Papers.arxiv_2609_20690.baseMatrix_sum`: $M \succeq 0$ is supported on $F$ with
  $\mathrm{tr}(M) = 10240$ and $\mathrm{sum}(M) = 32768$.
* `Papers.arxiv_2609_20690.baseAdjMatrix_isHermitian`,
  `Papers.arxiv_2609_20690.baseAdjMatrix_mulVec_neg_ten`,
  `Papers.arxiv_2609_20690.baseAdjMatrix_add_two_mul_sub_six_ne`,
  `Papers.arxiv_2609_20690.baseAdjMatrix_eigenvalues_mem`,
  `Papers.arxiv_2609_20690.baseAdjMatrix_least_eigenvalue`: the least eigenvalue of $A$ is $-10$.

## Source correspondence

Corresponds to Section 3 of `arXiv:2609.20690` (except the $C^*$-coloring
bound `\label{cor:Gbound}`, which combines this module with the $C^*$-positivity bound downstream):
* `\label{eq:walks}`: `adjMatrix_pow_apply_eq_walkTupleCount`, `card_walk_eq_walkTupleCount`.
* `\label{lem:certificate}`: `baseGraph_no_closed_walk_three_or_five`, `baseAdjMatrix_cubic`,
  `baseMatrix_posSemidef`, `baseMatrix_supported`, `baseMatrix_trace`, `baseMatrix_sum`.
* `\label{eq:pointwise}`: `base_eq_pointwise`.
* `\label{rem:sos}` / `\label{eq:regular-sos}`: `baseRemMatrix_eq_adjMatrix`, `base_rem_sos`.
* Section 3 least-eigenvalue remark: `baseAdjMatrix_mulVec_neg_ten`,
  `baseAdjMatrix_add_two_mul_sub_six_ne`, `baseAdjMatrix_eigenvalues_mem`,
  `baseAdjMatrix_least_eigenvalue`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_20690

open scoped Matrix

/-! ### Connection set and base graph -/

/-- The 22-element list of nonzero XOR steps in `Fin 1024` defining the base Cayley graph. -/
def baseStepsList : List (Fin 1024) :=
  [1, 2, 4, 8, 16, 31, 32, 64, 128, 245, 256, 371,
   431, 457, 512, 619, 697, 711, 805, 861, 915, 1022]

/-- The 22-element connection set `S ⊆ Fin 1024` of the base Cayley graph. -/
def baseSteps : Finset (Fin 1024) :=
  baseStepsList.toFinset

/-- Definitional unfolding of `baseSteps`. -/
theorem baseSteps_def : baseSteps = baseStepsList.toFinset :=
  rfl

/-- Membership characterization for `baseSteps`. -/
@[simp, grind =]
theorem mem_baseSteps_iff (x : Fin 1024) : x ∈ baseSteps ↔ x ∈ baseStepsList :=
  List.mem_toFinset

/-- The list `baseStepsList` has no duplicate entries. -/
theorem baseStepsList_nodup : baseStepsList.Nodup := by
  decide

/-- The list `baseStepsList` has length `22`. -/
theorem baseStepsList_length : baseStepsList.length = 22 := by
  decide

/-- The connection set `baseSteps` has cardinality `22`. -/
theorem baseSteps_card : baseSteps.card = 22 := by
  rw [baseSteps_def, List.toFinset_card_of_nodup baseStepsList_nodup, baseStepsList_length]

/-- `0` is not in the connection set `baseSteps`. -/
theorem zero_notMem_baseSteps : (0 : Fin 1024) ∉ baseSteps := by
  decide

private lemma fin1024_xor_val (u v : Fin 1024) : (u ^^^ v).val = u.val ^^^ v.val :=
  Fin.xor_val_of_two_pow (w := 10) u v

private lemma fin1024_xor_comm (u v : Fin 1024) : u ^^^ v = v ^^^ u :=
  Fin.ext (by simp [fin1024_xor_val, Nat.xor_comm])

private lemma fin1024_xor_assoc (u v w : Fin 1024) : (u ^^^ v) ^^^ w = u ^^^ (v ^^^ w) :=
  Fin.ext (by simp [fin1024_xor_val, Nat.xor_assoc])

private lemma fin1024_xor_self (u : Fin 1024) : u ^^^ u = 0 :=
  Fin.ext (by simp [fin1024_xor_val, Nat.xor_self])

private lemma fin1024_zero_xor (u : Fin 1024) : 0 ^^^ u = u :=
  Fin.ext (by simp [fin1024_xor_val])

private lemma fin1024_xor_zero (u : Fin 1024) : u ^^^ 0 = u :=
  Fin.ext (by simp [fin1024_xor_val])

private lemma fin1024_xor_cancel_left (u v : Fin 1024) : u ^^^ (u ^^^ v) = v := by
  rw [← fin1024_xor_assoc, fin1024_xor_self, fin1024_zero_xor]

private lemma fin1024_xor_eq_iff (u v w : Fin 1024) : u ^^^ v = w ↔ v = u ^^^ w :=
  ⟨fun h ↦ by subst h; exact (fin1024_xor_cancel_left u v).symm,
   fun h ↦ by subst h; exact fin1024_xor_cancel_left u w⟩

/-- The 1024-vertex base Cayley graph on `Fin 1024` (identified with `𝔽₂¹⁰` via bitwise XOR)
with connection set `baseSteps`. -/
def baseGraph : SimpleGraph (Fin 1024) where
  Adj u v := u ^^^ v ∈ baseSteps
  symm := ⟨fun u v h ↦ by rwa [fin1024_xor_comm]⟩
  loopless := ⟨fun u h ↦ zero_notMem_baseSteps (by simpa [fin1024_xor_self] using h)⟩

/-- Definitional unfolding of `baseGraph`. -/
theorem baseGraph_def :
    baseGraph =
      { Adj := fun u v ↦ u ^^^ v ∈ baseSteps
        symm := ⟨fun u v h ↦ by rwa [fin1024_xor_comm]⟩
        loopless := ⟨fun u h ↦ zero_notMem_baseSteps (by simpa [fin1024_xor_self] using h)⟩ } :=
  rfl

/-- Adjacency characterization for `baseGraph`. -/
@[simp, grind =]
theorem baseGraph_adj (u v : Fin 1024) : baseGraph.Adj u v ↔ u ^^^ v ∈ baseSteps :=
  Iff.rfl

/-- Decidable adjacency instance for `baseGraph`. -/
instance instDecidableRelBaseGraphAdj : DecidableRel baseGraph.Adj :=
  fun u v ↦ decidable_of_iff (u ^^^ v ∈ baseSteps) (baseGraph_adj u v).symm

private lemma neighborFinset_baseGraph (u : Fin 1024) :
    baseGraph.neighborFinset u = baseSteps.image (fun s ↦ u ^^^ s) := by
  ext v
  simp only [SimpleGraph.mem_neighborFinset, baseGraph_adj, Finset.mem_image]
  constructor
  · intro hv
    exact ⟨u ^^^ v, hv, fin1024_xor_cancel_left u v⟩
  · rintro ⟨s, hs, rfl⟩
    rwa [fin1024_xor_cancel_left]

/-- The base graph `baseGraph` is `22`-regular. -/
theorem baseGraph_regular : baseGraph.IsRegularOfDegree 22 := by
  intro u
  rw [← SimpleGraph.card_neighborFinset_eq_degree, neighborFinset_baseGraph,
    Finset.card_image_of_injective _ fun s₁ s₂ h ↦ by
      have h' := congrArg (u ^^^ ·) h
      simpa [fin1024_xor_cancel_left] using h',
    baseSteps_card]

/-! ### Absence of closed walks of length 3 or 5 -/

private def sList : List ℕ :=
  [1, 2, 4, 8, 16, 31, 32, 64, 128, 245, 256, 371,
   431, 457, 512, 619, 697, 711, 805, 861, 915, 1022]

private lemma baseStepsList_map_val : baseStepsList.map Fin.val = sList :=
  rfl

private def s2Mask : ℕ :=
  sList.foldl (fun acc a ↦ sList.foldl (fun acc' b ↦ acc' ||| (1 <<< (a ^^^ b))) acc) 0

private theorem s2Mask_has_pairs :
    sList.all (fun a ↦ sList.all (fun b ↦ s2Mask.testBit (a ^^^ b))) = true := by
  decide +kernel

private theorem s2Mask_disjoint_triples :
    sList.all (fun a ↦ sList.all (fun b ↦ sList.all (fun c ↦
      !(s2Mask.testBit (a ^^^ b ^^^ c))))) = true := by
  decide +kernel

private lemma mem_sList_of_mem_baseSteps {s : Fin 1024} (hs : s ∈ baseSteps) :
    s.val ∈ sList := by
  rw [← baseStepsList_map_val, List.mem_map]
  exact ⟨s, (mem_baseSteps_iff s).mp hs, rfl⟩

private lemma pair_xor_ne_triple_xor {a b c d e : Fin 1024}
    (ha : a ∈ baseSteps) (hb : b ∈ baseSteps)
    (hc : c ∈ baseSteps) (hd : d ∈ baseSteps) (he : e ∈ baseSteps) :
    a ^^^ b ≠ c ^^^ d ^^^ e := by
  intro h
  have hval : a.val ^^^ b.val = c.val ^^^ d.val ^^^ e.val := by
    have hv := congrArg Fin.val h
    simpa only [fin1024_xor_val] using hv
  have htrue : s2Mask.testBit (a.val ^^^ b.val) = true := by
    have h1 := List.all_eq_true.mp s2Mask_has_pairs a.val (mem_sList_of_mem_baseSteps ha)
    exact List.all_eq_true.mp h1 b.val (mem_sList_of_mem_baseSteps hb)
  have hfalse : !(s2Mask.testBit (c.val ^^^ d.val ^^^ e.val)) = true := by
    have h1 := List.all_eq_true.mp s2Mask_disjoint_triples c.val (mem_sList_of_mem_baseSteps hc)
    have h2 := List.all_eq_true.mp h1 d.val (mem_sList_of_mem_baseSteps hd)
    exact List.all_eq_true.mp h2 e.val (mem_sList_of_mem_baseSteps he)
  rw [← hval, htrue] at hfalse
  cases hfalse

private def walkStepList {u v : Fin 1024} : baseGraph.Walk u v → List (Fin 1024)
  | .nil => []
  | @SimpleGraph.Walk.cons _ _ a b _ _ q => (a ^^^ b) :: walkStepList q

private lemma walkStepList_length {u v : Fin 1024} (w : baseGraph.Walk u v) :
    (walkStepList w).length = w.length := by
  induction w with
  | nil => rfl
  | cons _ _ ih => simp [walkStepList, ih]

private lemma walkStepList_mem {u v : Fin 1024} (w : baseGraph.Walk u v) :
    ∀ s ∈ walkStepList w, s ∈ baseSteps := by
  induction w with
  | nil => simp [walkStepList]
  | cons h _ ih =>
    intro s hs
    simp only [walkStepList, List.mem_cons] at hs
    rcases hs with rfl | hs'
    · exact (baseGraph_adj _ _).mp h
    · exact ih s hs'

private lemma walkStepList_foldl {u v : Fin 1024} (w : baseGraph.Walk u v) :
    (walkStepList w).foldl (· ^^^ ·) u = v := by
  induction w with
  | nil => rfl
  | @cons a b _ _ q ih =>
    simp only [walkStepList, List.foldl_cons, fin1024_xor_cancel_left]
    exact ih

private lemma list_foldl_xor_shift (l : List (Fin 1024)) (u : Fin 1024) :
    l.foldl (· ^^^ ·) u = u ^^^ l.foldl (· ^^^ ·) 0 := by
  induction l generalizing u with
  | nil => simp [fin1024_xor_zero]
  | cons s t ih =>
    simp only [List.foldl_cons, fin1024_zero_xor]
    rw [ih (u ^^^ s), ih s, fin1024_xor_assoc]

/-- The base graph `baseGraph` has no closed walk of length `3` or `5`. -/
theorem baseGraph_no_closed_walk_three_or_five (u : Fin 1024) (w : baseGraph.Walk u u) :
    w.length ≠ 3 ∧ w.length ≠ 5 := by
  have hfold : (walkStepList w).foldl (· ^^^ ·) 0 = 0 := by
    have h1 := walkStepList_foldl w
    rw [list_foldl_xor_shift] at h1
    have h2 := congrArg (u ^^^ ·) h1
    simpa [fin1024_xor_cancel_left, fin1024_xor_self] using h2
  have hlen := walkStepList_length w
  have hmem := walkStepList_mem w
  constructor
  · intro h3
    rw [h3] at hlen
    rcases List.length_eq_three.mp hlen with ⟨s₁, s₂, s₃, heq⟩
    rw [heq] at hfold hmem
    simp only [List.foldl_cons, List.foldl_nil, fin1024_zero_xor] at hfold
    have hs₁ : s₁ ∈ baseSteps := hmem s₁ (by simp)
    have hs₂ : s₂ ∈ baseSteps := hmem s₂ (by simp)
    have hs₃ : s₃ ∈ baseSteps := hmem s₃ (by simp)
    exact pair_xor_ne_triple_xor hs₁ hs₁ hs₁ hs₂ hs₃ (by
      rw [fin1024_xor_self, hfold])
  · intro h5
    rw [h5] at hlen
    match hlist : walkStepList w with
    | [s₁, s₂, s₃, s₄, s₅] =>
      rw [hlist] at hfold hmem
      simp only [List.foldl_cons, List.foldl_nil, fin1024_zero_xor] at hfold
      have hs₁ : s₁ ∈ baseSteps := hmem s₁ (by simp)
      have hs₂ : s₂ ∈ baseSteps := hmem s₂ (by simp)
      have hs₃ : s₃ ∈ baseSteps := hmem s₃ (by simp)
      have hs₄ : s₄ ∈ baseSteps := hmem s₄ (by simp)
      have hs₅ : s₅ ∈ baseSteps := hmem s₅ (by simp)
      have hpair : s₁ ^^^ s₂ = s₃ ^^^ s₄ ^^^ s₅ := by
        have hx : (s₁ ^^^ s₂) ^^^ (s₃ ^^^ s₄ ^^^ s₅) = 0 := by
          simpa only [fin1024_xor_assoc] using hfold
        have hx' := congrArg (· ^^^ (s₃ ^^^ s₄ ^^^ s₅)) hx
        simpa only [fin1024_xor_assoc, fin1024_xor_self, fin1024_xor_zero,
          fin1024_zero_xor] using hx'
      exact pair_xor_ne_triple_xor hs₁ hs₂ hs₃ hs₄ hs₅ hpair
    | [] | [_] | [_, _] | [_, _, _] | [_, _, _, _]
    | _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      simp [hlist] at hlen

/-! ### Walsh–Hadamard eigenbasis and cubic identity -/

/-- The Walsh–Hadamard character `walshChar y x = (-1) ^ (x · y mod 2)` on `Fin 1024`. -/
def walshChar (y x : Fin 1024) : ℝ :=
  (-1 : ℝ) ^ ((Finset.range 10).sum fun k ↦ ((x.val >>> k) &&& 1) * ((y.val >>> k) &&& 1))

private def popcount10 (n : ℕ) : ℕ :=
  (n &&& 1) + ((n >>> 1) &&& 1) + ((n >>> 2) &&& 1) + ((n >>> 3) &&& 1) +
  ((n >>> 4) &&& 1) + ((n >>> 5) &&& 1) + ((n >>> 6) &&& 1) + ((n >>> 7) &&& 1) +
  ((n >>> 8) &&& 1) + ((n >>> 9) &&& 1)

private def whtNat (y : ℕ) : ℤ :=
  sList.foldl (fun acc s ↦ acc + if popcount10 (s &&& y) % 2 == 0 then 1 else -1) 0

/-- The Walsh–Hadamard eigenvalue `whtVal y` of `baseGraph.adjMatrix ℝ` at frequency `y`. -/
def whtVal (y : Fin 1024) : ℤ :=
  baseStepsList.foldl (fun acc s ↦
    acc + if ((Finset.range 10).sum fun k ↦
        ((s.val >>> k) &&& 1) * ((y.val >>> k) &&& 1)) % 2 == 0 then 1 else -1) 0

private lemma bit_and_one_eq_testBit_toNat (n k : ℕ) :
    (n >>> k) &&& 1 = (n.testBit k).toNat := by
  rw [Nat.and_one_is_mod, Nat.testBit, Nat.one_and_eq_mod_two]
  rcases Nat.mod_two_eq_zero_or_one (n >>> k) with h | h <;> simp [h]

private lemma sum_dot_eq_sum_testBit (x y : ℕ) :
    ((Finset.range 10).sum fun k ↦ ((x >>> k) &&& 1) * ((y >>> k) &&& 1)) =
      (Finset.range 10).sum fun k ↦ ((x &&& y).testBit k).toNat := by
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [bit_and_one_eq_testBit_toNat, bit_and_one_eq_testBit_toNat, Nat.testBit_and]
  cases x.testBit k <;> cases y.testBit k <;> rfl

private lemma popcount10_eq_sum_testBit (n : ℕ) :
    popcount10 n = (Finset.range 10).sum fun k ↦ (n.testBit k).toNat := by
  simp only [popcount10, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    ← bit_and_one_eq_testBit_toNat, Nat.shiftRight_zero]

private lemma walshChar_eq_neg_one_pow_popcount (y x : Fin 1024) :
    walshChar y x = (-1 : ℝ) ^ popcount10 (x.val &&& y.val) := by
  rw [walshChar, sum_dot_eq_sum_testBit, ← popcount10_eq_sum_testBit]

private lemma walshChar_symm (y x : Fin 1024) : walshChar y x = walshChar x y := by
  simp only [walshChar_eq_neg_one_pow_popcount, Nat.and_comm]

private lemma walshChar_zero_left (x : Fin 1024) : walshChar 0 x = 1 := by
  simp [walshChar]

private lemma walshChar_zero_right (y : Fin 1024) : walshChar y 0 = 1 := by
  rw [walshChar_symm, walshChar_zero_left]

private lemma neg_one_pow_sum_testBit_xor (a b : ℕ) :
    (-1 : ℝ) ^ ((Finset.range 10).sum fun k ↦ ((a ^^^ b).testBit k).toNat) =
      (-1 : ℝ) ^ ((Finset.range 10).sum fun k ↦ (a.testBit k).toNat) *
        (-1 : ℝ) ^ ((Finset.range 10).sum fun k ↦ (b.testBit k).toNat) := by
  simp only [← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ ↦ ?_
  rw [Nat.testBit_xor]
  cases a.testBit k <;> cases b.testBit k <;> norm_num

private lemma walshChar_xor_right (y x z : Fin 1024) :
    walshChar y (x ^^^ z) = walshChar y x * walshChar y z := by
  simp only [walshChar, sum_dot_eq_sum_testBit, fin1024_xor_val, Nat.and_xor_distrib_right]
  exact neg_one_pow_sum_testBit_xor (x.val &&& y.val) (z.val &&& y.val)

private lemma walshChar_xor_left (y z x : Fin 1024) :
    walshChar (y ^^^ z) x = walshChar y x * walshChar z x := by
  rw [walshChar_symm (y ^^^ z) x, walshChar_xor_right, walshChar_symm x y, walshChar_symm x z]

private lemma exists_testBit_true_lt_ten {w : Fin 1024} (hw : w ≠ 0) :
    ∃ k < 10, w.val.testBit k = true := by
  by_contra h
  push Not at h
  simp only [Bool.not_eq_true] at h
  have hall : ∀ k, w.val.testBit k = false := fun k ↦ by
    by_cases hk : k < 10
    · exact h k hk
    · have hlt : w.val < 2 ^ k :=
        lt_of_lt_of_le w.isLt (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.not_lt.mp hk))
      exact Nat.testBit_lt_two_pow hlt
  have hw0 : w.val = 0 := Nat.zero_of_testBit_eq_false hall
  exact hw (Fin.ext hw0)

private lemma walshChar_basis_unit {w : Fin 1024} {k : ℕ} (hk : k < 10)
    (hbit : w.val.testBit k = true) :
    let e : Fin 1024 := ⟨2 ^ k, Nat.pow_lt_pow_right (by norm_num) hk⟩
    walshChar w e = -1 := by
  intro e
  have hsum : ((Finset.range 10).sum fun j ↦ ((e.val &&& w.val).testBit j).toNat) = 1 := by
    rw [Finset.sum_eq_single k]
    · simp [e, Nat.testBit_and, hbit]
    · intro j _ hjk
      simp [e, Nat.testBit_and, Nat.testBit_two_pow_of_ne hjk.symm]
    · intro hmem
      exact absurd (Finset.mem_range.mpr hk) hmem
  rw [walshChar, sum_dot_eq_sum_testBit, hsum, pow_one]

/-- Orthogonality of the Walsh–Hadamard characters on `Fin 1024`. -/
theorem walshChar_orthog (y z : Fin 1024) :
    (∑ x : Fin 1024, walshChar y x * walshChar z x) = if y = z then 1024 else 0 := by
  simp_rw [← walshChar_xor_left]
  by_cases hyz : y = z
  · subst hyz
    simp [fin1024_xor_self, walshChar_zero_left]
  · simp only [hyz, ↓reduceIte]
    set w : Fin 1024 := y ^^^ z
    have hw : w ≠ 0 := fun h ↦ hyz (by
      have h' := congrArg (y ^^^ ·) h
      simpa [w, fin1024_xor_cancel_left, fin1024_xor_zero] using h'.symm)
    obtain ⟨k, hk, hbit⟩ := exists_testBit_true_lt_ten hw
    let e : Fin 1024 := ⟨2 ^ k, Nat.pow_lt_pow_right (by norm_num) hk⟩
    have he : walshChar w e = -1 := walshChar_basis_unit hk hbit
    let σ : Fin 1024 ≃ Fin 1024 :=
      { toFun := fun x ↦ x ^^^ e
        invFun := fun x ↦ x ^^^ e
        left_inv := fun x ↦ by
          dsimp
          rw [fin1024_xor_assoc, fin1024_xor_self, fin1024_xor_zero]
        right_inv := fun x ↦ by
          dsimp
          rw [fin1024_xor_assoc, fin1024_xor_self, fin1024_xor_zero] }
    have hneg : ∑ x : Fin 1024, walshChar w x = - ∑ x : Fin 1024, walshChar w x := by
      calc ∑ x : Fin 1024, walshChar w x
        _ = ∑ x : Fin 1024, walshChar w (σ x) := (Equiv.sum_comp σ (walshChar w)).symm
        _ = ∑ x : Fin 1024, walshChar w x * walshChar w e := by
          refine Finset.sum_congr rfl fun x _ ↦ walshChar_xor_right w x e
        _ = ∑ x : Fin 1024, (- walshChar w x) := by
          refine Finset.sum_congr rfl fun x _ ↦ by rw [he, mul_neg_one]
        _ = - ∑ x : Fin 1024, walshChar w x := Finset.sum_neg_distrib (f := walshChar w)
    linarith

private lemma list_foldl_add_eq_sum {α : Type*} (l : List α) (f : α → ℤ) (a : ℤ) :
    l.foldl (fun acc x ↦ acc + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons]
    rw [ih (a + f x)]
    ring

private lemma whtVal_eq_whtNat (y : Fin 1024) : whtVal y = whtNat y.val := by
  rw [whtVal, whtNat, list_foldl_add_eq_sum, list_foldl_add_eq_sum, zero_add, zero_add,
    ← baseStepsList_map_val, List.map_map]
  congr 1
  refine List.map_congr_left fun s _ ↦ ?_
  have hsum : ((Finset.range 10).sum fun k ↦ ((s.val >>> k) &&& 1) * ((y.val >>> k) &&& 1)) =
      popcount10 (s.val &&& y.val) := by
    rw [sum_dot_eq_sum_testBit, ← popcount10_eq_sum_testBit]
  rw [hsum]
  rfl

private lemma whtVal_cast_eq_sum (y : Fin 1024) :
    (whtVal y : ℝ) = ∑ s ∈ baseSteps, walshChar y s := by
  rw [baseSteps_def, List.sum_toFinset _ baseStepsList_nodup, whtVal, list_foldl_add_eq_sum,
    zero_add, Int.cast_list_sum, List.map_map]
  refine congrArg List.sum (List.map_congr_left fun s _ ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [walshChar, sum_dot_eq_sum_testBit]
  generalize ((Finset.range 10).sum fun k ↦ ((s.val &&& y.val).testBit k).toNat) = d
  rcases Nat.mod_two_eq_zero_or_one d with h0 | h1
  · obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero h0
    simp [hq, pow_mul]
  · have hq : d = 2 * (d / 2) + 1 := by omega
    have hmod : d % 2 = 1 := h1
    rw [hq] at hmod ⊢
    simp [hmod, pow_add, pow_mul]

/-- Every Walsh–Hadamard character `walshChar y` is an eigenvector of `baseGraph.adjMatrix ℝ`
with eigenvalue `whtVal y`. -/
theorem baseAdjMatrix_mulVec_walshChar (y : Fin 1024) :
    baseGraph.adjMatrix ℝ *ᵥ walshChar y = (whtVal y : ℝ) • walshChar y := by
  ext u
  rw [SimpleGraph.adjMatrix_mulVec_apply, Pi.smul_apply, smul_eq_mul, neighborFinset_baseGraph,
    Finset.sum_image (fun s₁ _ s₂ _ h ↦ by
      have h' := congrArg (u ^^^ ·) h
      simpa [fin1024_xor_cancel_left] using h'),
    whtVal_cast_eq_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [walshChar_xor_right, mul_comm]

private def checkPow2 : ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, base, p => p base
  | d + 1, base, p => checkPow2 d base p && checkPow2 d (base + 2 ^ d) p

private lemma checkPow2_iff : ∀ d base p,
    checkPow2 d base p = true ↔ ∀ k, base ≤ k → k < base + 2 ^ d → p k = true := by
  intro d
  induction d with
  | zero =>
    intro base p
    simp only [checkPow2, pow_zero]
    constructor
    · intro hp k hle hlt
      have heq : k = base := by omega
      exact heq ▸ hp
    · intro h
      exact h base le_rfl (by omega)
  | succ d ih =>
    intro base p
    simp only [checkPow2, Bool.and_eq_true, ih, pow_succ]
    constructor
    · rintro ⟨h1, h2⟩ k hlo hhi
      by_cases hmid : k < base + 2 ^ d
      · exact h1 k hlo hmid
      · exact h2 k (by omega) (by omega)
    · intro h
      exact ⟨fun k h1 h2 ↦ h k h1 (by omega), fun k h1 h2 ↦ h k (by omega) (by omega)⟩

private theorem whtNat_spec :
    checkPow2 10 0 (fun y ↦
      if y == 0 then whtNat y == 22
      else (whtNat y == -10) || (whtNat y == -2) || (whtNat y == 6)) = true := by
  decide +kernel

/-- The trivial Walsh–Hadamard character `walshChar 0` has eigenvalue `22`. -/
theorem whtVal_zero : whtVal 0 = 22 := by
  rw [whtVal_eq_whtNat]
  have h := (checkPow2_iff 10 0 _).mp whtNat_spec 0 (Nat.zero_le 0) (by decide)
  simpa using h

/-- Every nontrivial Walsh–Hadamard eigenvalue `whtVal y` (`y ≠ 0`) lies in `{-10, -2, 6}`. -/
theorem whtVal_mem_of_ne_zero {y : Fin 1024} (hy : y ≠ 0) :
    whtVal y = -10 ∨ whtVal y = -2 ∨ whtVal y = 6 := by
  rw [whtVal_eq_whtNat]
  have hy0 : y.val ≠ 0 := fun h ↦ hy (Fin.ext h)
  have h := (checkPow2_iff 10 0 _).mp whtNat_spec y.val (Nat.zero_le _) y.isLt
  simpa [hy0, Bool.or_eq_true, beq_iff_eq, or_assoc] using h

private lemma allOnes_mulVec_walshChar (y : Fin 1024) :
    (Matrix.of fun _ _ : Fin 1024 ↦ (1 : ℝ)) *ᵥ walshChar y =
      (if y = 0 then (1024 : ℝ) else 0) • walshChar y := by
  ext u
  simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, one_mul, Pi.smul_apply, smul_eq_mul]
  have hsum : (∑ x : Fin 1024, walshChar y x) = ∑ x : Fin 1024, walshChar 0 x * walshChar y x := by
    refine Finset.sum_congr rfl fun x _ ↦ by rw [walshChar_zero_left, one_mul]
  rw [hsum, walshChar_orthog]
  by_cases hy : y = 0
  · subst hy
    simp [walshChar_zero_left]
  · have hy0 : (0 : Fin 1024) ≠ y := fun h ↦ hy h.symm
    simp [hy, hy0]

private lemma poly_mulVec_of_eigen {M : Matrix (Fin 1024) (Fin 1024) ℝ}
    {v : Fin 1024 → ℝ} {c : ℝ} (hv : M *ᵥ v = c • v) (a : ℝ) :
    (M + a • (1 : Matrix (Fin 1024) (Fin 1024) ℝ)) *ᵥ v = (c + a) • v := by
  rw [Matrix.add_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec, ← add_smul]

private lemma poly_sub_mulVec_of_eigen {M : Matrix (Fin 1024) (Fin 1024) ℝ}
    {v : Fin 1024 → ℝ} {c : ℝ} (hv : M *ᵥ v = c • v) (a : ℝ) :
    (M - a • (1 : Matrix (Fin 1024) (Fin 1024) ℝ)) *ᵥ v = (c - a) • v := by
  rw [Matrix.sub_mulVec, hv, Matrix.smul_mulVec, Matrix.one_mulVec, ← sub_smul]

private lemma eq_zero_of_mulVec_walshChar_eq_zero {P : Matrix (Fin 1024) (Fin 1024) ℝ}
    (hP : ∀ y : Fin 1024, P *ᵥ walshChar y = 0) : P = 0 := by
  ext v u
  have heu : (1024 : ℝ) • Pi.single u (1 : ℝ) = ∑ y : Fin 1024, walshChar y u • walshChar y := by
    ext x
    simp only [Pi.smul_apply, Pi.single_apply, smul_eq_mul, Finset.sum_apply, mul_ite, mul_one,
      mul_zero]
    have hsum : (∑ y : Fin 1024, walshChar y u * walshChar y x) =
        ∑ y : Fin 1024, walshChar u y * walshChar x y := by
      refine Finset.sum_congr rfl fun y _ ↦ by rw [walshChar_symm u y, walshChar_symm x y]
    rw [hsum, walshChar_orthog]
    by_cases hux : u = x <;> simp [hux, eq_comm]
  have hmul : P *ᵥ ((1024 : ℝ) • Pi.single u (1 : ℝ)) = 0 := by
    rw [heu, Matrix.mulVec_sum]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [Matrix.mulVec_smul, hP y, smul_zero]
  rw [Matrix.mulVec_smul, Matrix.mulVec_single_one] at hmul
  have hv := congrFun hmul v
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply, Matrix.col_apply, mul_eq_zero] at hv
  rcases hv with h1024 | hvu
  · norm_num at h1024
  · simpa using hvu

/-- The Hoffman cubic identity `(A + 10I)(A + 2I)(A - 6I) = 12J` for `A = baseGraph.adjMatrix ℝ`.
-/
theorem baseAdjMatrix_cubic :
    (baseGraph.adjMatrix ℝ + (10 : ℝ) • 1) *
      (baseGraph.adjMatrix ℝ + (2 : ℝ) • 1) *
      (baseGraph.adjMatrix ℝ - (6 : ℝ) • 1) =
      (12 : ℝ) • Matrix.of fun _ _ : Fin 1024 ↦ (1 : ℝ) := by
  set A := baseGraph.adjMatrix ℝ
  set J := Matrix.of fun _ _ : Fin 1024 ↦ (1 : ℝ)
  rw [← sub_eq_zero]
  refine eq_zero_of_mulVec_walshChar_eq_zero fun y ↦ ?_
  rw [Matrix.sub_mulVec, Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]
  have hA := baseAdjMatrix_mulVec_walshChar y
  rw [poly_sub_mulVec_of_eigen hA 6, Matrix.mulVec_smul, poly_mulVec_of_eigen hA 2,
    smul_smul, Matrix.mulVec_smul, poly_mulVec_of_eigen hA 10, smul_smul,
    Matrix.smul_mulVec, allOnes_mulVec_walshChar y, smul_smul]
  by_cases hy : y = 0
  · subst hy
    rw [whtVal_zero]
    norm_num
  · simp only [hy, ↓reduceIte, mul_zero, zero_smul, sub_zero]
    rcases whtVal_mem_of_ne_zero hy with h | h | h <;> simp [h]

/-! ### Walk-tuple counts and the pointwise identity -/

/-- The number `N_ℓ(x)` of `ℓ`-tuples `(s₁, ..., s_ℓ) ∈ baseSteps^ℓ` whose XOR sum equals `x`.
-/
def walkTupleCount (ℓ : ℕ) (x : Fin 1024) : ℕ :=
  Fintype.card { t : Fin ℓ → baseSteps // Fin.foldl ℓ (fun acc i ↦ acc ^^^ (t i).1) 0 = x }

/-- Definitional unfolding of `walkTupleCount`. -/
theorem walkTupleCount_def (ℓ : ℕ) (x : Fin 1024) :
    walkTupleCount ℓ x =
      Fintype.card { t : Fin ℓ → baseSteps // Fin.foldl ℓ (fun acc i ↦ acc ^^^ (t i).1) 0 = x } :=
  rfl

private lemma fin_foldl_xor_shift {n : ℕ} (f : Fin n → Fin 1024) (init : Fin 1024) :
    Fin.foldl n (fun acc i ↦ acc ^^^ f i) init =
      init ^^^ Fin.foldl n (fun acc i ↦ acc ^^^ f i) 0 := by
  induction n generalizing init with
  | zero => simp [fin1024_xor_zero]
  | succ n ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ, ih (fun i ↦ f i.succ) (init ^^^ f 0),
      ih (fun i ↦ f i.succ) (0 ^^^ f 0), fin1024_zero_xor, fin1024_xor_assoc]

/-- Evaluation of `walkTupleCount 0`: indicator of `{0}`. -/
@[simp, grind =]
theorem walkTupleCount_zero (x : Fin 1024) :
    walkTupleCount 0 x = if x = 0 then 1 else 0 := by
  rw [walkTupleCount_def]
  by_cases hx : x = 0
  · subst hx
    simp only [↓reduceIte, Fintype.card_eq_one_iff]
    refine ⟨⟨Fin.elim0, rfl⟩, fun ⟨t, _⟩ ↦ Subtype.ext (funext fun i ↦ i.elim0)⟩
  · simp only [hx, ↓reduceIte, Fintype.card_eq_zero_iff]
    exact ⟨fun ⟨_, h⟩ ↦ hx h.symm⟩

/-- Recurrence for `walkTupleCount (n + 1)`. -/
theorem walkTupleCount_succ (n : ℕ) (x : Fin 1024) :
    walkTupleCount (n + 1) x = ∑ s : baseSteps, walkTupleCount n (s.1 ^^^ x) := by
  rw [walkTupleCount_def]
  let e : { t : Fin (n + 1) → baseSteps //
      Fin.foldl (n + 1) (fun acc i ↦ acc ^^^ (t i).1) 0 = x } ≃
      Σ s : baseSteps, { t' : Fin n → baseSteps //
        Fin.foldl n (fun acc i ↦ acc ^^^ (t' i).1) 0 = s.1 ^^^ x } :=
    { toFun := fun ⟨t, ht⟩ ↦ ⟨t 0, fun i ↦ t i.succ, by
        rw [Fin.foldl_succ, fin1024_zero_xor, fin_foldl_xor_shift] at ht
        exact (fin1024_xor_eq_iff _ _ _).mp ht⟩
      invFun := fun ⟨s, t', ht'⟩ ↦ ⟨Fin.cons s t', by
        rw [Fin.foldl_succ, fin1024_zero_xor, fin_foldl_xor_shift]
        simp only [Fin.cons_zero, Fin.cons_succ]
        exact (fin1024_xor_eq_iff _ _ _).mpr ht'⟩
      left_inv := fun ⟨t, _⟩ ↦ Subtype.ext (funext (Fin.cases rfl fun _ ↦ rfl))
      right_inv := fun ⟨s, t', _⟩ ↦ by ext <;> simp }
  rw [Fintype.card_congr e, Fintype.card_sigma]
  rfl

/-- Evaluation of `walkTupleCount 1`: indicator of `baseSteps`. -/
@[simp, grind =]
theorem walkTupleCount_one (x : Fin 1024) :
    walkTupleCount 1 x = if x ∈ baseSteps then 1 else 0 := by
  rw [walkTupleCount_succ]
  simp only [walkTupleCount_zero]
  by_cases hx : x ∈ baseSteps
  · simp only [hx, ↓reduceIte]
    rw [Finset.sum_eq_single ⟨x, hx⟩]
    · simp [fin1024_xor_self]
    · intro s _ hs
      have hne : s.1 ^^^ x ≠ 0 := fun h ↦ hs (Subtype.ext (by
        have h' := congrArg (· ^^^ x) h
        simpa [fin1024_xor_assoc, fin1024_xor_self, fin1024_xor_zero, fin1024_zero_xor] using h'))
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  · simp only [hx, ↓reduceIte]
    refine Finset.sum_eq_zero fun s _ ↦ ?_
    have hne : s.1 ^^^ x ≠ 0 := fun h ↦ hx (by
      have h' := congrArg (s.1 ^^^ ·) h
      have hsx : x = s.1 := by
        simpa [fin1024_xor_cancel_left, fin1024_xor_zero] using h'
      exact hsx ▸ s.2)
    simp [hne]

/-- The `(u, v)` entry of `(baseGraph.adjMatrix ℕ) ^ ℓ` equals `walkTupleCount ℓ (u ^^^ v)`. -/
theorem adjMatrix_pow_apply_eq_walkTupleCount (ℓ : ℕ) (u v : Fin 1024) :
    (baseGraph.adjMatrix ℕ ^ ℓ) u v = walkTupleCount ℓ (u ^^^ v) := by
  induction ℓ generalizing u with
  | zero =>
    rw [pow_zero, Matrix.one_apply, walkTupleCount_zero]
    by_cases huv : u = v
    · subst huv
      simp [fin1024_xor_self]
    · have hne : u ^^^ v ≠ 0 := fun h ↦ huv (by
        have h' := congrArg (u ^^^ ·) h
        simpa [fin1024_xor_cancel_left, fin1024_xor_zero] using h'.symm)
      simp [huv, hne]
  | succ n ih =>
    rw [pow_succ', SimpleGraph.adjMatrix_mul_apply, neighborFinset_baseGraph,
      Finset.sum_image (fun s₁ _ s₂ _ h ↦ by
        have h' := congrArg (u ^^^ ·) h
        simpa [fin1024_xor_cancel_left] using h'),
      walkTupleCount_succ, ← Finset.sum_coe_sort baseSteps]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [ih (u ^^^ s.1), fin1024_xor_comm u s.1, fin1024_xor_assoc]

/-- The number of walks of length `ℓ` from `u` to `v` in `baseGraph` equals
`walkTupleCount ℓ (u ^^^ v)`. -/
theorem card_walk_eq_walkTupleCount (ℓ : ℕ) (u v : Fin 1024) :
    Fintype.card { p : baseGraph.Walk u v | p.length = ℓ } = walkTupleCount ℓ (u ^^^ v) := by
  have h := (baseGraph.adjMatrix_pow_apply_eq_card_walk (α := ℕ) ℓ u v).symm
  simp only [Nat.cast_id] at h
  rw [h, adjMatrix_pow_apply_eq_walkTupleCount]

private lemma adjMatrix_real_pow_apply (ℓ : ℕ) (u v : Fin 1024) :
    (baseGraph.adjMatrix ℝ ^ ℓ) u v = (walkTupleCount ℓ (u ^^^ v) : ℝ) := by
  rw [SimpleGraph.adjMatrix_pow_apply_eq_card_walk, card_walk_eq_walkTupleCount]

private lemma mul_mulVec_of_eigen {M₁ M₂ : Matrix (Fin 1024) (Fin 1024) ℝ}
    {v : Fin 1024 → ℝ} {c₁ c₂ : ℝ} (h₁ : M₁ *ᵥ v = c₁ • v) (h₂ : M₂ *ᵥ v = c₂ • v) :
    (M₁ * M₂) *ᵥ v = (c₁ * c₂) • v := by
  rw [← Matrix.mulVec_mulVec, h₂, Matrix.mulVec_smul, h₁, smul_smul, mul_comm]

/-- Pointwise identity `N_3(x) + 6 N_2(x) - 52 N_1(x) - 120 N_0(x) = 12` for all `x : Fin 1024`. -/
theorem base_eq_pointwise (x : Fin 1024) :
    (walkTupleCount 3 x : ℤ) + 6 * (walkTupleCount 2 x : ℤ) -
      52 * (walkTupleCount 1 x : ℤ) - 120 * (walkTupleCount 0 x : ℤ) = 12 := by
  have hcubic := baseAdjMatrix_cubic
  set A := baseGraph.adjMatrix ℝ
  have hexp : (A + (10 : ℝ) • 1) * (A + (2 : ℝ) • 1) * (A - (6 : ℝ) • 1) =
      A ^ 3 + (6 : ℝ) • A ^ 2 - (52 : ℝ) • A -
        (120 : ℝ) • (1 : Matrix (Fin 1024) (Fin 1024) ℝ) := by
    simp only [pow_succ, pow_zero, mul_add, add_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one, mul_assoc]
    module
  rw [hexp] at hcubic
  have h0x := congrFun (congrFun hcubic 0) x
  simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Matrix.of_apply,
    mul_one] at h0x
  have h3 := adjMatrix_real_pow_apply 3 0 x
  have h2 := adjMatrix_real_pow_apply 2 0 x
  have h1 : A 0 x = (walkTupleCount 1 (0 ^^^ x) : ℝ) := by
    simpa only [pow_one] using adjMatrix_real_pow_apply 1 0 x
  have h0 : (1 : Matrix (Fin 1024) (Fin 1024) ℝ) 0 x = (walkTupleCount 0 (0 ^^^ x) : ℝ) := by
    simpa only [pow_zero] using adjMatrix_real_pow_apply 0 0 x
  rw [fin1024_zero_xor] at h3 h2 h1 h0
  rw [h3, h2, h1, h0] at h0x
  exact_mod_cast h0x

/-! ### Positive semidefinite certificate matrix and SOS identity -/

/-- The shifted adjacency matrix `M = A + 10I` of `baseGraph`. -/
def baseMatrix : Matrix (Fin 1024) (Fin 1024) ℝ :=
  baseGraph.adjMatrix ℝ + (10 : ℝ) • 1

/-- Definitional unfolding of `baseMatrix`. -/
theorem baseMatrix_def : baseMatrix = baseGraph.adjMatrix ℝ + (10 : ℝ) • 1 :=
  rfl

/-- The remainder matrix `R = M² - 28M` from the sum-of-squares certificate for `M`. -/
def baseRemMatrix : Matrix (Fin 1024) (Fin 1024) ℝ :=
  baseMatrix ^ 2 - (28 : ℝ) • baseMatrix

/-- Definitional unfolding of `baseRemMatrix`. -/
theorem baseRemMatrix_def : baseRemMatrix = baseMatrix ^ 2 - (28 : ℝ) • baseMatrix :=
  rfl

/-- Expression of `baseRemMatrix` in terms of `baseGraph.adjMatrix ℝ`: `R = A² - 8A - 180I`. -/
theorem baseRemMatrix_eq_adjMatrix :
    baseRemMatrix =
      baseGraph.adjMatrix ℝ ^ 2 - (8 : ℝ) • baseGraph.adjMatrix ℝ - (180 : ℝ) • 1 := by
  rw [baseRemMatrix_def, baseMatrix_def]
  simp only [pow_succ, pow_zero, mul_add, add_mul, smul_mul_assoc,
    mul_smul_comm, one_mul, mul_one]
  module

private lemma baseMatrix_mul_allOnes :
    baseMatrix * (Matrix.of fun _ _ : Fin 1024 ↦ (1 : ℝ)) =
      (32 : ℝ) • Matrix.of fun _ _ : Fin 1024 ↦ (1 : ℝ) := by
  ext u v
  simp only [baseMatrix, Matrix.add_mul, smul_mul_assoc, Matrix.add_apply, Matrix.smul_apply,
    smul_eq_mul, Matrix.of_apply, mul_one]
  have hrow : (baseGraph.adjMatrix ℝ * Matrix.of fun _ _ : Fin 1024 ↦ (1 : ℝ)) u v = 22 := by
    rw [SimpleGraph.adjMatrix_mul_apply]
    simp [baseGraph_regular u]
  rw [hrow]
  norm_num

/-- Sum-of-squares identities `R² + 112 M² = 4096 M` and `(M + 4I)R + 240 M = 12 J`. -/
theorem base_rem_sos :
    baseRemMatrix ^ 2 + (112 : ℝ) • baseMatrix ^ 2 = (4096 : ℝ) • baseMatrix ∧
      (baseMatrix + (4 : ℝ) • 1) * baseRemMatrix + (240 : ℝ) • baseMatrix =
        (12 : ℝ) • Matrix.of fun _ _ : Fin 1024 ↦ (1 : ℝ) := by
  set M := baseMatrix
  set R := baseRemMatrix
  set J := Matrix.of fun _ _ : Fin 1024 ↦ (1 : ℝ)
  have hcubicM : M * (M - (8 : ℝ) • 1) * (M - (16 : ℝ) • 1) = (12 : ℝ) • J := by
    have h1 : M - (8 : ℝ) • 1 = baseGraph.adjMatrix ℝ + (2 : ℝ) • 1 := by
      ext i j
      simp [M, baseMatrix_def]
      ring
    have h2 : M - (16 : ℝ) • 1 = baseGraph.adjMatrix ℝ - (6 : ℝ) • 1 := by
      ext i j
      simp [M, baseMatrix_def]
      ring
    rw [h1, h2]
    exact baseAdjMatrix_cubic
  have hpart2 : (M + (4 : ℝ) • 1) * R + (240 : ℝ) • M = (12 : ℝ) • J := by
    have hlhs : (M + (4 : ℝ) • 1) * R + (240 : ℝ) • M =
        M * (M - (8 : ℝ) • 1) * (M - (16 : ℝ) • 1) := by
      simp only [R, baseRemMatrix_def, pow_succ, pow_zero, add_mul, mul_sub, sub_mul,
        smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
      module
    exact hlhs.trans hcubicM
  have hquartic : (M - (32 : ℝ) • 1) * (M * (M - (8 : ℝ) • 1) * (M - (16 : ℝ) • 1)) = 0 := by
    rw [hcubicM, Matrix.sub_mul, mul_smul_comm, baseMatrix_mul_allOnes,
      smul_mul_assoc, Matrix.one_mul, smul_smul, smul_smul]
    ext i j
    simp [J]
    norm_num
  have hpart1 : R ^ 2 + (112 : ℝ) • M ^ 2 = (4096 : ℝ) • M := by
    have hdiff : R ^ 2 + (112 : ℝ) • M ^ 2 - (4096 : ℝ) • M = 0 := by
      have h' : R ^ 2 + (112 : ℝ) • M ^ 2 - (4096 : ℝ) • M =
          (M - (32 : ℝ) • 1) * (M * (M - (8 : ℝ) • 1) * (M - (16 : ℝ) • 1)) := by
        simp only [R, baseRemMatrix_def, pow_succ, pow_zero, mul_sub, sub_mul,
          smul_mul_assoc, mul_smul_comm, one_mul, mul_one, mul_assoc]
        module
      exact h'.trans hquartic
    exact sub_eq_zero.mp hdiff
  exact ⟨hpart1, hpart2⟩

private lemma baseMatrix_isSymm : baseMatrix.IsSymm := by
  rw [baseMatrix_def]
  exact (baseGraph.isSymm_adjMatrix (α := ℝ)).add (Matrix.isSymm_one.smul 10)

private lemma baseRemMatrix_isSymm : baseRemMatrix.IsSymm := by
  rw [baseRemMatrix_eq_adjMatrix]
  have hA := baseGraph.isSymm_adjMatrix (α := ℝ)
  have hA2 : (baseGraph.adjMatrix ℝ ^ 2).IsSymm := by
    rw [pow_two, Matrix.IsSymm, Matrix.transpose_mul, hA.eq]
  exact (hA2.sub (hA.smul 8)).sub (Matrix.isSymm_one.smul 180)

/-- The matrix `baseMatrix = A + 10I` is positive semidefinite. -/
theorem baseMatrix_posSemidef : baseMatrix.PosSemidef := by
  have hR_psd : (baseRemMatrix ^ 2).PosSemidef := by
    have hsq : baseRemMatrix ^ 2 = baseRemMatrixᴴ * baseRemMatrix := by
      rw [pow_two, (Matrix.isHermitian_iff_isSymm.mpr baseRemMatrix_isSymm).eq]
    rw [hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hM_psd : (baseMatrix ^ 2).PosSemidef := by
    have hsq : baseMatrix ^ 2 = baseMatrixᴴ * baseMatrix := by
      rw [pow_two, (Matrix.isHermitian_iff_isSymm.mpr baseMatrix_isSymm).eq]
    rw [hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  have hsum : (4096 : ℝ) • baseMatrix = baseRemMatrix ^ 2 + (112 : ℝ) • baseMatrix ^ 2 :=
    base_rem_sos.1.symm
  have h4096 : ((4096 : ℝ) • baseMatrix).PosSemidef :=
    hsum ▸ hR_psd.add (hM_psd.smul (by norm_num))
  have hdiv : baseMatrix = (1 / 4096 : ℝ) • ((4096 : ℝ) • baseMatrix) := by
    rw [smul_smul]
    norm_num
  exact hdiv ▸ h4096.smul (by norm_num)

/-- `baseMatrix` is real symmetric and supported on `baseGraph`. -/
theorem baseMatrix_supported :
    baseMatrix.IsSymm ∧ ∀ u v : Fin 1024, u ≠ v → ¬ baseGraph.Adj u v → baseMatrix u v = 0 := by
  refine ⟨baseMatrix_isSymm, fun u v huv hnot ↦ ?_⟩
  simp only [baseMatrix_def, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, huv, ↓reduceIte,
    smul_zero, add_zero, SimpleGraph.adjMatrix_apply, hnot]

/-- The trace of `baseMatrix` is `10240 = 10 * 1024`. -/
theorem baseMatrix_trace : baseMatrix.trace = 10240 := by
  rw [baseMatrix_def, Matrix.trace_add, SimpleGraph.trace_adjMatrix, zero_add, Matrix.trace_smul]
  simp only [Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  norm_num

/-- The entry sum of `baseMatrix` is `32768 = 32 * 1024`. -/
theorem baseMatrix_sum : (∑ u : Fin 1024, ∑ v : Fin 1024, baseMatrix u v) = 32768 := by
  have h1 : ∀ u : Fin 1024, (∑ v : Fin 1024, baseMatrix u v) = 32 := by
    intro u
    have hm := congrFun (congrFun baseMatrix_mul_allOnes u) 0
    simpa [Matrix.mul_apply, Matrix.of_apply] using hm
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  norm_num

/-! ### Least eigenvalue and Hoffman bound note -/

/-- The real adjacency matrix `baseGraph.adjMatrix ℝ` is Hermitian. -/
theorem baseAdjMatrix_isHermitian : (baseGraph.adjMatrix ℝ).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr (baseGraph.isSymm_adjMatrix (α := ℝ))

private theorem whtNat_127 : whtNat 127 = -10 := by
  decide

/-- The adjacency matrix `baseGraph.adjMatrix ℝ` has a nontrivial eigenvector for eigenvalue `-10`.
-/
theorem baseAdjMatrix_mulVec_neg_ten :
    ∃ y : Fin 1024, walshChar y ≠ 0 ∧
      baseGraph.adjMatrix ℝ *ᵥ walshChar y = (-10 : ℝ) • walshChar y := by
  refine ⟨127, ?_, ?_⟩
  · intro h0
    have hz := congrFun h0 0
    rw [walshChar_zero_right, Pi.zero_apply] at hz
    norm_num at hz
  · have hv := baseAdjMatrix_mulVec_walshChar 127
    have hw : whtVal 127 = -10 := by
      rw [whtVal_eq_whtNat]
      exact whtNat_127
    simpa [hw] using hv

/-- `(A + 2I)(A - 6I) ≠ (3/8) J` because the left-hand side has integer diagonal entry `10`. -/
theorem baseAdjMatrix_add_two_mul_sub_six_ne :
    (baseGraph.adjMatrix ℝ + (2 : ℝ) • 1) * (baseGraph.adjMatrix ℝ - (6 : ℝ) • 1) ≠
      (3 / 8 : ℝ) • Matrix.of fun _ _ : Fin 1024 ↦ (1 : ℝ) := by
  intro h
  have h00 := congrFun (congrFun h 0) 0
  have hA2 : (baseGraph.adjMatrix ℝ ^ 2) 0 0 = 22 := by
    rw [adjMatrix_real_pow_apply, fin1024_xor_self]
    have h2 : walkTupleCount 2 0 = 22 := by
      rw [walkTupleCount_succ]
      simp only [walkTupleCount_one, fin1024_xor_zero]
      have hcard : (∑ s : baseSteps, if s.1 ∈ baseSteps then (1 : ℕ) else 0) = baseSteps.card := by
        simp
      rw [hcard, baseSteps_card]
    rw [h2]
    norm_num
  have hexp : (baseGraph.adjMatrix ℝ + (2 : ℝ) • 1) * (baseGraph.adjMatrix ℝ - (6 : ℝ) • 1) =
      baseGraph.adjMatrix ℝ ^ 2 - (4 : ℝ) • baseGraph.adjMatrix ℝ - (12 : ℝ) • 1 := by
    simp only [pow_succ, pow_zero, add_mul, mul_sub, smul_mul_assoc,
      mul_smul_comm, one_mul, mul_one]
    module
  rw [hexp] at h00
  simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, SimpleGraph.adjMatrix_apply,
    SimpleGraph.irrefl, ↓reduceIte, mul_zero, Matrix.one_apply_eq, mul_one, Matrix.of_apply,
    hA2] at h00
  norm_num at h00

/-- Every eigenvalue of `baseGraph.adjMatrix ℝ` belongs to `{22, 6, -2, -10}`. -/
theorem baseAdjMatrix_eigenvalues_mem (i : Fin 1024) :
    baseAdjMatrix_isHermitian.eigenvalues i ∈ ({22, 6, -2, -10} : Set ℝ) := by
  let A := baseGraph.adjMatrix ℝ
  let v : Fin 1024 → ℝ := ⇑(baseAdjMatrix_isHermitian.eigenvectorBasis i)
  let μ : ℝ := baseAdjMatrix_isHermitian.eigenvalues i
  have hv_ne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (baseAdjMatrix_isHermitian.eigenvectorBasis.orthonormal.ne_zero i)
  have hv_mul : A *ᵥ v = μ • v := baseAdjMatrix_isHermitian.mulVec_eigenvectorBasis i
  have hA_allOnes : A * Matrix.of (fun _ _ : Fin 1024 ↦ (1 : ℝ)) =
      (22 : ℝ) • Matrix.of fun _ _ : Fin 1024 ↦ (1 : ℝ) := by
    ext a b
    rw [SimpleGraph.adjMatrix_mul_apply]
    simp [baseGraph_regular a]
  have hquartic : (A - (22 : ℝ) • 1) *
      ((A + (10 : ℝ) • 1) * (A + (2 : ℝ) • 1) * (A - (6 : ℝ) • 1)) = 0 := by
    rw [baseAdjMatrix_cubic, Matrix.sub_mul, mul_smul_comm, hA_allOnes,
      smul_mul_assoc, Matrix.one_mul, smul_smul, smul_smul]
    ext a b
    simp
    norm_num
  have heig1 := poly_sub_mulVec_of_eigen hv_mul 6
  have heig2 := mul_mulVec_of_eigen (poly_mulVec_of_eigen hv_mul 2) heig1
  have heig3 : ((A + (10 : ℝ) • 1) * (A + (2 : ℝ) • 1) * (A - (6 : ℝ) • 1)) *ᵥ v =
      ((μ + 10) * ((μ + 2) * (μ - 6))) • v := by
    rw [Matrix.mul_assoc]
    exact mul_mulVec_of_eigen (poly_mulVec_of_eigen hv_mul 10) heig2
  have hzero : ((μ - 22) * ((μ + 10) * ((μ + 2) * (μ - 6)))) • v = 0 := by
    rw [← mul_mulVec_of_eigen (poly_sub_mulVec_of_eigen hv_mul 22) heig3, hquartic,
      Matrix.zero_mulVec]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases smul_eq_zero.mp hzero with hscal | hv0
  · rcases mul_eq_zero.mp hscal with h22 | h3
    · left; exact sub_eq_zero.mp h22
    · rcases mul_eq_zero.mp h3 with h10 | h26
      · right; right; right; exact eq_neg_of_add_eq_zero_left h10
      · rcases mul_eq_zero.mp h26 with h2 | h6
        · right; right; left; exact eq_neg_of_add_eq_zero_left h2
        · right; left; exact sub_eq_zero.mp h6
  · exact absurd hv0 hv_ne

private lemma least_eigenvalue_eq_of_ge_and_mem {V : Type*} [Fintype V] [DecidableEq V]
    [Nonempty V] {A : Matrix V V ℝ} (hA : A.IsHermitian) {μ : ℝ}
    (hge : ∀ j : V, μ ≤ hA.eigenvalues j) (hmem : μ ∈ spectrum ℝ A) :
    hA.eigenvalues₀ ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = μ := by
  let last : Fin (Fintype.card V) := ⟨Fintype.card V - 1, Nat.sub_lt Fintype.card_pos one_pos⟩
  have hmin : μ ≤ hA.eigenvalues₀ last := by
    let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
    simpa [Matrix.IsHermitian.eigenvalues, e] using hge (e last)
  rw [hA.spectrum_real_eq_range_eigenvalues] at hmem
  obtain ⟨i, hi⟩ := hmem
  have hle : hA.eigenvalues₀ last ≤ μ := by
    rw [← hi]
    simp only [Matrix.IsHermitian.eigenvalues]
    exact hA.eigenvalues₀_antitone (Nat.le_sub_one_of_lt (Fin.is_lt _))
  exact le_antisymm hle hmin

/-- The least eigenvalue of `baseGraph.adjMatrix ℝ` is `-10`. -/
theorem baseAdjMatrix_least_eigenvalue :
    baseAdjMatrix_isHermitian.eigenvalues₀
      ⟨Fintype.card (Fin 1024) - 1, Nat.sub_lt Fintype.card_pos one_pos⟩ = -10 := by
  let A := baseGraph.adjMatrix ℝ
  have hge : ∀ j : Fin 1024, (-10 : ℝ) ≤ baseAdjMatrix_isHermitian.eigenvalues j := by
    intro j
    have hmem := baseAdjMatrix_eigenvalues_mem j
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    rcases hmem with h | h | h | h <;> linarith
  obtain ⟨y, hy_ne, hy_eig⟩ := baseAdjMatrix_mulVec_neg_ten
  have hspec : (-10 : ℝ) ∈ spectrum ℝ A := by
    rw [spectrum.mem_iff]
    intro hunit
    have hinj : Function.Injective
        (algebraMap ℝ (Matrix (Fin 1024) (Fin 1024) ℝ) (-10) - A).mulVec :=
      Matrix.mulVec_injective_of_isUnit hunit
    have hmul : (algebraMap ℝ (Matrix (Fin 1024) (Fin 1024) ℝ) (-10) - A) *ᵥ walshChar y = 0 := by
      rw [Matrix.sub_mulVec, Algebra.algebraMap_eq_smul_one, Matrix.smul_mulVec,
        Matrix.one_mulVec, hy_eig, sub_self]
    exact hy_ne (hinj (hmul.trans (Matrix.mulVec_zero _).symm))
  exact least_eigenvalue_eq_of_ge_and_mem baseAdjMatrix_isHermitian hge hspec

end Papers.arxiv_2609_20690
