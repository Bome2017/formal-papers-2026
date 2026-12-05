module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Samuel Korsky, "Positive Lower Density for
   Hofstadter's $ab-1$ Problem", arXiv:2608.07910v1, https://arxiv.org/abs/2608.07910v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Order.Interval.Finset.Fin
public import Papers.arxiv_2608_07910.AffineMaps

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Set.Lattice.Image
import Mathlib.Data.Set.Lattice.Indexed
import Mathlib.Order.Interval.Set.LinearOrder
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Finite Interval Coding for Hofstadter's $ab - 1$ Problem

This module formalizes the $19$-interval partition of $[1/9, 1)$, the four multiplier assignments
$\alpha_0, \alpha_1, \alpha_2, \alpha_3$, the $23$ exact interval covering identities, and the
corresponding inverse-branch partitions.

## Main declarations

* `IntervalState`, `Assignment`: index types `Fin 19` and `Fin 4` for the $19$ coding intervals
  and four multiplier assignments.
* `endpoint`, `endpointReal`, `endpoint_strictMono`, `endpointReal_strictMono`: strictly increasing
  sequence of $20$ rational endpoints $(e_1, \dots, e_{20})$ partitioning $[1/9, 1)$.
* `stateInterval`, `intervalLen`, `intervalLenReal`, `biUnion_Icc_stateInterval`,
  `sum_Icc_intervalLen`: half-open intervals $K_{i + 1} = [e_{i + 1}, e_{i + 2})$, lengths,
  disjointness, and contiguous union/length telescoping.
* `multiplier`, `imageLo`, `imageHi`, `affineStep_image_stateInterval`,
  `stateInterval_subset_image_iff`, `biUnion_invStep_stateInterval`: multiplier assignments,
  image index bounds, exact forward interval covering $T_{a_i^{(\alpha)}}(K_i) = \bigcup_{j = r}^s
  K_j$, and inverse-branch partitions.
* `codingTable`, `codingTable_length`, `affineStep_image_of_mem_codingTable`: explicit $23$-row
  interval coding table and verified forward covering identity on every row.

## Source correspondence

* Section 2 (A Finite Interval Coding): endpoints $e_1, \dots, e_{20}$, intervals $K_1, \dots,
  K_{19}$, the $23$ exact interval identities, assignments $\alpha_0, \dots, \alpha_3$, and
  inverse-branch partitions $K_i = \bigcup_{j = r}^s h_{a_i^{(\alpha)}}(K_j)$.
-/

@[expose] public section

open scoped BigOperators
open Function Set

namespace Papers.arxiv_2608_07910

/-- Index type `Fin 19` for the $19$ coding intervals $K_1, \dots, K_{19}$ (0-indexed). -/
abbrev IntervalState := Fin 19

/-- Index type `Fin 4` for the four multiplier assignments $\alpha_0, \alpha_1, \alpha_2, \alpha_3$.
-/
abbrev Assignment := Fin 4

/-- Exact rational endpoints $(e_1, \dots, e_{20})$ partitioning $[1/9, 1)$ into $19$ intervals. -/
def endpoint (k : Fin 20) : ℚ :=
  match k.val with
  | 0 => 1 / 9
  | 1 => 10 / 81
  | 2 => 1 / 7
  | 3 => 1 / 5
  | 4 => 2 / 9
  | 5 => 2 / 7
  | 6 => 1 / 3
  | 7 => 10 / 27
  | 8 => 2 / 5
  | 9 => 11 / 27
  | 10 => 3 / 7
  | 11 => 37 / 81
  | 12 => 5 / 9
  | 13 => 3 / 5
  | 14 => 2 / 3
  | 15 => 19 / 27
  | 16 => 59 / 81
  | 17 => 4 / 5
  | 18 => 23 / 27
  | _ => 1

/-- Definitional equality for `endpoint`. -/
theorem endpoint_def :
    endpoint = fun k : Fin 20 ↦
      match k.val with
      | 0 => 1 / 9
      | 1 => 10 / 81
      | 2 => 1 / 7
      | 3 => 1 / 5
      | 4 => 2 / 9
      | 5 => 2 / 7
      | 6 => 1 / 3
      | 7 => 10 / 27
      | 8 => 2 / 5
      | 9 => 11 / 27
      | 10 => 3 / 7
      | 11 => 37 / 81
      | 12 => 5 / 9
      | 13 => 3 / 5
      | 14 => 2 / 3
      | 15 => 19 / 27
      | 16 => 59 / 81
      | 17 => 4 / 5
      | 18 => 23 / 27
      | _ => 1 :=
  rfl

/-- Evaluation of `endpoint`. -/
theorem endpoint_apply (k : Fin 20) :
    endpoint k =
      match k.val with
      | 0 => 1 / 9
      | 1 => 10 / 81
      | 2 => 1 / 7
      | 3 => 1 / 5
      | 4 => 2 / 9
      | 5 => 2 / 7
      | 6 => 1 / 3
      | 7 => 10 / 27
      | 8 => 2 / 5
      | 9 => 11 / 27
      | 10 => 3 / 7
      | 11 => 37 / 81
      | 12 => 5 / 9
      | 13 => 3 / 5
      | 14 => 2 / 3
      | 15 => 19 / 27
      | 16 => 59 / 81
      | 17 => 4 / 5
      | 18 => 23 / 27
      | _ => 1 :=
  rfl

/-- Real coercion of `endpoint`. -/
noncomputable def endpointReal (k : Fin 20) : ℝ :=
  (endpoint k : ℝ)

/-- Definitional equality for `endpointReal`. -/
theorem endpointReal_def : endpointReal = fun k : Fin 20 ↦ (endpoint k : ℝ) :=
  rfl

/-- Evaluation of `endpointReal`. -/
@[simp, grind =]
theorem endpointReal_apply (k : Fin 20) : endpointReal k = (endpoint k : ℝ) :=
  rfl

/-- The rational endpoint sequence $e_1 < e_2 < \dots < e_{20}$ is strictly increasing. -/
theorem endpoint_strictMono : StrictMono endpoint :=
  Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> norm_num [endpoint_apply]

/-- The real endpoint sequence $e_1 < e_2 < \dots < e_{20}$ is strictly increasing. -/
theorem endpointReal_strictMono : StrictMono endpointReal :=
  fun _ _ h ↦ Rat.cast_lt.mpr (endpoint_strictMono h)

/-- The $i$-th half-open coding interval $K_{i + 1} = [e_{i + 1}, e_{i + 2}) \subseteq \mathbb{R}$.
-/
noncomputable def stateInterval (i : Fin 19) : Set ℝ :=
  Set.Ico (endpointReal i.castSucc) (endpointReal i.succ)

/-- Definitional equality for `stateInterval`. -/
theorem stateInterval_def (i : Fin 19) :
    stateInterval i = Set.Ico (endpointReal i.castSucc) (endpointReal i.succ) :=
  rfl

/-- Membership characterization for `stateInterval`. -/
@[simp, grind =]
theorem mem_stateInterval_iff (i : Fin 19) (x : ℝ) :
    x ∈ stateInterval i ↔ endpointReal i.castSucc ≤ x ∧ x < endpointReal i.succ :=
  Set.mem_Ico

/-- Rational length $|K_{i + 1}| = e_{i + 2} - e_{i + 1}$ of the $i$-th coding interval. -/
def intervalLen (i : Fin 19) : ℚ :=
  endpoint i.succ - endpoint i.castSucc

/-- Definitional equality for `intervalLen`. -/
theorem intervalLen_def (i : Fin 19) : intervalLen i = endpoint i.succ - endpoint i.castSucc :=
  rfl

/-- Real length $|K_{i + 1}|$ of the $i$-th coding interval. -/
noncomputable def intervalLenReal (i : Fin 19) : ℝ :=
  (intervalLen i : ℝ)

/-- Definitional equality for `intervalLenReal`. -/
theorem intervalLenReal_def (i : Fin 19) : intervalLenReal i = (intervalLen i : ℝ) :=
  rfl

/-- Expansion of `intervalLenReal` in terms of `endpointReal`. -/
theorem intervalLenReal_eq_sub (i : Fin 19) :
    intervalLenReal i = endpointReal i.succ - endpointReal i.castSucc := by
  simp [intervalLenReal_def, intervalLen_def]

/-- Every coding interval has strictly positive rational length. -/
theorem intervalLen_pos (i : Fin 19) : 0 < intervalLen i :=
  sub_pos.mpr (endpoint_strictMono (Fin.castSucc_lt_succ (i := i)))

/-- Every coding interval has strictly positive real length. -/
theorem intervalLenReal_pos (i : Fin 19) : 0 < intervalLenReal i :=
  Rat.cast_pos.mpr (intervalLen_pos i)

/-- Every coding interval $K_{i + 1}$ is nonempty. -/
theorem stateInterval_nonempty (i : Fin 19) : (stateInterval i).Nonempty :=
  Set.nonempty_Ico.mpr (endpointReal_strictMono (Fin.castSucc_lt_succ (i := i)))

/-- Distinct coding intervals $K_i$ and $K_j$ are disjoint. -/
theorem pairwise_disjoint_stateInterval : Pairwise (Disjoint on stateInterval) := by
  intro i j hij
  wlog hlt : i < j generalizing i j
  · exact (this hij.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)).symm
  rw [onFun, stateInterval_def, stateInterval_def, Set.disjoint_left]
  intro x hx₁ hx₂
  have hle : endpointReal i.succ ≤ endpointReal j.castSucc :=
    endpointReal_strictMono.monotone (Fin.succ_le_castSucc_iff.mpr hlt)
  linarith [hx₁.2, hx₂.1]

private theorem fin_Icc_eq_insert {lo hi : Fin 19} {d : ℕ} (hd : hi.val = lo.val + (d + 1)) :
    let hi' : Fin 19 := ⟨lo.val + d, by omega⟩
    lo ≤ hi' ∧
      Finset.Icc lo hi = insert hi (Finset.Icc lo hi') ∧
      hi ∉ Finset.Icc lo hi' ∧
      hi'.succ = hi.castSucc := by
  intro hi'
  refine ⟨Fin.le_iff_val_le_val.mpr (by simp [hi']), ?_, ?_, ?_⟩
  · ext j
    simp only [Finset.mem_Icc, Finset.mem_insert, Fin.le_iff_val_le_val, Fin.ext_iff, hi']
    omega
  · simp only [Finset.mem_Icc, Fin.le_iff_val_le_val, hi']
    omega
  · exact Fin.ext (by simp [hi']; omega)

/-- Contiguous union identity $\bigcup_{j = r}^s K_j = [e_r, e_{s + 1})$ for $r \le s$. -/
theorem biUnion_Icc_stateInterval {lo hi : Fin 19} (h : lo ≤ hi) :
    (⋃ j ∈ Finset.Icc lo hi, stateInterval j) =
      Set.Ico (endpointReal lo.castSucc) (endpointReal hi.succ) := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp h)
  induction d generalizing hi with
  | zero =>
    have h_eq : hi = lo := Fin.ext (by omega)
    subst h_eq
    simp [stateInterval_def]
  | succ d ih =>
    let hi' : Fin 19 := ⟨lo.val + d, by omega⟩
    obtain ⟨h_le', hIcc, _, hsucc⟩ := fin_Icc_eq_insert hd
    rw [hIcc, Finset.set_biUnion_insert, Set.union_comm, ih h_le' rfl, stateInterval_def, hsucc]
    exact Set.Ico_union_Ico_eq_Ico
      (endpointReal_strictMono.monotone (Fin.castSucc_le_castSucc_iff.mpr h))
      (endpointReal_strictMono (Fin.castSucc_lt_succ (i := hi))).le

/-- Telescoping rational length sum $\sum_{j = r}^s |K_j| = e_{s + 1} - e_r$ for $r \le s$. -/
theorem sum_Icc_intervalLen {lo hi : Fin 19} (h : lo ≤ hi) :
    ∑ j ∈ Finset.Icc lo hi, intervalLen j = endpoint hi.succ - endpoint lo.castSucc := by
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le (Fin.le_iff_val_le_val.mp h)
  induction d generalizing hi with
  | zero =>
    have h_eq : hi = lo := Fin.ext (by omega)
    subst h_eq
    simp [intervalLen_def]
  | succ d ih =>
    let hi' : Fin 19 := ⟨lo.val + d, by omega⟩
    obtain ⟨h_le', hIcc, hnotMem, hsucc⟩ := fin_Icc_eq_insert hd
    rw [hIcc, Finset.sum_insert hnotMem, ih h_le' rfl, intervalLen_def, hsucc]
    ring

/-- Multiplier $a_i^{(\alpha)} \in \{2, 3, 5, 9, 14\}$ prescribed by assignment $\alpha \in
\{\alpha_0, \alpha_1, \alpha_2, \alpha_3\}$ at state $K_{i + 1}$:
$\alpha_0 = (14, 5, 3)$, $\alpha_1 = (9, 5, 3)$, $\alpha_2 = (14, 3, 3)$, $\alpha_3 = (14, 5, 2)$
at $(K_2, K_8, K_{13}\text{--}K_{14})$. -/
def multiplier (α : Fin 4) (i : Fin 19) : ℕ :=
  if α = 1 ∧ i = 1 then 9
  else if α = 2 ∧ i = 7 then 3
  else if α = 3 ∧ (i = 12 ∨ i = 13) then 2
  else match i.val with
    | 0 | 1 => 14
    | 2 | 3 => 9
    | 4 | 5 | 6 | 7 => 5
    | 8 | 9 | 10 | 11 | 12 | 13 => 3
    | _ => 2

/-- Definitional equality for `multiplier`. -/
theorem multiplier_def :
    multiplier = fun (α : Fin 4) (i : Fin 19) ↦
      if α = 1 ∧ i = 1 then 9
      else if α = 2 ∧ i = 7 then 3
      else if α = 3 ∧ (i = 12 ∨ i = 13) then 2
      else match i.val with
        | 0 | 1 => 14
        | 2 | 3 => 9
        | 4 | 5 | 6 | 7 => 5
        | 8 | 9 | 10 | 11 | 12 | 13 => 3
        | _ => 2 :=
  rfl

/-- Evaluation of `multiplier`. -/
theorem multiplier_apply (α : Fin 4) (i : Fin 19) :
    multiplier α i =
      if α = 1 ∧ i = 1 then 9
      else if α = 2 ∧ i = 7 then 3
      else if α = 3 ∧ (i = 12 ∨ i = 13) then 2
      else match i.val with
        | 0 | 1 => 14
        | 2 | 3 => 9
        | 4 | 5 | 6 | 7 => 5
        | 8 | 9 | 10 | 11 | 12 | 13 => 3
        | _ => 2 :=
  rfl

/-- First interval index $r$ (0-indexed) in the image range $T_{a_i^{(\alpha)}}(K_i) = K_r \cup
\cdots \cup K_s$. -/
def imageLo (α : Fin 4) (i : Fin 19) : Fin 19 :=
  if α = 1 ∧ i = 1 then 0
  else if α = 2 ∧ i = 7 then 0
  else if α = 3 ∧ i = 12 then 0
  else if α = 3 ∧ i = 13 then 3
  else match i.val with
    | 0 => 12
    | 1 => 16
    | 2 => 5
    | 3 => 17
    | 4 => 0
    | 5 => 10
    | 6 => 14
    | 7 => 18
    | 8 => 3
    | 9 => 4
    | 10 => 5
    | 11 => 7
    | 12 => 14
    | 13 => 17
    | 14 => 6
    | 15 => 9
    | 16 => 11
    | 17 => 13
    | _ => 15

/-- Definitional equality for `imageLo`. -/
theorem imageLo_def :
    imageLo = fun (α : Fin 4) (i : Fin 19) ↦
      if α = 1 ∧ i = 1 then 0
      else if α = 2 ∧ i = 7 then 0
      else if α = 3 ∧ i = 12 then 0
      else if α = 3 ∧ i = 13 then 3
      else match i.val with
        | 0 => 12
        | 1 => 16
        | 2 => 5
        | 3 => 17
        | 4 => 0
        | 5 => 10
        | 6 => 14
        | 7 => 18
        | 8 => 3
        | 9 => 4
        | 10 => 5
        | 11 => 7
        | 12 => 14
        | 13 => 17
        | 14 => 6
        | 15 => 9
        | 16 => 11
        | 17 => 13
        | _ => 15 :=
  rfl

/-- Evaluation of `imageLo`. -/
theorem imageLo_apply (α : Fin 4) (i : Fin 19) :
    imageLo α i =
      if α = 1 ∧ i = 1 then 0
      else if α = 2 ∧ i = 7 then 0
      else if α = 3 ∧ i = 12 then 0
      else if α = 3 ∧ i = 13 then 3
      else match i.val with
        | 0 => 12
        | 1 => 16
        | 2 => 5
        | 3 => 17
        | 4 => 0
        | 5 => 10
        | 6 => 14
        | 7 => 18
        | 8 => 3
        | 9 => 4
        | 10 => 5
        | 11 => 7
        | 12 => 14
        | 13 => 17
        | 14 => 6
        | 15 => 9
        | 16 => 11
        | 17 => 13
        | _ => 15 :=
  rfl

/-- Last interval index $s$ (0-indexed) in the image range $T_{a_i^{(\alpha)}}(K_i) = K_r \cup
\cdots \cup K_s$. -/
def imageHi (α : Fin 4) (i : Fin 19) : Fin 19 :=
  if α = 1 ∧ i = 1 then 4
  else if α = 2 ∧ i = 7 then 2
  else if α = 3 ∧ i = 12 then 2
  else if α = 3 ∧ i = 13 then 5
  else match i.val with
    | 0 => 15
    | 1 => 18
    | 2 => 16
    | 3 => 18
    | 4 => 9
    | 5 => 13
    | 6 => 17
    | 7 => 18
    | 8 => 3
    | 9 => 4
    | 10 => 6
    | 11 => 13
    | 12 => 16
    | 13 => 18
    | 14 => 8
    | 15 => 10
    | 16 => 12
    | 17 => 14
    | _ => 18

/-- Definitional equality for `imageHi`. -/
theorem imageHi_def :
    imageHi = fun (α : Fin 4) (i : Fin 19) ↦
      if α = 1 ∧ i = 1 then 4
      else if α = 2 ∧ i = 7 then 2
      else if α = 3 ∧ i = 12 then 2
      else if α = 3 ∧ i = 13 then 5
      else match i.val with
        | 0 => 15
        | 1 => 18
        | 2 => 16
        | 3 => 18
        | 4 => 9
        | 5 => 13
        | 6 => 17
        | 7 => 18
        | 8 => 3
        | 9 => 4
        | 10 => 6
        | 11 => 13
        | 12 => 16
        | 13 => 18
        | 14 => 8
        | 15 => 10
        | 16 => 12
        | 17 => 14
        | _ => 18 :=
  rfl

/-- Evaluation of `imageHi`. -/
theorem imageHi_apply (α : Fin 4) (i : Fin 19) :
    imageHi α i =
      if α = 1 ∧ i = 1 then 4
      else if α = 2 ∧ i = 7 then 2
      else if α = 3 ∧ i = 12 then 2
      else if α = 3 ∧ i = 13 then 5
      else match i.val with
        | 0 => 15
        | 1 => 18
        | 2 => 16
        | 3 => 18
        | 4 => 9
        | 5 => 13
        | 6 => 17
        | 7 => 18
        | 8 => 3
        | 9 => 4
        | 10 => 6
        | 11 => 13
        | 12 => 16
        | 13 => 18
        | 14 => 8
        | 15 => 10
        | 16 => 12
        | 17 => 14
        | _ => 18 :=
  rfl

/-- Every prescribed multiplier `multiplier α i` belongs to `{2, 3, 5, 9, 14}`. -/
theorem isAllowedMultiplier_multiplier (α : Fin 4) (i : Fin 19) :
    isAllowedMultiplier (multiplier α i) := by
  revert α i
  decide

/-- Every prescribed multiplier is at least $2$. -/
theorem two_le_multiplier (α : Fin 4) (i : Fin 19) : 2 ≤ multiplier α i :=
  two_le_of_isAllowedMultiplier (isAllowedMultiplier_multiplier α i)

/-- Every prescribed multiplier is strictly positive. -/
theorem multiplier_pos (α : Fin 4) (i : Fin 19) : 0 < multiplier α i :=
  pos_of_isAllowedMultiplier (isAllowedMultiplier_multiplier α i)

/-- For every assignment $\alpha$ and state $i$, the image range satisfies
`imageLo α i ≤ imageHi α i`. -/
theorem imageLo_le_imageHi (α : Fin 4) (i : Fin 19) : imageLo α i ≤ imageHi α i := by
  revert α i
  decide

private theorem multiplier_eq_zero_of_not_override {α : Fin 4} {i : Fin 19}
    (h1 : ¬(α = 1 ∧ i = 1)) (h2 : ¬(α = 2 ∧ i = 7))
    (h3 : ¬(α = 3 ∧ i = 12)) (h4 : ¬(α = 3 ∧ i = 13)) :
    multiplier α i = multiplier 0 i ∧
      imageLo α i = imageLo 0 i ∧ imageHi α i = imageHi 0 i := by
  revert α i h1 h2 h3 h4
  decide

private theorem eq_of_override_cases {P : Fin 4 → Fin 19 → Prop}
    (h0 : ∀ i : Fin 19, P 0 i)
    (h11 : P 1 1) (h27 : P 2 7) (h312 : P 3 12) (h313 : P 3 13)
    (hrest : ∀ α : Fin 4, ∀ i : Fin 19,
      ¬(α = 1 ∧ i = 1) → ¬(α = 2 ∧ i = 7) → ¬(α = 3 ∧ i = 12) → ¬(α = 3 ∧ i = 13) →
      P 0 i → P α i)
    (α : Fin 4) (i : Fin 19) : P α i := by
  by_cases h1 : α = 1 ∧ i = 1
  · rcases h1 with ⟨rfl, rfl⟩
    exact h11
  by_cases h2 : α = 2 ∧ i = 7
  · rcases h2 with ⟨rfl, rfl⟩
    exact h27
  by_cases h3 : α = 3 ∧ i = 12
  · rcases h3 with ⟨rfl, rfl⟩
    exact h312
  by_cases h4 : α = 3 ∧ i = 13
  · rcases h4 with ⟨rfl, rfl⟩
    exact h313
  exact hrest α i h1 h2 h3 h4 (h0 i)

private theorem base_mul_endpoint_castSucc_sub_one (i : Fin 19) :
    (multiplier 0 i : ℚ) * endpoint i.castSucc - 1 = endpoint (imageLo 0 i).castSucc := by
  fin_cases i <;> norm_num [multiplier_apply, endpoint_apply, imageLo_apply]

private theorem base_mul_endpoint_succ_sub_one (i : Fin 19) :
    (multiplier 0 i : ℚ) * endpoint i.succ - 1 = endpoint (imageHi 0 i).succ := by
  fin_cases i <;> norm_num [multiplier_apply, endpoint_apply, imageHi_apply]

/-- Exact rational left-endpoint identity $a_i^{(\alpha)} e_i - 1 = e_r$ across all assignments
and states. -/
theorem multiplier_mul_endpoint_castSucc_sub_one (α : Fin 4) (i : Fin 19) :
    (multiplier α i : ℚ) * endpoint i.castSucc - 1 = endpoint (imageLo α i).castSucc := by
  refine eq_of_override_cases
    (P := fun β j ↦
      (multiplier β j : ℚ) * endpoint j.castSucc - 1 = endpoint (imageLo β j).castSucc)
    base_mul_endpoint_castSucc_sub_one ?_ ?_ ?_ ?_ ?_ α i
  · norm_num [multiplier_apply, endpoint_apply, imageLo_apply]
  · norm_num [multiplier_apply, endpoint_apply, imageLo_apply]
  · norm_num [multiplier_apply, endpoint_apply, imageLo_apply]
  · norm_num [multiplier_apply, endpoint_apply, imageLo_apply]
  · intro β j h1 h2 h3 h4 hbase
    obtain ⟨hm, hlo, _⟩ := multiplier_eq_zero_of_not_override h1 h2 h3 h4
    rwa [hm, hlo]

/-- Exact rational right-endpoint identity $a_i^{(\alpha)} e_{i + 1} - 1 = e_{s + 1}$ across all
assignments and states. -/
theorem multiplier_mul_endpoint_succ_sub_one (α : Fin 4) (i : Fin 19) :
    (multiplier α i : ℚ) * endpoint i.succ - 1 = endpoint (imageHi α i).succ := by
  refine eq_of_override_cases
    (P := fun β j ↦ (multiplier β j : ℚ) * endpoint j.succ - 1 = endpoint (imageHi β j).succ)
    base_mul_endpoint_succ_sub_one ?_ ?_ ?_ ?_ ?_ α i
  · norm_num [multiplier_apply, endpoint_apply, imageHi_apply]
  · norm_num [multiplier_apply, endpoint_apply, imageHi_apply]
  · norm_num [multiplier_apply, endpoint_apply, imageHi_apply]
  · norm_num [multiplier_apply, endpoint_apply, imageHi_apply]
  · intro β j h1 h2 h3 h4 hbase
    obtain ⟨hm, _, hhi⟩ := multiplier_eq_zero_of_not_override h1 h2 h3 h4
    rwa [hm, hhi]

/-- Exact real left-endpoint identity $T_{a_i^{(\alpha)}}(e_i) = e_r$. -/
theorem affineStep_endpointReal_castSucc (α : Fin 4) (i : Fin 19) :
    affineStep (multiplier α i) (endpointReal i.castSucc) =
      endpointReal (imageLo α i).castSucc := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (multiplier_mul_endpoint_castSucc_sub_one α i)
  push_cast at h
  rwa [affineStep_apply, endpointReal_apply, endpointReal_apply]

/-- Exact real right-endpoint identity $T_{a_i^{(\alpha)}}(e_{i + 1}) = e_{s + 1}$. -/
theorem affineStep_endpointReal_succ (α : Fin 4) (i : Fin 19) :
    affineStep (multiplier α i) (endpointReal i.succ) =
      endpointReal (imageHi α i).succ := by
  have h := congrArg (Rat.cast : ℚ → ℝ) (multiplier_mul_endpoint_succ_sub_one α i)
  push_cast at h
  rwa [affineStep_apply, endpointReal_apply, endpointReal_apply]

/-- Exact interval covering identity $T_{a_i^{(\alpha)}}(K_i) = \bigcup_{j = r}^s K_j$. -/
theorem affineStep_image_stateInterval (α : Fin 4) (i : Fin 19) :
    affineStep (multiplier α i) '' stateInterval i =
      ⋃ j ∈ Finset.Icc (imageLo α i) (imageHi α i), stateInterval j := by
  rw [stateInterval_def, image_affineStep_Ico (multiplier_pos α i),
    affineStep_endpointReal_castSucc, affineStep_endpointReal_succ,
    biUnion_Icc_stateInterval (imageLo_le_imageHi α i)]

/-- Inclusion $K_j \subseteq T_{a_i^{(\alpha)}}(K_i)$ holds if and only if $j$ lies in the
closed index range `[imageLo α i, imageHi α i]`. -/
theorem stateInterval_subset_image_iff (α : Fin 4) (i j : Fin 19) :
    stateInterval j ⊆ affineStep (multiplier α i) '' stateInterval i ↔
      j ∈ Finset.Icc (imageLo α i) (imageHi α i) := by
  rw [affineStep_image_stateInterval]
  constructor
  · intro hsub
    obtain ⟨x, hx⟩ := stateInterval_nonempty j
    obtain ⟨k, hk_mem, hxk⟩ := Set.mem_iUnion₂.mp (hsub hx)
    have hjk : j = k := by
      by_contra hne
      exact Set.disjoint_left.mp (pairwise_disjoint_stateInterval hne) hx hxk
    exact hjk ▸ hk_mem
  · exact fun hj ↦ Set.subset_biUnion_of_mem hj

/-- Exact inverse-branch partition $\bigcup_{j = r}^s h_{a_i^{(\alpha)}}(K_j) = K_i$. -/
theorem biUnion_invStep_stateInterval (α : Fin 4) (i : Fin 19) :
    (⋃ j ∈ Finset.Icc (imageLo α i) (imageHi α i),
      invStep (multiplier α i) '' stateInterval j) = stateInterval i := by
  rw [← Set.image_iUnion₂, ← affineStep_image_stateInterval, ← Set.image_comp]
  have hid : invStep (multiplier α i) ∘ affineStep (multiplier α i) = id :=
    funext (invStep_affineStep (multiplier_pos α i))
  rw [hid, Set.image_id]

/-- For $j$ in the allowed image range of $(\alpha, i)$, the inverse branch image
$h_{a_i^{(\alpha)}}(K_j)$ is contained in $K_i$. -/
theorem invStep_image_stateInterval_subset {α : Fin 4} {i j : Fin 19}
    (hj : j ∈ Finset.Icc (imageLo α i) (imageHi α i)) :
    invStep (multiplier α i) '' stateInterval j ⊆ stateInterval i := by
  rw [← biUnion_invStep_stateInterval α i]
  intro x hx
  exact Set.mem_iUnion₂.mpr ⟨j, hj, hx⟩

/-- Inverse-branch images $h_a(K_j)$ and $h_a(K_{j'})$ of distinct intervals are disjoint for
$a > 0$. -/
theorem disjoint_invStep_stateInterval {a : ℕ} (ha : 0 < a) {j j' : Fin 19} (hne : j ≠ j') :
    Disjoint (invStep a '' stateInterval j) (invStep a '' stateInterval j') :=
  Set.disjoint_image_of_injective (invStep_injective ha) (pairwise_disjoint_stateInterval hne)

/-- The $23$ explicit `(state, multiplier, imageLo, imageHi)` rows of the interval coding table
(with 0-indexed states `0..18` corresponding to $K_1, \dots, K_{19}$). -/
def codingTable : List (Fin 19 × ℕ × Fin 19 × Fin 19) :=
  [(0, 14, 12, 15), (1, 14, 16, 18), (1, 9, 0, 4), (2, 9, 5, 16), (3, 9, 17, 18),
   (4, 5, 0, 9), (5, 5, 10, 13), (6, 5, 14, 17), (7, 5, 18, 18), (7, 3, 0, 2),
   (8, 3, 3, 3), (9, 3, 4, 4), (10, 3, 5, 6), (11, 3, 7, 13), (12, 3, 14, 16),
   (12, 2, 0, 2), (13, 3, 17, 18), (13, 2, 3, 5), (14, 2, 6, 8), (15, 2, 9, 10),
   (16, 2, 11, 12), (17, 2, 13, 14), (18, 2, 15, 18)]

/-- Definitional equality for `codingTable`. -/
theorem codingTable_def :
    codingTable =
      [(0, 14, 12, 15), (1, 14, 16, 18), (1, 9, 0, 4), (2, 9, 5, 16), (3, 9, 17, 18),
       (4, 5, 0, 9), (5, 5, 10, 13), (6, 5, 14, 17), (7, 5, 18, 18), (7, 3, 0, 2),
       (8, 3, 3, 3), (9, 3, 4, 4), (10, 3, 5, 6), (11, 3, 7, 13), (12, 3, 14, 16),
       (12, 2, 0, 2), (13, 3, 17, 18), (13, 2, 3, 5), (14, 2, 6, 8), (15, 2, 9, 10),
       (16, 2, 11, 12), (17, 2, 13, 14), (18, 2, 15, 18)] :=
  rfl

/-- The interval coding table has $23$ entries. -/
@[simp, grind =]
theorem codingTable_length : codingTable.length = 23 :=
  rfl

/-- Every entry of `codingTable` arises from one of the four assignments $\alpha_0, \dots,
\alpha_3$. -/
private theorem exists_assignment_of_mem_codingTable :
    ∀ row ∈ codingTable, ∃ α : Fin 4,
      row = (row.1, multiplier α row.1, imageLo α row.1, imageHi α row.1) := by
  decide

/-- Exact interval identity $T_a(K_i) = \bigcup_{j = r}^s K_j$ for all $23$ entries `(i, a, r, s)`
of `codingTable`. -/
theorem affineStep_image_of_mem_codingTable {i r s : Fin 19} {a : ℕ}
    (hmem : (i, a, r, s) ∈ codingTable) :
    affineStep a '' stateInterval i = ⋃ j ∈ Finset.Icc r s, stateInterval j := by
  obtain ⟨α, hrow⟩ := exists_assignment_of_mem_codingTable (i, a, r, s) hmem
  injection hrow with _ hrest
  injection hrest with ha hrs
  injection hrs with hr hs
  rw [ha, hr, hs]
  exact affineStep_image_stateInterval α i

end Papers.arxiv_2608_07910
