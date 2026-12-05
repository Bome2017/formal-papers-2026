module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenghan Zang, "Improved lower bounds of
   the time complexity of shellsort", arXiv:2607.08997, https://arxiv.org/abs/2607.08997.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Round
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Group.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Perm
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.Pairwise
import Mathlib.Tactic

/-!
# Core Definitions for Shellsort Lower Bounds

Formalizes Section 1.1 (Notations and Definitions 1–4) of Zhenghan Zang,
*Improved lower bounds of the time complexity of shellsort* (`arXiv:2607.08997`),
together with concrete Shellsort execution traces, swap-sequence soundness,
the permutation potential function, gap counts, and distance-to-nearest-integer bounds.

## Main definitions

- `Swap`: an adjacent-or-strided transposition `S_{i, j}` (`i < j`) on `Fin N` with
  distance `j - i` (Definition 3).
- `shellsortTrace`, `shellsortSwaps`: concrete Shellsort execution and swap count
  `T(N, σ, L)` (Definition 1), plus `worstCaseSwaps` (`max_σ T(N, σ, L)`).
- `IsGapSeq`: a strictly decreasing list of positive gaps ending in `1`.
- `IsValidSwapSeq`, `minSwapSortLen`: minimum length `t(N, σ, L)` of a non-increasing
  swap sequence with distances in `L` sorting `σ` to `1`.
- `permPotential`: the polynomial potential `p(N, σ, z) = ∑_{i=1}^N σ(i) z^i` (Definition 2).
- `gapCount`: the count `l(x, N)` of terms `s ∈ L` with `x ≤ s < N` (Definition 4).
- `distToInt`: the distance `‖r‖ = |r - round r|` from `r : ℝ` to the nearest integer.
- `IsStepSorted`, `hInversions`: `h`-sortedness and `h`-inversion count for Shellsort passes.
-/

public section

namespace Papers.arxiv_2607_08997

/-! ### Swaps (Definition 3) -/

/-- A swap operation `S_{i, j}` on permutations of `Fin N` with `i < j` (Definition 3). -/
@[ext]
public structure Swap (N : ℕ) where
  /-- The smaller index swapped. -/
  i : Fin N
  /-- The larger index swapped. -/
  j : Fin N
  /-- Strict ordering `i < j`. -/
  lt : i < j
deriving DecidableEq

/-- The distance `j - i` of a swap `S_{i, j}` (Definition 3). -/
public def Swap.dist {N : ℕ} (s : Swap N) : ℕ :=
  s.j.1 - s.i.1

/-- Apply a swap `S_{i, j}` to a permutation `σ`, exchanging the entries at positions `i` and `j`
(Definition 3). -/
public def Swap.apply {N : ℕ} (s : Swap N) (σ : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N) :=
  σ * Equiv.swap s.i s.j

/-- The distance of a swap is strictly positive. -/
public theorem Swap.dist_pos {N : ℕ} (s : Swap N) : 0 < s.dist :=
  Nat.sub_pos_of_lt s.lt

/-- The distance of a swap on `Fin N` is strictly less than `N`. -/
public theorem Swap.dist_lt {N : ℕ} (s : Swap N) : s.dist < N :=
  Nat.lt_of_le_of_lt (Nat.sub_le _ _) s.j.2

/-- The distance of a swap equals `s.j.1 - s.i.1`. -/
public theorem Swap.dist_eq_sub {N : ℕ} (s : Swap N) : s.dist = s.j.1 - s.i.1 := by
  rfl

/-- Applying a swap multiplies `σ` on the right by `Equiv.swap s.i s.j`. -/
public theorem Swap.apply_eq_mul {N : ℕ} (s : Swap N) (σ : Equiv.Perm (Fin N)) :
    s.apply σ = σ * Equiv.swap s.i s.j := by
  rfl

/-- Real-cast distance of a swap equals `j - i`. -/
public theorem Swap.dist_cast {N : ℕ} (s : Swap N) :
    (s.dist : ℝ) = (s.j.1 : ℝ) - (s.i.1 : ℝ) := by
  simp only [Swap.dist]
  exact Nat.cast_sub (le_of_lt s.lt)

/-- Applying `s` evaluates at `s.i` to `σ s.j`. -/
@[simp]
public theorem Swap.apply_i {N : ℕ} (s : Swap N) (σ : Equiv.Perm (Fin N)) :
    s.apply σ s.i = σ s.j := by
  simp [Swap.apply]

/-- Applying `s` evaluates at `s.j` to `σ s.i`. -/
@[simp]
public theorem Swap.apply_j {N : ℕ} (s : Swap N) (σ : Equiv.Perm (Fin N)) :
    s.apply σ s.j = σ s.i := by
  simp [Swap.apply]

/-- Applying `s` leaves all indices distinct from `s.i` and `s.j` unchanged. -/
public theorem Swap.apply_of_ne {N : ℕ} (s : Swap N) (σ : Equiv.Perm (Fin N))
    {k : Fin N} (hi : k ≠ s.i) (hj : k ≠ s.j) : s.apply σ k = σ k := by
  simp [Swap.apply, Equiv.swap_apply_of_ne_of_ne hi hj]

/-- Apply a list of swaps sequentially from left to right to a permutation `σ`. -/
public def applySwaps {N : ℕ} (σ : Equiv.Perm (Fin N)) : List (Swap N) → Equiv.Perm (Fin N)
  | [] => σ
  | s :: sw => applySwaps (s.apply σ) sw

/-- Applying the empty swap list leaves `σ` unchanged. -/
@[simp]
public theorem applySwaps_nil {N : ℕ} (σ : Equiv.Perm (Fin N)) : applySwaps σ [] = σ := by
  rfl

/-- Applying `s :: sw` applies `s` first and then `sw`. -/
@[simp]
public theorem applySwaps_cons {N : ℕ} (σ : Equiv.Perm (Fin N)) (s : Swap N) (sw : List (Swap N)) :
    applySwaps σ (s :: sw) = applySwaps (s.apply σ) sw := by
  rfl

/-- Applying a concatenation of swap lists composes their actions. -/
@[simp]
public theorem applySwaps_append {N : ℕ} (σ : Equiv.Perm (Fin N))
    (sw₁ sw₂ : List (Swap N)) :
    applySwaps σ (sw₁ ++ sw₂) = applySwaps (applySwaps σ sw₁) sw₂ := by
  induction sw₁ generalizing σ with
  | nil => rfl
  | cons s sw ih => exact ih (s.apply σ)

/-! ### Concrete Shellsort Execution (Definition 1) -/

/-- Perform one `h`-strided insertion bubble step starting at index `k` on permutation `σ`,
returning the updated permutation and the list of distance-`h` swaps performed. -/
public def bubbleStep (N h : ℕ) (hh : 0 < h) (k : Fin N) (σ : Equiv.Perm (Fin N)) :
    Equiv.Perm (Fin N) × List (Swap N) :=
  if hk : h ≤ k.1 then
    let prev : Fin N := ⟨k.1 - h, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
    if σ k < σ prev then
      let s : Swap N := ⟨prev, k, Nat.sub_lt (lt_of_lt_of_le hh hk) hh⟩
      let res := bubbleStep N h hh prev (s.apply σ)
      (res.1, s :: res.2)
    else
      (σ, [])
  else
    (σ, [])
termination_by k.1
decreasing_by exact Nat.sub_lt (lt_of_lt_of_le hh hk) hh

/-- Prefix loop of `h`-insertion sort over indices `0, 1, ..., j - 1`. -/
public def hSortAux (N h : ℕ) (hh : 0 < h) :
    (j : ℕ) → j ≤ N → Equiv.Perm (Fin N) → Equiv.Perm (Fin N) × List (Swap N)
  | 0, _, σ => (σ, [])
  | j + 1, hj, σ =>
    let res₁ := hSortAux N h hh j (Nat.le_of_succ_le hj) σ
    let res₂ := bubbleStep N h hh ⟨j, hj⟩ res₁.1
    (res₂.1, res₁.2 ++ res₂.2)

/-- One `h`-sorting pass of Shellsort on a permutation `σ` of `Fin N`, returning the resulting
permutation and the list of swaps performed. -/
public def hSort (N h : ℕ) (σ : Equiv.Perm (Fin N)) : Equiv.Perm (Fin N) × List (Swap N) :=
  if hh : 0 < h then
    hSortAux N h hh N le_rfl σ
  else
    (σ, [])

/-- Full Shellsort execution on `σ : Equiv.Perm (Fin N)` with gap sequence `L`, returning the
final permutation and the concatenated list of swaps performed. -/
public def shellsortTrace (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    List ℕ → Equiv.Perm (Fin N) × List (Swap N)
  | [] => (σ, [])
  | h :: L =>
    let res₁ := hSort N h σ
    let res₂ := shellsortTrace N res₁.1 L
    (res₂.1, res₁.2 ++ res₂.2)

/-- The number of swaps `T(N, σ, L)` performed by Shellsort to sort `[σ(1), ..., σ(N)]`
using gap sequence `L` (Definition 1). -/
public def shellsortSwaps (N : ℕ) (σ : Equiv.Perm (Fin N)) (L : List ℕ) : ℕ :=
  (shellsortTrace N σ L).2.length

/-- The worst-case swap count `max_σ T(N, σ, L)` over all permutations of `Fin N`. -/
public def worstCaseSwaps (N : ℕ) (L : List ℕ) : ℕ :=
  Finset.univ.sup' ⟨1, Finset.mem_univ _⟩ (fun σ ↦ shellsortSwaps N σ L)

/-- Every permutation's swap count is at most `worstCaseSwaps N L`. -/
public theorem shellsortSwaps_le_worstCaseSwaps (N : ℕ) (σ : Equiv.Perm (Fin N)) (L : List ℕ) :
    shellsortSwaps N σ L ≤ worstCaseSwaps N L :=
  Finset.le_sup' (fun τ ↦ shellsortSwaps N τ L) (Finset.mem_univ σ)

/-- The worst-case swap count is attained by some permutation `σ`. -/
public theorem exists_shellsortSwaps_eq_worstCaseSwaps (N : ℕ) (L : List ℕ) :
    ∃ σ : Equiv.Perm (Fin N), shellsortSwaps N σ L = worstCaseSwaps N L := by
  obtain ⟨σ, _, hσ⟩ :=
    Finset.exists_mem_eq_sup' ⟨1, Finset.mem_univ _⟩ (fun τ ↦ shellsortSwaps N τ L)
  exact ⟨σ, hσ.symm⟩

/-- Shellsort trace on the empty gap list does nothing. -/
@[simp]
public theorem shellsortTrace_nil (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    shellsortTrace N σ [] = (σ, []) := by
  rfl

/-- Shellsort trace on `h :: L` runs `hSort` followed by `shellsortTrace` on `L`. -/
public theorem shellsortTrace_cons (N : ℕ) (σ : Equiv.Perm (Fin N)) (h : ℕ) (L : List ℕ) :
    shellsortTrace N σ (h :: L) =
      ((shellsortTrace N (hSort N h σ).1 L).1,
       (hSort N h σ).2 ++ (shellsortTrace N (hSort N h σ).1 L).2) := by
  rfl

/-- Shellsort swap count on the empty gap list is `0`. -/
@[simp]
public theorem shellsortSwaps_nil (N : ℕ) (σ : Equiv.Perm (Fin N)) :
    shellsortSwaps N σ [] = 0 := by
  rfl

/-- Shellsort swap count on `h :: L` adds the `h`-sort swaps and the remaining swaps. -/
public theorem shellsortSwaps_cons (N : ℕ) (σ : Equiv.Perm (Fin N)) (h : ℕ) (L : List ℕ) :
    shellsortSwaps N σ (h :: L) =
      (hSort N h σ).2.length + shellsortSwaps N (hSort N h σ).1 L := by
  simp [shellsortSwaps, shellsortTrace]

/-! ### Gap Sequences, Potential, Gap Count, and Distance to Nearest Integer -/

/-- A strictly decreasing gap sequence for Shellsort, ending in `1`. -/
public def IsGapSeq (L : List ℕ) : Prop :=
  L.Pairwise (· > ·) ∧ L.getLast? = some 1

/-- Construct `IsGapSeq L` from strict monotonicity and trailing `1`. -/
public theorem IsGapSeq.mk {L : List ℕ} (hpair : L.Pairwise (· > ·))
    (hlast : L.getLast? = some 1) : IsGapSeq L :=
  ⟨hpair, hlast⟩

/-- A gap sequence is nonempty. -/
public theorem IsGapSeq.ne_nil {L : List ℕ} (hL : IsGapSeq L) : L ≠ [] := by
  intro h
  have := hL.2
  simp [h] at this

/-- A gap sequence is strictly decreasing. -/
public theorem IsGapSeq.pairwise_gt {L : List ℕ} (hL : IsGapSeq L) : L.Pairwise (· > ·) :=
  hL.1

/-- The last element of a gap sequence is `1`. -/
public theorem IsGapSeq.getLast_eq_one {L : List ℕ} (hL : IsGapSeq L) :
    L.getLast hL.ne_nil = 1 := by
  have h := hL.2
  rw [List.getLast?_eq_some_getLast hL.ne_nil] at h
  exact Option.some.inj h

/-- Every gap sequence contains `1`. -/
public theorem IsGapSeq.one_mem {L : List ℕ} (hL : IsGapSeq L) : 1 ∈ L := by
  rw [← hL.getLast_eq_one]
  exact List.getLast_mem hL.ne_nil

/-- Every term of a gap sequence is at least `1`. -/
public theorem IsGapSeq.one_le_of_mem {L : List ℕ} (hL : IsGapSeq L) {s : ℕ} (hs : s ∈ L) :
    1 ≤ s := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hs
  by_cases hlast : k = L.length - 1
  · have h1 := hL.getLast_eq_one
    rw [List.getLast_eq_getElem] at h1
    have hk1 : L[k] = 1 := by simpa [hlast] using h1
    omega
  · have hlt : k < L.length - 1 := by omega
    have hgt : L[k] > L[L.length - 1]'(Nat.sub_lt (Nat.pos_of_ne_zero (List.length_pos_iff.mpr
        hL.ne_nil).ne') Nat.one_pos) :=
      List.pairwise_iff_getElem.mp hL.1 k (L.length - 1) hk _ hlt
    have h1 := hL.getLast_eq_one
    rw [List.getLast_eq_getElem] at h1
    omega

/-- Every term of a gap sequence is strictly positive. -/
public theorem IsGapSeq.pos_of_mem {L : List ℕ} (hL : IsGapSeq L) {s : ℕ} (hs : s ∈ L) :
    0 < s :=
  hL.one_le_of_mem hs

/-- A gap sequence has no duplicate entries. -/
public theorem IsGapSeq.nodup {L : List ℕ} (hL : IsGapSeq L) : L.Nodup :=
  hL.1.imp (fun h ↦ ne_of_gt h)

/-- Filtering a gap sequence to gaps strictly less than `N` (when `1 < N`) preserves `IsGapSeq`. -/
public theorem IsGapSeq.filter_lt {L : List ℕ} (hL : IsGapSeq L) {N : ℕ} (hN : 1 < N) :
    IsGapSeq (L.filter (· < N)) := by
  refine ⟨hL.1.filter _, ?_⟩
  have h1mem : 1 ∈ L.filter (· < N) := List.mem_filter.mpr ⟨hL.one_mem, decide_eq_true hN⟩
  have hne : L.filter (· < N) ≠ [] := List.ne_nil_of_mem h1mem
  rw [List.getLast?_eq_some_getLast hne]
  congr 1
  have hmem : (L.filter (· < N)).getLast hne ∈ L :=
    (List.mem_filter.mp (List.getLast_mem hne)).1
  have hge : 1 ≤ (L.filter (· < N)).getLast hne := hL.one_le_of_mem hmem
  by_contra hne1
  have hgt1 : 1 < (L.filter (· < N)).getLast hne := by omega
  obtain ⟨k, hk, hk1⟩ := List.getElem_of_mem h1mem
  have hlast_idx : k < (L.filter (· < N)).length - 1 := by
    by_contra hge_idx
    have hkeq : k = (L.filter (· < N)).length - 1 := by omega
    have hlast_eq : (L.filter (· < N)).getLast hne = 1 := by
      rw [List.getLast_eq_getElem]
      simpa [hkeq] using hk1
    omega
  have hpair := List.pairwise_iff_getElem.mp (hL.1.filter (fun s ↦ decide (s < N)))
    k ((L.filter (· < N)).length - 1) hk
    (Nat.sub_lt (List.length_pos_iff.mpr hne) Nat.one_pos) hlast_idx
  rw [hk1, ← List.getLast_eq_getElem hne] at hpair
  omega

/-- A swap sequence `sw` is valid for `(N, σ, L)` if applying `sw` sorts `σ` to the identity `1`,
the swap distances are non-increasing, and every swap distance lies in `L`. -/
public def IsValidSwapSeq (N : ℕ) (σ : Equiv.Perm (Fin N)) (L : List ℕ)
    (sw : List (Swap N)) : Prop :=
  applySwaps σ sw = 1 ∧ (sw.map Swap.dist).Pairwise (· ≥ ·) ∧ ∀ s ∈ sw, s.dist ∈ L

/-- A valid swap sequence sorts `σ` to the identity permutation `1`. -/
public theorem IsValidSwapSeq.applySwaps_eq_one {N : ℕ} {σ : Equiv.Perm (Fin N)} {L : List ℕ}
    {sw : List (Swap N)} (h : IsValidSwapSeq N σ L sw) : applySwaps σ sw = 1 :=
  h.1

/-- A valid swap sequence has non-increasing swap distances. -/
public theorem IsValidSwapSeq.pairwise_dist {N : ℕ} {σ : Equiv.Perm (Fin N)} {L : List ℕ}
    {sw : List (Swap N)} (h : IsValidSwapSeq N σ L sw) :
    (sw.map Swap.dist).Pairwise (· ≥ ·) :=
  h.2.1

/-- Every swap distance in a valid swap sequence belongs to `L`. -/
public theorem IsValidSwapSeq.mem_gaps {N : ℕ} {σ : Equiv.Perm (Fin N)} {L : List ℕ}
    {sw : List (Swap N)} (h : IsValidSwapSeq N σ L sw) {s : Swap N} (hs : s ∈ sw) :
    s.dist ∈ L :=
  h.2.2 s hs

/-- The minimum length `t(N, σ, L)` of a valid swap sequence with non-increasing distances in `L`
that sorts `σ` to `1` (Section 2, proof of Theorem 1). -/
public noncomputable def minSwapSortLen (N : ℕ) (σ : Equiv.Perm (Fin N)) (L : List ℕ) : ℕ :=
  sInf { t : ℕ | ∃ sw : List (Swap N), sw.length = t ∧ IsValidSwapSeq N σ L sw }

/-- The potential `p(N, σ, z) = ∑_{i=1}^N σ(i) z^i` of a permutation `σ` with respect to
a complex number `z` (Definition 2). -/
public def permPotential (N : ℕ) (σ : Equiv.Perm (Fin N)) (z : ℂ) : ℂ :=
  ∑ i : Fin N, (((σ i).1 + 1 : ℕ) : ℂ) * z ^ (i.1 + 1)

/-- The number `l(x, N)` of terms `s ∈ L` satisfying `x ≤ s < N` (Definition 4). -/
public noncomputable def gapCount (L : List ℕ) (N : ℕ) (x : ℝ) : ℕ := by
  classical
  exact L.countP (fun s : ℕ ↦ decide (x ≤ (s : ℝ) ∧ s < N))

/-- The distance `‖r‖` from a real number `r` to the nearest integer. -/
public noncomputable def distToInt (r : ℝ) : ℝ :=
  |r - round r|

/-- A permutation `σ` is `h`-sorted if `σ i ≤ σ j` whenever `i < j` and `h ∣ (j - i)`. -/
public def IsStepSorted {N : ℕ} (h : ℕ) (σ : Equiv.Perm (Fin N)) : Prop :=
  ∀ i j : Fin N, i < j → (j.1 - i.1) % h = 0 → σ i ≤ σ j

/-- Construct `IsStepSorted h σ` from pairwise comparisons at stride multiples of `h`. -/
public theorem IsStepSorted.mk {N h : ℕ} {σ : Equiv.Perm (Fin N)}
    (hstep : ∀ i j : Fin N, i < j → (j.1 - i.1) % h = 0 → σ i ≤ σ j) :
    IsStepSorted h σ :=
  hstep

/-- Extract the pairwise inequality from `IsStepSorted h σ`. -/
public theorem IsStepSorted.le {N h : ℕ} {σ : Equiv.Perm (Fin N)}
    (hsort : IsStepSorted h σ) {i j : Fin N} (hlt : i < j) (hmod : (j.1 - i.1) % h = 0) :
    σ i ≤ σ j :=
  hsort i j hlt hmod

/-- The number of `h`-inversions of a permutation `σ` of `Fin N`. -/
public def hInversions (N h : ℕ) (σ : Equiv.Perm (Fin N)) : ℕ :=
  ((Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ (p.2.1 - p.1.1) % h = 0 ∧ σ p.2 < σ p.1)).card

/-! ### `distToInt` and Circle Arc Bounds -/

/-- `distToInt r` is nonnegative. -/
public theorem distToInt_nonneg (r : ℝ) : 0 ≤ distToInt r :=
  abs_nonneg _

/-- `distToInt r` is at most `1 / 2`. -/
public theorem distToInt_le_half (r : ℝ) : distToInt r ≤ 1 / 2 :=
  abs_sub_round r

/-- `distToInt r` is at most the distance from `r` to any integer `z`. -/
public theorem distToInt_le_abs_sub_int (r : ℝ) (z : ℤ) : distToInt r ≤ |r - z| :=
  round_le r z

/-- Shifting by an integer preserves `distToInt`. -/
public theorem distToInt_add_int (r : ℝ) (z : ℤ) : distToInt (r + z) = distToInt r := by
  simp only [distToInt, round_add_intCast, Int.cast_add]
  ring_nf

/-- For `r ∈ [0, 1 / 2]`, the distance to the nearest integer is `r` itself. -/
public theorem distToInt_eq_self {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 2) : distToInt r = r := by
  have hle : distToInt r ≤ r := by
    have := distToInt_le_abs_sub_int r 0
    simpa [abs_of_nonneg h0] using this
  have hge : r ≤ distToInt r := by
    rcases lt_or_eq_of_le h1 with hlt | rfl
    · have hr0 : round r = 0 := round_eq_zero_iff.mpr ⟨by linarith, hlt⟩
      simp [distToInt, hr0, abs_of_nonneg h0]
    · simp [distToInt, round_two_inv]
      norm_num
  exact le_antisymm hle hge

/-- Exact chord-length identity `‖exp (2π i r) - 1‖ = 2 sin (π ‖r‖)`. -/
public theorem norm_exp_two_pi_I_sub_one (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * r * Complex.I) - 1‖ = 2 * Real.sin (Real.pi * distToInt r) := by
  set δ : ℝ := r - round r
  have hper : Complex.exp (2 * Real.pi * r * Complex.I) =
      Complex.exp (2 * Real.pi * δ * Complex.I) := by
    have hsplit : (2 * Real.pi * r * Complex.I : ℂ) =
        2 * Real.pi * δ * Complex.I + (round r : ℤ) * (2 * Real.pi * Complex.I) := by
      simp only [δ, Complex.ofReal_sub, Complex.ofReal_intCast]
      ring
    rw [hsplit, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  rw [hper]
  have hcast : (2 * Real.pi * δ * Complex.I : ℂ) = ((2 * (Real.pi * δ) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  have hnonneg : 0 ≤ 2 * Real.sin (Real.pi * distToInt r) := by
    have h0 : 0 ≤ Real.pi * distToInt r := mul_nonneg Real.pi_pos.le (distToInt_nonneg r)
    have h1 : Real.pi * distToInt r ≤ Real.pi := by
      nlinarith [distToInt_le_half r, Real.pi_pos]
    exact mul_nonneg (by norm_num) (Real.sin_nonneg_of_nonneg_of_le_pi h0 h1)
  have hsq : ‖Complex.exp (2 * Real.pi * δ * Complex.I) - 1‖ ^ 2 =
      (2 * Real.sin (Real.pi * distToInt r)) ^ 2 := by
    rw [hcast, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
      Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.one_re, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.one_im,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, add_zero, mul_one, zero_add]
    have hpyth : Real.sin (Real.pi * δ) ^ 2 + Real.cos (Real.pi * δ) ^ 2 = 1 :=
      Real.sin_sq_add_cos_sq _
    have hcos : Real.cos (2 * (Real.pi * δ)) = 1 - 2 * Real.sin (Real.pi * δ) ^ 2 := by
      linarith [Real.cos_two_mul (Real.pi * δ), hpyth]
    have hsin2 : Real.sin (2 * (Real.pi * δ)) =
        2 * Real.sin (Real.pi * δ) * Real.cos (Real.pi * δ) := Real.sin_two_mul _
    have habs_sin : Real.sin (Real.pi * distToInt r) ^ 2 = Real.sin (Real.pi * δ) ^ 2 := by
      change Real.sin (Real.pi * |δ|) ^ 2 = Real.sin (Real.pi * δ) ^ 2
      rcases le_total 0 δ with hδ | hδ
      · rw [abs_of_nonneg hδ]
      · rw [abs_of_nonpos hδ, mul_neg, Real.sin_neg, neg_sq]
    rw [hcos, hsin2, mul_pow, habs_sin]
    linear_combination 4 * Real.sin (Real.pi * δ) ^ 2 * hpyth
  nlinarith [sq_nonneg (‖Complex.exp (2 * Real.pi * δ * Complex.I) - 1‖ -
      2 * Real.sin (Real.pi * distToInt r)),
    norm_nonneg (Complex.exp (2 * Real.pi * δ * Complex.I) - 1)]

/-- Upper chord bound `‖exp (2π i r) - 1‖ ≤ 2π ‖r‖` (used in Theorem 1). -/
public theorem norm_exp_two_pi_I_sub_one_le (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * r * Complex.I) - 1‖ ≤ 2 * Real.pi * distToInt r := by
  rw [norm_exp_two_pi_I_sub_one]
  have h0 : 0 ≤ Real.pi * distToInt r := mul_nonneg Real.pi_pos.le (distToInt_nonneg r)
  linarith [Real.sin_le h0]

/-- Lower chord bound `4 ‖r‖ ≤ ‖exp (2π i r) - 1‖` (used in Corollary 1 and Theorem 4). -/
public theorem four_mul_distToInt_le_norm_exp_sub_one (r : ℝ) :
    4 * distToInt r ≤ ‖Complex.exp (2 * Real.pi * r * Complex.I) - 1‖ := by
  rw [norm_exp_two_pi_I_sub_one]
  have h0 : 0 ≤ Real.pi * distToInt r := mul_nonneg Real.pi_pos.le (distToInt_nonneg r)
  have h1 : Real.pi * distToInt r ≤ Real.pi / 2 := by
    nlinarith [distToInt_le_half r, Real.pi_pos]
  have hsin := Real.mul_le_sin h0 h1
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have : 2 * (2 / Real.pi * (Real.pi * distToInt r)) = 4 * distToInt r := by
    field_simp [hpi]
    ring
  linarith

/-! ### Shellsort Trace Soundness and Correctness -/

private theorem bubbleStep_applySwaps (N h : ℕ) (hh : 0 < h) (k : Fin N)
    (σ : Equiv.Perm (Fin N)) :
    applySwaps σ (bubbleStep N h hh k σ).2 = (bubbleStep N h hh k σ).1 := by
  induction hk : k.1 using Nat.strong_induction_on generalizing k σ with
  | ind m ih =>
    subst hk
    unfold bubbleStep
    split_ifs with hle
    · dsimp only
      split_ifs with hlt
      · exact ih (k.1 - h) (Nat.sub_lt (lt_of_lt_of_le hh hle) hh)
          ⟨k.1 - h, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ _ rfl
      · rfl
    · rfl

private theorem bubbleStep_swaps_dist (N h : ℕ) (hh : 0 < h) (k : Fin N)
    (σ : Equiv.Perm (Fin N)) :
    ∀ s ∈ (bubbleStep N h hh k σ).2, s.dist = h := by
  induction hk : k.1 using Nat.strong_induction_on generalizing k σ with
  | ind m ih =>
    subst hk
    unfold bubbleStep
    split_ifs with hle
    · dsimp only
      split_ifs with hlt
      · intro s hs
        rcases List.mem_cons.mp hs with rfl | hs'
        · simp [Swap.dist]; omega
        · exact ih (k.1 - h) (Nat.sub_lt (lt_of_lt_of_le hh hle) hh)
            ⟨k.1 - h, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩ _ rfl s hs'
      · intro _ hs; simp at hs
    · intro _ hs; simp at hs

private theorem bubbleStep_unchanged_of_gt (N h : ℕ) (hh : 0 < h) (k : Fin N)
    (σ : Equiv.Perm (Fin N)) {x : Fin N} (hx : k < x ∨ x.1 % h ≠ k.1 % h) :
    (bubbleStep N h hh k σ).1 x = σ x := by
  induction hk : k.1 using Nat.strong_induction_on generalizing k σ with
  | ind m ih =>
    subst hk
    unfold bubbleStep
    split_ifs with hle
    · dsimp only
      split_ifs with hlt
      · set prev : Fin N := ⟨k.1 - h, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
        have hmod : prev.1 % h = k.1 % h := by
          have hsub : k.1 - h + h = k.1 := Nat.sub_add_cancel hle
          calc prev.1 % h = (k.1 - h + h) % h := by simp [prev]
            _ = k.1 % h := by rw [hsub]
        have hx' : prev < x ∨ x.1 % h ≠ prev.1 % h := by
          rcases hx with hgt | hne
          · left; exact lt_trans (Nat.sub_lt (lt_of_lt_of_le hh hle) hh) hgt
          · right; rwa [hmod]
        rw [ih prev.1 (Nat.sub_lt (lt_of_lt_of_le hh hle) hh) prev _ hx' rfl]
        have hne_prev : x ≠ prev := by
          intro heq; subst heq
          rcases hx with hgt | hne
          · exact absurd hgt (not_lt.mpr (Nat.sub_le _ _))
          · exact hne hmod
        have hne_k : x ≠ k := by
          intro heq; subst heq
          rcases hx with hgt | hne
          · exact lt_irrefl _ hgt
          · exact hne rfl
        exact Swap.apply_of_ne ⟨prev, k, Nat.sub_lt (lt_of_lt_of_le hh hle) hh⟩ σ hne_prev hne_k
      · rfl
    · rfl

private theorem bubbleStep_sorted_prefix (N h : ℕ) (hh : 0 < h) (k : Fin N)
    (σ : Equiv.Perm (Fin N))
    (hpre : ∀ a b : Fin N, a < b → b < k → (b.1 - a.1) % h = 0 → σ a ≤ σ b) :
    ∀ a b : Fin N, a < b → b ≤ k → (b.1 - a.1) % h = 0 →
      (bubbleStep N h hh k σ).1 a ≤ (bubbleStep N h hh k σ).1 b := by
  induction hk : k.1 using Nat.strong_induction_on generalizing k σ with
  | ind m ih =>
    subst hk
    unfold bubbleStep
    split_ifs with hle
    · dsimp only
      split_ifs with hlt
      · set prev : Fin N := ⟨k.1 - h, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
        set s : Swap N := ⟨prev, k, Nat.sub_lt (lt_of_lt_of_le hh hle) hh⟩
        have hmod_pk : prev.1 % h = k.1 % h := by
          calc prev.1 % h = (k.1 - h + h) % h := by simp [prev]
            _ = k.1 % h := by rw [Nat.sub_add_cancel hle]
        have hpre' : ∀ a b : Fin N, a < b → b < prev → (b.1 - a.1) % h = 0 →
            (s.apply σ) a ≤ (s.apply σ) b := by
          intro a b hab hb hd
          have ha1 : a ≠ prev := ne_of_lt (lt_trans hab hb)
          have ha2 : a ≠ k := ne_of_lt (lt_trans (lt_trans hab hb) s.lt)
          have hb1 : b ≠ prev := ne_of_lt hb
          have hb2 : b ≠ k := ne_of_lt (lt_trans hb s.lt)
          rw [s.apply_of_ne σ ha1 ha2, s.apply_of_ne σ hb1 hb2]
          exact hpre a b hab (lt_trans hb s.lt) hd
        have hrec := ih prev.1 s.lt prev (s.apply σ) hpre' rfl
        intro a b hab hbk hd
        rcases lt_or_eq_of_le hbk with hblt | hbeq
        · by_cases hbp : b ≤ prev
          · exact hrec a b hab hbp hd
          · have hne_mod : b.1 % h ≠ prev.1 % h := by
              intro hbm
              have hlt_b : prev.1 < b.1 := not_le.mp hbp
              have hlt_k : b.1 < k.1 := hblt
              have hbm' : b.1 % h = k.1 % h := hbm.trans hmod_pk
              have hb_div := Nat.div_add_mod b.1 h
              have hk_div := Nat.div_add_mod k.1 h
              have hlt_div : b.1 / h < k.1 / h := by nlinarith
              have : b.1 + h ≤ k.1 := by nlinarith
              have : prev.1 = k.1 - h := rfl
              omega
            have ha_mod : a.1 % h = b.1 % h := by
              have hsub : b.1 - a.1 + a.1 = b.1 := Nat.sub_add_cancel (le_of_lt hab)
              calc a.1 % h = (0 + a.1 % h) % h := by simp
                _ = ((b.1 - a.1) % h + a.1 % h) % h := by rw [hd]
                _ = (b.1 - a.1 + a.1) % h := (Nat.add_mod _ _ _).symm
                _ = b.1 % h := by rw [hsub]
            have hne_a : a.1 % h ≠ prev.1 % h := by rwa [ha_mod]
            rw [bubbleStep_unchanged_of_gt N h hh prev _ (Or.inr hne_a),
              bubbleStep_unchanged_of_gt N h hh prev _ (Or.inr hne_mod)]
            have ha1 : a ≠ prev := fun h ↦ hne_a (by rw [h])
            have ha2 : a ≠ k := ne_of_lt (lt_trans hab hblt)
            have hb1 : b ≠ prev := fun h ↦ hne_mod (by rw [h])
            have hb2 : b ≠ k := ne_of_lt hblt
            rw [s.apply_of_ne σ ha1 ha2, s.apply_of_ne σ hb1 hb2]
            exact hpre a b hab hblt hd
        · subst b
          have hap : a ≤ prev := by
            change a.1 ≤ k.1 - h
            have : h ≤ k.1 - a.1 :=
              Nat.le_of_dvd (Nat.sub_pos_of_lt hab) (Nat.dvd_of_mod_eq_zero hd)
            omega
          rw [bubbleStep_unchanged_of_gt N h hh prev _ (Or.inl s.lt), s.apply_j]
          suffices hmax : ∀ x : Fin N, x ≤ prev → x.1 % h = prev.1 % h →
              (bubbleStep N h hh prev (s.apply σ)).1 x ≤ σ prev by
            have ha_mod : a.1 % h = k.1 % h := by
              have hsub : k.1 - a.1 + a.1 = k.1 := Nat.sub_add_cancel (le_of_lt hab)
              calc a.1 % h = (0 + a.1 % h) % h := by simp
                _ = ((k.1 - a.1) % h + a.1 % h) % h := by rw [hd]
                _ = (k.1 - a.1 + a.1) % h := (Nat.add_mod _ _ _).symm
                _ = k.1 % h := by rw [hsub]
            exact hmax a hap (ha_mod.trans hmod_pk.symm)
          have hvals : ∀ y : Fin N, y ≤ prev → y.1 % h = prev.1 % h →
              (s.apply σ) y ≤ σ prev := by
            intro y hy hym
            rcases lt_or_eq_of_le hy with hylt | rfl
            · have hyk : y ≠ k := ne_of_lt (lt_trans hylt s.lt)
              rw [s.apply_of_ne σ (ne_of_lt hylt) hyk]
              have hy_div := Nat.div_add_mod y.1 h
              have hp_div := Nat.div_add_mod prev.1 h
              have hdiv : prev.1 - y.1 = h * (prev.1 / h - y.1 / h) := by
                have hle_div : y.1 / h ≤ prev.1 / h := by nlinarith [Nat.lt_iff_add_one_le.mp hylt]
                rw [Nat.mul_sub_left_distrib]
                omega
              exact hpre y prev hylt s.lt (by rw [hdiv, Nat.mul_mod_right])
            · rw [s.apply_i]; exact le_of_lt hlt
          intro x hx hxm
          have hstep : ∀ (sw : List (Swap N)) (τ : Equiv.Perm (Fin N)),
              (∀ t ∈ sw, t.dist = h ∧ t.j ≤ prev ∧ t.j.1 % h = prev.1 % h) →
              (∀ y : Fin N, y ≤ prev → y.1 % h = prev.1 % h → τ y ≤ σ prev) →
              ∀ y : Fin N, y ≤ prev → y.1 % h = prev.1 % h → applySwaps τ sw y ≤ σ prev := by
            intro sw
            induction sw with
            | nil => intro τ _ hτ y hy hym; exact hτ y hy hym
            | cons t sw' ih_sw =>
              intro τ hsw hτ y hy hym
              apply ih_sw (t.apply τ) (fun u hu ↦ hsw u (List.mem_cons_of_mem _ hu))
              · intro z hz hzm
                obtain ⟨htd, htj, htjm⟩ := hsw t (List.mem_cons_self ..)
                have hti : t.i ≤ prev := le_trans (le_of_lt t.lt) htj
                have htim : t.i.1 % h = prev.1 % h := by
                  have hti_add : t.i.1 + h = t.j.1 := by
                    have : t.j.1 - t.i.1 = h := htd
                    have : t.i.1 < t.j.1 := t.lt
                    omega
                  calc t.i.1 % h = (t.i.1 + h) % h := by simp
                    _ = t.j.1 % h := by rw [hti_add]
                    _ = prev.1 % h := htjm
                by_cases hzi : z = t.i
                · subst hzi; rw [t.apply_i]; exact hτ t.j htj htjm
                · by_cases hzj : z = t.j
                  · subst hzj; rw [t.apply_j]; exact hτ t.i hti htim
                  · rw [t.apply_of_ne τ hzi hzj]; exact hτ z hz hzm
              · exact hy
              · exact hym
          have hsw_prop : ∀ (p : Fin N) (τ : Equiv.Perm (Fin N)) (t : Swap N),
              t ∈ (bubbleStep N h hh p τ).2 →
              t.dist = h ∧ t.j ≤ p ∧ t.j.1 % h = p.1 % h := by
            intro p
            induction hp : p.1 using Nat.strong_induction_on generalizing p with
            | ind m' ih' =>
              subst hp
              intro τ t ht
              unfold bubbleStep at ht
              split_ifs at ht with hple
              · dsimp only at ht
                split_ifs at ht with hplt
                · set p' : Fin N := ⟨p.1 - h, Nat.lt_of_le_of_lt (Nat.sub_le _ _) p.2⟩
                  rcases List.mem_cons.mp ht with rfl | ht'
                  · refine ⟨?_, le_rfl, rfl⟩
                    simp [Swap.dist]; omega
                  · obtain ⟨hd', hj', hm'⟩ := ih' p'.1 (Nat.sub_lt (lt_of_lt_of_le hh hple) hh)
                      p' rfl _ t ht'
                    refine ⟨hd', le_trans hj' (Nat.sub_le _ _), ?_⟩
                    rw [hm']
                    have : p.1 - h + h = p.1 := Nat.sub_add_cancel hple
                    calc (p.1 - h) % h = (p.1 - h + h) % h := by simp
                      _ = p.1 % h := by rw [this]
                · simp at ht
              · simp at ht
          rw [← bubbleStep_applySwaps N h hh prev (s.apply σ)]
          exact hstep _ (s.apply σ) (hsw_prop prev (s.apply σ)) hvals x hx hxm
      · intro a b hab hbk hd
        rcases lt_or_eq_of_le hbk with hblt | hbeq
        · exact hpre a b hab hblt hd
        · subst b
          set prev : Fin N := ⟨k.1 - h, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
          have hap : a ≤ prev := by
            change a.1 ≤ k.1 - h
            have : h ≤ k.1 - a.1 :=
              Nat.le_of_dvd (Nat.sub_pos_of_lt hab) (Nat.dvd_of_mod_eq_zero hd)
            omega
          have hpk : σ prev ≤ σ k := not_lt.mp hlt
          rcases lt_or_eq_of_le hap with halt | rfl
          · have hmod_sub : (prev.1 - a.1) % h = 0 := by
              have hsub : prev.1 - a.1 + h = k.1 - a.1 := by
                have : prev.1 = k.1 - h := rfl
                have : a.1 < prev.1 := halt
                omega
              calc (prev.1 - a.1) % h = (prev.1 - a.1 + h) % h := by simp
                _ = (k.1 - a.1) % h := by rw [hsub]
                _ = 0 := hd
            exact le_trans (hpre a prev halt (Nat.sub_lt (lt_of_lt_of_le hh hle) hh) hmod_sub) hpk
          · exact hpk
    · intro a b hab hbk hd
      rcases lt_or_eq_of_le hbk with hblt | hbeq
      · exact hpre a b hab hblt hd
      · subst b
        exfalso
        have : h ≤ k.1 - a.1 :=
          Nat.le_of_dvd (Nat.sub_pos_of_lt hab) (Nat.dvd_of_mod_eq_zero hd)
        omega

private theorem hSortAux_applySwaps (N h : ℕ) (hh : 0 < h) (j : ℕ) (hj : j ≤ N)
    (σ : Equiv.Perm (Fin N)) :
    applySwaps σ (hSortAux N h hh j hj σ).2 = (hSortAux N h hh j hj σ).1 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [hSortAux, applySwaps_append]
    rw [ih (Nat.le_of_succ_le hj), bubbleStep_applySwaps]

private theorem hSortAux_swaps_dist (N h : ℕ) (hh : 0 < h) (j : ℕ) (hj : j ≤ N)
    (σ : Equiv.Perm (Fin N)) :
    ∀ s ∈ (hSortAux N h hh j hj σ).2, s.dist = h := by
  induction j with
  | zero => intro _ hs; simp [hSortAux] at hs
  | succ j ih =>
    intro s hs
    simp only [hSortAux, List.mem_append] at hs
    rcases hs with hs₁ | hs₂
    · exact ih (Nat.le_of_succ_le hj) s hs₁
    · exact bubbleStep_swaps_dist N h hh ⟨j, hj⟩ _ s hs₂

private theorem hSortAux_sorted (N h : ℕ) (hh : 0 < h) (j : ℕ) (hj : j ≤ N)
    (σ : Equiv.Perm (Fin N)) :
    ∀ a b : Fin N, a < b → b.1 < j → (b.1 - a.1) % h = 0 →
      (hSortAux N h hh j hj σ).1 a ≤ (hSortAux N h hh j hj σ).1 b := by
  induction j with
  | zero => intro _ b _ hb; omega
  | succ j ih =>
    intro a b hab hb hd
    simp only [hSortAux]
    have hpre : ∀ x y : Fin N, x < y → y < ⟨j, hj⟩ → (y.1 - x.1) % h = 0 →
        (hSortAux N h hh j (Nat.le_of_succ_le hj) σ).1 x ≤
          (hSortAux N h hh j (Nat.le_of_succ_le hj) σ).1 y :=
      fun x y hxy hy hd' ↦ ih (Nat.le_of_succ_le hj) x y hxy hy hd'
    exact bubbleStep_sorted_prefix N h hh ⟨j, hj⟩ _ hpre a b hab (Nat.lt_succ_iff.mp hb) hd

/-- Applying the swap trace of `hSort` yields the output permutation of `hSort`. -/
public theorem hSort_applySwaps (N h : ℕ) (σ : Equiv.Perm (Fin N)) :
    applySwaps σ (hSort N h σ).2 = (hSort N h σ).1 := by
  unfold hSort
  split_ifs with hh
  · exact hSortAux_applySwaps N h hh N le_rfl σ
  · rfl

/-- Every swap performed during `hSort N h σ` has distance `h`. -/
public theorem hSort_swaps_dist (N h : ℕ) (σ : Equiv.Perm (Fin N)) :
    ∀ s ∈ (hSort N h σ).2, s.dist = h := by
  unfold hSort
  split_ifs with hh
  · exact hSortAux_swaps_dist N h hh N le_rfl σ
  · intro _ hs; simp at hs

/-- After `hSort N h σ` (with `0 < h`), the resulting permutation is `h`-sorted. -/
public theorem hSort_isStepSorted (N h : ℕ) (hh : 0 < h) (σ : Equiv.Perm (Fin N)) :
    IsStepSorted h (hSort N h σ).1 := by
  unfold hSort
  simp only [hh, ↓reduceDIte]
  intro a b hab hd
  exact hSortAux_sorted N h hh N le_rfl σ a b hab b.2 hd

/-- A permutation is `1`-sorted if and only if it is the identity permutation `1`. -/
public theorem isStepSorted_one_iff_eq_one {N : ℕ} (σ : Equiv.Perm (Fin N)) :
    IsStepSorted 1 σ ↔ σ = 1 := by
  constructor
  · intro h
    have hmono : StrictMono σ := fun a b hab ↦
      lt_of_le_of_ne (h a b hab (Nat.mod_one _)) (fun heq ↦ ne_of_lt hab (σ.injective heq))
    ext i
    have hge : ∀ k : Fin N, k.1 ≤ (σ k).1 := by
      intro k
      induction hk : k.1 generalizing k with
      | zero => exact Nat.zero_le _
      | succ m ih =>
        have hm : m < N := by omega
        have hlt : (⟨m, hm⟩ : Fin N) < k := Fin.lt_def.mpr (by dsimp; omega)
        have hstep : (σ ⟨m, hm⟩).1 < (σ k).1 := hmono hlt
        have := ih ⟨m, hm⟩ rfl
        omega
    have hle : ∀ k : Fin N, (σ k).1 ≤ k.1 := by
      intro k
      suffices hrev : ∀ d : ℕ, ∀ x : Fin N, N - 1 - x.1 = d → (σ x).1 ≤ x.1 by
        exact hrev (N - 1 - k.1) k rfl
      intro d
      induction d with
      | zero =>
        intro x hx
        have : x.1 = N - 1 := by omega
        have := (σ x).2
        omega
      | succ d ih =>
        intro x hx
        have hx1 : x.1 + 1 < N := by omega
        have hlt : x < ⟨x.1 + 1, hx1⟩ := Fin.lt_def.mpr (by dsimp; omega)
        have hstep : (σ x).1 < (σ ⟨x.1 + 1, hx1⟩).1 := hmono hlt
        have hnext : (σ ⟨x.1 + 1, hx1⟩).1 ≤ x.1 + 1 := ih ⟨x.1 + 1, hx1⟩ (by dsimp; omega)
        omega
    exact le_antisymm (hle i) (hge i)
  · rintro rfl a b hab _
    exact le_of_lt hab

/-- `hSort` on the identity permutation performs zero swaps and returns `1`. -/
public theorem hSort_one (N h : ℕ) : hSort N h 1 = (1, []) := by
  unfold hSort
  split_ifs with hh
  · suffices ∀ j (hj : j ≤ N), hSortAux N h hh j hj 1 = (1, []) from this N le_rfl
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [hSortAux, ih (Nat.le_of_succ_le hj)]
      have hb : bubbleStep N h hh ⟨j, hj⟩ 1 = (1, []) := by
        unfold bubbleStep
        split_ifs with hle
        · dsimp only
          have hnot : ¬ (1 : Equiv.Perm (Fin N)) ⟨j, hj⟩ <
              (1 : Equiv.Perm (Fin N)) ⟨j - h, Nat.lt_of_le_of_lt (Nat.sub_le _ _) hj⟩ := by
            simp only [Equiv.Perm.coe_one, id_eq, Fin.lt_def]
            omega
          simp only [hnot, ↓reduceIte]
        · rfl
      simp [hb]
  · rfl

/-- `hSort N h σ` with `N ≤ h` performs zero swaps and leaves `σ` unchanged. -/
public theorem hSort_of_le (N h : ℕ) (hNh : N ≤ h) (σ : Equiv.Perm (Fin N)) :
    hSort N h σ = (σ, []) := by
  unfold hSort
  split_ifs with hh
  · suffices ∀ j (hj : j ≤ N), hSortAux N h hh j hj σ = (σ, []) from this N le_rfl
    intro j hj
    induction j with
    | zero => rfl
    | succ j ih =>
      simp only [hSortAux, ih (Nat.le_of_succ_le hj)]
      have hb : bubbleStep N h hh ⟨j, hj⟩ σ = (σ, []) := by
        unfold bubbleStep
        have hnot : ¬ h ≤ j := by omega
        simp [hnot]
      simp [hb]
  · rfl

/-- Applying the swap trace of `shellsortTrace` yields its output permutation. -/
public theorem shellsortTrace_applySwaps (N : ℕ) (σ : Equiv.Perm (Fin N)) (L : List ℕ) :
    applySwaps σ (shellsortTrace N σ L).2 = (shellsortTrace N σ L).1 := by
  induction L generalizing σ with
  | nil => rfl
  | cons h L ih =>
    simp only [shellsortTrace, applySwaps_append]
    rw [hSort_applySwaps, ih]

/-- Every swap distance in `shellsortTrace N σ L` belongs to `L`. -/
public theorem shellsortTrace_mem_dist (N : ℕ) (σ : Equiv.Perm (Fin N)) (L : List ℕ) :
    ∀ s ∈ (shellsortTrace N σ L).2, s.dist ∈ L := by
  induction L generalizing σ with
  | nil => intro _ hs; simp at hs
  | cons h L ih =>
    intro s hs
    simp only [shellsortTrace, List.mem_append] at hs
    rcases hs with hs₁ | hs₂
    · rw [hSort_swaps_dist N h σ s hs₁]
      exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih _ s hs₂)

/-- When `L` is antitone (`L.Pairwise (· ≥ ·)`), the swap distances in `shellsortTrace` are
non-increasing. -/
public theorem shellsortTrace_pairwise_dist (N : ℕ) (σ : Equiv.Perm (Fin N)) {L : List ℕ}
    (hL : L.Pairwise (· ≥ ·)) :
    ((shellsortTrace N σ L).2.map Swap.dist).Pairwise (· ≥ ·) := by
  induction L generalizing σ with
  | nil => simp
  | cons h L ih =>
    rcases List.pairwise_cons.mp hL with ⟨hhead, htail⟩
    simp only [shellsortTrace, List.map_append, List.pairwise_append]
    refine ⟨?_, ih _ htail, ?_⟩
    · refine List.pairwise_iff_getElem.mpr (fun i j hi hj _ ↦ ?_)
      simp only [List.getElem_map]
      rw [hSort_swaps_dist N h σ _ (List.getElem_mem _),
        hSort_swaps_dist N h σ _ (List.getElem_mem _)]
    · intro a ha b hb
      obtain ⟨sa, hsa, rfl⟩ := List.mem_map.mp ha
      obtain ⟨sb, hsb, rfl⟩ := List.mem_map.mp hb
      rw [hSort_swaps_dist N h σ sa hsa]
      exact hhead sb.dist (shellsortTrace_mem_dist N _ L sb hsb)

/-- Running Shellsort on the identity permutation performs zero swaps and returns `1`. -/
public theorem shellsortTrace_one (N : ℕ) (L : List ℕ) :
    shellsortTrace N 1 L = (1, []) := by
  induction L with
  | nil => rfl
  | cons h L ih =>
    simp [shellsortTrace, hSort_one, ih]

/-- Whenever `1 ∈ L`, Shellsort sorts any permutation `σ` to the identity `1`. -/
public theorem shellsortTrace_sorts (N : ℕ) (σ : Equiv.Perm (Fin N)) {L : List ℕ}
    (h1 : 1 ∈ L) :
    (shellsortTrace N σ L).1 = 1 := by
  induction L generalizing σ with
  | nil => simp at h1
  | cons h L ih =>
    simp only [shellsortTrace]
    rcases List.mem_cons.mp h1 with rfl | h1'
    · have hsorted : IsStepSorted 1 (hSort N 1 σ).1 := hSort_isStepSorted N 1 Nat.one_pos σ
      rw [(isStepSorted_one_iff_eq_one _).mp hsorted, shellsortTrace_one]
    · exact ih _ h1'

/-- For any gap sequence `L`, the Shellsort trace is a valid swap sequence for `(N, σ, L)`. -/
public theorem shellsortTrace_isValidSwapSeq (N : ℕ) (σ : Equiv.Perm (Fin N)) {L : List ℕ}
    (hL : IsGapSeq L) :
    IsValidSwapSeq N σ L (shellsortTrace N σ L).2 :=
  ⟨by rw [shellsortTrace_applySwaps, shellsortTrace_sorts N σ hL.one_mem],
   shellsortTrace_pairwise_dist N σ (hL.1.imp le_of_lt),
   shellsortTrace_mem_dist N σ L⟩

/-- There exists a valid swap sequence attaining `minSwapSortLen N σ L` whenever `IsGapSeq L`. -/
public theorem exists_minSwapSortLen_seq (N : ℕ) (σ : Equiv.Perm (Fin N)) {L : List ℕ}
    (hL : IsGapSeq L) :
    ∃ sw : List (Swap N), sw.length = minSwapSortLen N σ L ∧ IsValidSwapSeq N σ L sw := by
  unfold minSwapSortLen
  exact Nat.sInf_mem
    (s := { t : ℕ | ∃ sw : List (Swap N), sw.length = t ∧ IsValidSwapSeq N σ L sw })
    ⟨(shellsortTrace N σ L).2.length, (shellsortTrace N σ L).2, rfl,
      shellsortTrace_isValidSwapSeq N σ hL⟩

/-- The minimum valid swap sequence length `t(N, σ, L)` is at most the Shellsort swap count
`T(N, σ, L)`. -/
public theorem minSwapSortLen_le_shellsortSwaps (N : ℕ) (σ : Equiv.Perm (Fin N)) {L : List ℕ}
    (hL : IsGapSeq L) :
    minSwapSortLen N σ L ≤ shellsortSwaps N σ L := by
  unfold minSwapSortLen shellsortSwaps
  exact Nat.sInf_le
    (s := { t : ℕ | ∃ sw : List (Swap N), sw.length = t ∧ IsValidSwapSeq N σ L sw })
    ⟨(shellsortTrace N σ L).2, rfl, shellsortTrace_isValidSwapSeq N σ hL⟩

/-- Filtering out gaps `≥ N` does not change `shellsortSwaps N σ L`. -/
public theorem shellsortSwaps_filter_lt (N : ℕ) (σ : Equiv.Perm (Fin N)) (L : List ℕ) :
    shellsortSwaps N σ (L.filter (· < N)) = shellsortSwaps N σ L := by
  induction L generalizing σ with
  | nil => rfl
  | cons h L ih =>
    by_cases hh : h < N
    · simp only [List.filter_cons, hh, decide_true, ↓reduceIte, shellsortSwaps_cons, ih]
    · simp only [List.filter_cons, hh, decide_false, Bool.false_eq_true, ↓reduceIte,
        shellsortSwaps_cons, hSort_of_le N h (not_lt.mp hh), List.length_nil, zero_add, ih]

/-! ### Potential Swap Estimate -/

/-- Real part of `permPotential N σ z`. -/
public theorem permPotential_re (N : ℕ) (σ : Equiv.Perm (Fin N)) (z : ℂ) :
    (permPotential N σ z).re = ∑ i : Fin N, (((σ i).1 + 1 : ℕ) : ℝ) * (z ^ (i.1 + 1)).re := by
  simp [permPotential, Complex.re_sum, Complex.mul_re]

/-- Imaginary part of `permPotential N σ z`. -/
public theorem permPotential_im (N : ℕ) (σ : Equiv.Perm (Fin N)) (z : ℂ) :
    (permPotential N σ z).im = ∑ i : Fin N, (((σ i).1 + 1 : ℕ) : ℝ) * (z ^ (i.1 + 1)).im := by
  simp [permPotential, Complex.im_sum, Complex.mul_im]

/-- Potential difference from the identity is bounded by total position displacement when
`‖z‖ = 1`. -/
public theorem norm_permPotential_sub_one_le (N : ℕ) (σ : Equiv.Perm (Fin N))
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖permPotential N σ z - permPotential N 1 z‖ ≤
      ∑ i : Fin N, |((σ i).1 : ℝ) - (i.1 : ℝ)| := by
  simp only [permPotential, ← Finset.sum_sub_distrib]
  calc ‖∑ i : Fin N, ((((σ i).1 + 1 : ℕ) : ℂ) * z ^ (i.1 + 1) -
          ((((1 : Equiv.Perm (Fin N)) i).1 + 1 : ℕ) : ℂ) * z ^ (i.1 + 1))‖
      ≤ ∑ i : Fin N, ‖((((σ i).1 + 1 : ℕ) : ℂ) * z ^ (i.1 + 1) -
          ((((1 : Equiv.Perm (Fin N)) i).1 + 1 : ℕ) : ℂ) * z ^ (i.1 + 1))‖ :=
        norm_sum_le _ _
    _ = ∑ i : Fin N, |((σ i).1 : ℝ) - (i.1 : ℝ)| := by
        refine Finset.sum_congr rfl (fun i _ ↦ ?_)
        have hfac : ((((σ i).1 + 1 : ℕ) : ℂ) * z ^ (i.1 + 1) -
            ((((1 : Equiv.Perm (Fin N)) i).1 + 1 : ℕ) : ℂ) * z ^ (i.1 + 1)) =
            Complex.ofReal (((σ i).1 : ℝ) - (i.1 : ℝ)) * z ^ (i.1 + 1) := by
          simp only [Equiv.Perm.coe_one, id_eq, Nat.cast_add, Nat.cast_one,
            Complex.ofReal_sub, Complex.ofReal_natCast]
          ring
        rw [hfac, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_pow, hz, one_pow, mul_one]

/-- A single swap `s` changes `permPotential N σ z` (with `‖z‖ = 1`) by at most
`N * ‖z ^ s.dist - 1‖` (Section 2, proof of Theorem 1). -/
public theorem norm_permPotential_swap_sub_le {N : ℕ} (s : Swap N) (σ : Equiv.Perm (Fin N))
    {z : ℂ} (hz : ‖z‖ = 1) :
    ‖permPotential N (s.apply σ) z - permPotential N σ z‖ ≤ (N : ℝ) * ‖z ^ s.dist - 1‖ := by
  have hdiff : permPotential N (s.apply σ) z - permPotential N σ z =
      ((((σ s.i).1 : ℂ) - ((σ s.j).1 : ℂ)) * z ^ (s.i.1 + 1)) * (z ^ s.dist - 1) := by
    simp only [permPotential, ← Finset.sum_sub_distrib]
    have hzero : ∀ k ∈ (Finset.univ : Finset (Fin N)),
        k ∉ ({s.i, s.j} : Finset (Fin N)) →
        (((s.apply σ k).1 + 1 : ℕ) : ℂ) * z ^ (k.1 + 1) -
          (((σ k).1 + 1 : ℕ) : ℂ) * z ^ (k.1 + 1) = 0 := by
      intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      rw [s.apply_of_ne σ hk.1 hk.2, sub_self]
    rw [← Finset.sum_subset (Finset.subset_univ {s.i, s.j}) hzero,
      Finset.sum_pair (ne_of_lt s.lt)]
    simp only [s.apply_i, s.apply_j, Nat.cast_add, Nat.cast_one]
    have hpow : z ^ (s.j.1 + 1) = z ^ (s.i.1 + 1) * z ^ s.dist := by
      rw [← pow_add]
      congr 1
      have := s.lt
      simp only [Swap.dist]
      omega
    rw [hpow]
    ring
  rw [hdiff, norm_mul, norm_mul, norm_pow, hz, one_pow, mul_one]
  gcongr
  have hcast : (((σ s.i).1 : ℂ) - ((σ s.j).1 : ℂ)) =
      Complex.ofReal (((σ s.i).1 : ℝ) - ((σ s.j).1 : ℝ)) := by
    rw [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast]
  rw [hcast, Complex.norm_real, Real.norm_eq_abs]
  have hi : ((σ s.i).1 : ℝ) < N := Nat.cast_lt.mpr (σ s.i).2
  have hj : ((σ s.j).1 : ℝ) < N := Nat.cast_lt.mpr (σ s.j).2
  have hi0 : (0 : ℝ) ≤ (σ s.i).1 := Nat.cast_nonneg _
  have hj0 : (0 : ℝ) ≤ (σ s.j).1 := Nat.cast_nonneg _
  rw [abs_le]
  constructor <;> linarith

/-! ### `h`-Inversion Count Identity and Bounds -/

private theorem hInversions_eq_zero_of_isStepSorted {N h : ℕ} {σ : Equiv.Perm (Fin N)}
    (hsort : IsStepSorted h σ) : hInversions N h σ = 0 := by
  unfold hInversions
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro p _ ⟨hlt, hmod, hinv⟩
  exact not_lt_of_ge (hsort p.1 p.2 hlt hmod) hinv

private theorem hInversions_swap_adj {N h : ℕ} (hh : 0 < h) (s : Swap N) (hs : s.dist = h)
    (σ : Equiv.Perm (Fin N)) (hinv : σ s.j < σ s.i) :
    hInversions N h (s.apply σ) + 1 = hInversions N h σ := by
  unfold hInversions
  set S₁ := (Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin N × Fin N ↦
      p.1 < p.2 ∧ (p.2.1 - p.1.1) % h = 0 ∧ (s.apply σ) p.2 < (s.apply σ) p.1)
  set S₀ := (Finset.univ ×ˢ Finset.univ).filter
    (fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ (p.2.1 - p.1.1) % h = 0 ∧ σ p.2 < σ p.1)
  have hs_add : s.i.1 + h = s.j.1 := by
    have : s.j.1 - s.i.1 = h := hs
    have : s.i.1 < s.j.1 := s.lt
    omega
  have hmem0 : (s.i, s.j) ∈ S₀ := by
    simp only [S₀, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
    refine ⟨s.lt, ?_, hinv⟩
    have : s.j.1 - s.i.1 = h := hs
    rw [this, Nat.mod_self]
  set e : Equiv.Perm (Fin N) := Equiv.swap s.i s.j
  have he_self : ∀ x, e (e x) = x := fun x ↦ Equiv.swap_apply_self ..
  have hmod_e : ∀ x : Fin N, (e x).1 % h = x.1 % h := by
    intro x
    by_cases hxi : x = s.i
    · subst hxi
      simp only [e, Equiv.swap_apply_left]
      rw [← hs_add]; simp
    · by_cases hxj : x = s.j
      · subst hxj
        simp only [e, Equiv.swap_apply_right]
        rw [← hs_add]; simp
      · simp [e, Equiv.swap_apply_of_ne_of_ne hxi hxj]
  have hno_between : ∀ x : Fin N, s.i < x → x < s.j → (x.1 - s.i.1) % h ≠ 0 := by
    intro x hx1 hx2 hmod
    have : h ≤ x.1 - s.i.1 := Nat.le_of_dvd (Nat.sub_pos_of_lt hx1) (Nat.dvd_of_mod_eq_zero hmod)
    have : s.i.1 < x.1 := hx1
    have : x.1 < s.j.1 := hx2
    omega
  have hmap_ord : ∀ a b : Fin N, a < b → (b.1 - a.1) % h = 0 → (a, b) ≠ (s.i, s.j) →
      e a < e b ∧ ((e b).1 - (e a).1) % h = 0 := by
    intro a b hab hmod hne
    have hmod_ab : a.1 % h = b.1 % h := by
      have hsub : b.1 - a.1 + a.1 = b.1 := Nat.sub_add_cancel (le_of_lt hab)
      calc a.1 % h = (0 + a.1 % h) % h := by simp
        _ = ((b.1 - a.1) % h + a.1 % h) % h := by rw [hmod]
        _ = (b.1 - a.1 + a.1) % h := (Nat.add_mod _ _ _).symm
        _ = b.1 % h := by rw [hsub]
    have hmod_ea_eb : (e a).1 % h = (e b).1 % h := by
      rw [hmod_e, hmod_e, hmod_ab]
    have hlt_e : e a < e b := by
      by_cases hai : a = s.i
      · subst hai
        have hbj : b ≠ s.j := fun h ↦ hne (by subst h; rfl)
        have hgt : s.j < b := by
          rcases lt_or_gt_of_ne hbj with hlt | hgt
          · exfalso; exact hno_between b hab hlt hmod
          · exact hgt
        simp only [e, Equiv.swap_apply_left, Equiv.swap_apply_of_ne_of_ne (ne_of_gt hab) hbj]
        exact hgt
      · by_cases haj : a = s.j
        · subst haj
          have hbi : b ≠ s.i := ne_of_gt (lt_trans s.lt hab)
          have hbj : b ≠ s.j := ne_of_gt hab
          simp only [e, Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hbi hbj]
          exact lt_trans s.lt hab
        · by_cases hbi : b = s.i
          · subst hbi
            simp only [e, Equiv.swap_apply_of_ne_of_ne hai haj, Equiv.swap_apply_left]
            exact lt_trans hab s.lt
          · by_cases hbj : b = s.j
            · subst hbj
              have hlt : a < s.i := by
                rcases lt_or_gt_of_ne hai with hlt | hgt
                · exact hlt
                · exfalso
                  have hsub : (a.1 - s.i.1) % h = 0 := by
                    have ha1 : a.1 < s.j.1 := hab
                    have hi1 : s.i.1 < a.1 := hgt
                    have hsum : (s.j.1 - a.1) + (a.1 - s.i.1) = h := by omega
                    have h1 : ((s.j.1 - a.1) + (a.1 - s.i.1)) % h = 0 := by rw [hsum, Nat.mod_self]
                    rw [Nat.add_mod, hmod, zero_add, Nat.mod_mod] at h1
                    exact h1
                  exact hno_between a hgt hab hsub
              simp only [e, Equiv.swap_apply_of_ne_of_ne hai haj, Equiv.swap_apply_right]
              exact hlt
            · simp only [e, Equiv.swap_apply_of_ne_of_ne hai haj,
                Equiv.swap_apply_of_ne_of_ne hbi hbj]
              exact hab
    refine ⟨hlt_e, ?_⟩
    have ha_div := Nat.div_add_mod (e a).1 h
    have hb_div := Nat.div_add_mod (e b).1 h
    have hdiv : (e b).1 - (e a).1 = h * ((e b).1 / h - (e a).1 / h) := by
      have hle_div : (e a).1 / h ≤ (e b).1 / h := by nlinarith [Nat.lt_iff_add_one_le.mp hlt_e]
      rw [Nat.mul_sub_left_distrib]
      omega
    rw [hdiv, Nat.mul_mod_right]
  have hcard : S₁.card = (S₀.erase (s.i, s.j)).card := by
    refine Finset.card_bij (fun p _ ↦ (e p.1, e p.2)) ?_ ?_ ?_
    · intro p hp
      simp only [S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      obtain ⟨hlt, hmod, hval⟩ := hp
      have hne : p ≠ (s.i, s.j) := by
        intro heq
        have hp1 : p.1 = s.i := congrArg Prod.fst heq
        have hp2 : p.2 = s.j := congrArg Prod.snd heq
        rw [hp1, hp2, s.apply_i, s.apply_j] at hval
        exact lt_asymm hinv hval
      obtain ⟨hlt', hmod'⟩ := hmap_ord p.1 p.2 hlt hmod hne
      simp only [Finset.mem_erase, S₀, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and]
      refine ⟨?_, hlt', hmod', ?_⟩
      · intro heq
        have h1 : e p.1 = s.i := congrArg Prod.fst heq
        have h2 : e p.2 = s.j := congrArg Prod.snd heq
        have hp1 : p.1 = s.j := by simpa [e] using congrArg e h1
        have hp2 : p.2 = s.i := by simpa [e] using congrArg e h2
        rw [hp1, hp2] at hlt
        exact lt_asymm s.lt hlt
      · simpa [Swap.apply, e] using hval
    · intro p₁ _ p₂ _ h
      have h1 : e p₁.1 = e p₂.1 := congrArg Prod.fst h
      have h2 : e p₁.2 = e p₂.2 := congrArg Prod.snd h
      exact Prod.ext (e.injective h1) (e.injective h2)
    · intro q hq
      simp only [Finset.mem_erase, S₀, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and] at hq
      obtain ⟨hne, hlt, hmod, hval⟩ := hq
      obtain ⟨hlt', hmod'⟩ := hmap_ord q.1 q.2 hlt hmod hne
      refine ⟨(e q.1, e q.2), ?_, ?_⟩
      · simp only [S₁, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
        refine ⟨hlt', hmod', ?_⟩
        simpa [Swap.apply, e, he_self] using hval
      · exact Prod.ext (he_self q.1) (he_self q.2)
  rw [hcard, Finset.card_erase_of_mem hmem0]
  have hpos : 0 < S₀.card := Finset.card_pos.mpr ⟨(s.i, s.j), hmem0⟩
  omega

private theorem bubbleStep_hInversions (N h : ℕ) (hh : 0 < h) (k : Fin N)
    (σ : Equiv.Perm (Fin N)) :
    hInversions N h (bubbleStep N h hh k σ).1 + (bubbleStep N h hh k σ).2.length =
      hInversions N h σ := by
  induction hk : k.1 using Nat.strong_induction_on generalizing k σ with
  | ind m ih =>
    subst hk
    unfold bubbleStep
    split_ifs with hle
    · dsimp only
      split_ifs with hlt
      · set prev : Fin N := ⟨k.1 - h, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.2⟩
        set s : Swap N := ⟨prev, k, Nat.sub_lt (lt_of_lt_of_le hh hle) hh⟩
        have hs : s.dist = h := by simp [s, Swap.dist, prev]; omega
        have hrec := ih prev.1 s.lt prev (s.apply σ) rfl
        have hstep := hInversions_swap_adj hh s hs σ hlt
        simp only [List.length_cons]
        dsimp only [prev] at hrec
        omega
      · simp
    · simp

private theorem hSortAux_hInversions (N h : ℕ) (hh : 0 < h) (j : ℕ) (hj : j ≤ N)
    (σ : Equiv.Perm (Fin N)) :
    hInversions N h (hSortAux N h hh j hj σ).1 + (hSortAux N h hh j hj σ).2.length =
      hInversions N h σ := by
  induction j with
  | zero => simp [hSortAux]
  | succ j ih =>
    simp only [hSortAux, List.length_append]
    have h1 := ih (Nat.le_of_succ_le hj)
    have h2 := bubbleStep_hInversions N h hh ⟨j, hj⟩ (hSortAux N h hh j (Nat.le_of_succ_le hj) σ).1
    omega

/-- The number of swaps performed by `hSort N h σ` (for `0 < h`) equals `hInversions N h σ`. -/
public theorem hSort_swaps_length_eq_hInversions (N h : ℕ) (hh : 0 < h)
    (σ : Equiv.Perm (Fin N)) :
    (hSort N h σ).2.length = hInversions N h σ := by
  have htot : hInversions N h (hSort N h σ).1 + (hSort N h σ).2.length = hInversions N h σ := by
    unfold hSort
    simp only [hh, ↓reduceDIte]
    exact hSortAux_hInversions N h hh N le_rfl σ
  have hzero := hInversions_eq_zero_of_isStepSorted (hSort_isStepSorted N h hh σ)
  omega

/-- Trivial quadratic upper bound on `hInversions N h σ`. -/
public theorem hInversions_le_sq (N h : ℕ) (σ : Equiv.Perm (Fin N)) :
    hInversions N h σ ≤ N * N := by
  unfold hInversions
  calc ((Finset.univ ×ˢ Finset.univ).filter _).card
      ≤ (Finset.univ ×ˢ Finset.univ : Finset (Fin N × Fin N)).card := Finset.card_filter_le _ _
    _ = N * N := by simp

/-- Every `h`-pass performs at most `N * N` swaps. -/
public theorem hSort_swaps_length_le_sq (N h : ℕ) (σ : Equiv.Perm (Fin N)) :
    (hSort N h σ).2.length ≤ N * N := by
  by_cases hh : 0 < h
  · rw [hSort_swaps_length_eq_hInversions N h hh σ]
    exact hInversions_le_sq N h σ
  · unfold hSort
    simp [hh]

/-- Total Shellsort swaps are at most `L.length * N^2`. -/
public theorem shellsortSwaps_le_length_mul_sq (N : ℕ) (σ : Equiv.Perm (Fin N)) (L : List ℕ) :
    shellsortSwaps N σ L ≤ L.length * (N * N) := by
  induction L generalizing σ with
  | nil => simp [shellsortSwaps]
  | cons h L ih =>
    rw [shellsortSwaps_cons, List.length_cons, Nat.succ_mul]
    have h1 := hSort_swaps_length_le_sq N h σ
    have h2 := ih (hSort N h σ).1
    omega

/-- The reversal permutation `Fin.revPerm` incurs `N * (N - 1) / 2` swaps under `L = [1]`. -/
public theorem shellsortSwaps_singleton_one_revPerm (N : ℕ) :
    shellsortSwaps N Fin.revPerm [1] = N * (N - 1) / 2 := by
  rw [shellsortSwaps_cons, show shellsortSwaps N (hSort N 1 Fin.revPerm).1 [] = 0 from rfl,
    add_zero, hSort_swaps_length_eq_hInversions N 1 Nat.one_pos Fin.revPerm]
  unfold hInversions
  have hset : (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ (p.2.1 - p.1.1) % 1 = 0 ∧
        Fin.revPerm p.2 < Fin.revPerm p.1) =
      (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, Nat.mod_one,
      Fin.revPerm_apply, Fin.lt_def, Fin.val_rev]
    constructor
    · intro h; exact h.1
    · intro hlt
      refine ⟨hlt, ?_⟩
      have h2 := p.2.2
      omega
  rw [hset]
  have hbij : ((Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2)).card =
      ∑ j : Fin N, j.1 := by
    have hpart : (Finset.univ ×ˢ Finset.univ).filter (fun p : Fin N × Fin N ↦ p.1 < p.2) =
        Finset.univ.biUnion (fun j : Fin N ↦ (Finset.Iio j).image (fun i ↦ (i, j))) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_Iio, Prod.mk.injEq]
      constructor
      · intro hab; exact ⟨b, a, hab, rfl, rfl⟩
      · rintro ⟨j, i, hij, rfl, rfl⟩; exact hij
    rw [hpart, Finset.card_biUnion]
    · refine Finset.sum_congr rfl (fun j _ ↦ ?_)
      rw [Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h), Fin.card_Iio]
    · intro j₁ _ j₂ _ hne
      refine Finset.disjoint_left.mpr (fun p hp1 hp2 ↦ ?_)
      simp only [Finset.mem_image, Finset.mem_Iio] at hp1 hp2
      obtain ⟨_, _, rfl⟩ := hp1
      obtain ⟨_, _, heq⟩ := hp2
      exact hne (congrArg Prod.snd heq).symm
  rw [hbij, Fin.sum_univ_eq_sum_range (fun k ↦ k), Finset.sum_range_id]

/-- If `σ` is both `2h`-sorted and `3h`-sorted (with `0 < h`), then `hInversions N h σ ≤ N`. -/
public theorem hInversions_le_of_two_three_sorted {N h : ℕ} (hh : 0 < h)
    {σ : Equiv.Perm (Fin N)} (h2 : IsStepSorted (2 * h) σ) (h3 : IsStepSorted (3 * h) σ) :
    hInversions N h σ ≤ N := by
  have hge2 : ∀ k : ℕ, 2 ≤ k → ∀ i j : Fin N, j.1 = i.1 + k * h → σ i ≤ σ j := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      intro hk i j hij
      have hlt : i < j := Fin.lt_def.mpr (by nlinarith)
      by_cases hk2 : k = 2
      · subst hk2
        have hsub : j.1 - i.1 = 2 * h := by omega
        exact h2 i j hlt (by rw [hsub, Nat.mod_self])
      · by_cases hk3 : k = 3
        · subst hk3
          have hsub : j.1 - i.1 = 3 * h := by omega
          exact h3 i j hlt (by rw [hsub, Nat.mod_self])
        · have hk4 : 4 ≤ k := by omega
          have hmid_lt : i.1 + 2 * h < N := by
            have := j.2
            nlinarith
          set mid : Fin N := ⟨i.1 + 2 * h, hmid_lt⟩
          have h1 : σ i ≤ σ mid :=
            ih 2 (by omega) le_rfl i mid rfl
          have h2' : σ mid ≤ σ j :=
            ih (k - 2) (by omega) (by omega) mid j (by
              change j.1 = i.1 + 2 * h + (k - 2) * h
              have : 2 + (k - 2) = k := by omega
              nlinarith)
          exact le_trans h1 h2'
  unfold hInversions
  have hsub : (Finset.univ ×ˢ Finset.univ).filter
      (fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ (p.2.1 - p.1.1) % h = 0 ∧ σ p.2 < σ p.1) ⊆
      Finset.univ.image (fun i : Fin N ↦
        if hi : i.1 + h < N then (i, ⟨i.1 + h, hi⟩) else (i, i)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
    obtain ⟨hlt, hmod, hinv⟩ := hp
    obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero hmod
    have hk_pos : 0 < k := by
      have : 0 < p.2.1 - p.1.1 := Nat.sub_pos_of_lt hlt
      by_contra h0
      have : k = 0 := by omega
      subst this; simp at hk; omega
    have hk_eq : k = 1 := by
      by_contra hne
      have hk2 : 2 ≤ k := by omega
      have hadd : p.1.1 + (p.2.1 - p.1.1) = p.2.1 := Nat.add_sub_of_le (le_of_lt hlt)
      have hle := hge2 k hk2 p.1 p.2 (by linarith)
      exact not_lt_of_ge hle hinv
    subst hk_eq
    have hp2_eq : p.2.1 = p.1.1 + h := by
      have : p.1.1 < p.2.1 := hlt
      omega
    have hi_lt : p.1.1 + h < N := by rw [← hp2_eq]; exact p.2.2
    rw [Finset.mem_image]
    refine ⟨p.1, Finset.mem_univ _, ?_⟩
    simp only [hi_lt, ↓reduceDIte]
    exact Prod.ext rfl (Fin.ext hp2_eq.symm)
  calc ((Finset.univ ×ˢ Finset.univ).filter _).card
      ≤ (Finset.univ.image _).card := Finset.card_le_card hsub
    _ ≤ (Finset.univ : Finset (Fin N)).card := Finset.card_image_le
    _ = N := Fintype.card_fin N

/-- Residue-class upper bound: for `0 < h ≤ N`, `(hInversions N h σ : ℝ) ≤ N^2 / h`. -/
public theorem hInversions_le_div_bound {N h : ℕ} (hh : 0 < h) (hN : h ≤ N)
    (σ : Equiv.Perm (Fin N)) :
    (hInversions N h σ : ℝ) ≤ (N : ℝ) ^ 2 / h := by
  have hcount : hInversions N h σ ≤ h * ((N / h + 1) * (N / h) / 2) := by
    unfold hInversions
    have hsub : (Finset.univ ×ˢ Finset.univ).filter
        (fun p : Fin N × Fin N ↦ p.1 < p.2 ∧ (p.2.1 - p.1.1) % h = 0 ∧ σ p.2 < σ p.1) ⊆
        (Finset.range h).biUnion (fun r ↦
          ((Finset.range (N / h + 1) ×ˢ Finset.range (N / h + 1)).filter
            (fun q : ℕ × ℕ ↦ q.1 < q.2)).biUnion (fun q ↦
              if h1 : r + q.1 * h < N then
                if h2 : r + q.2 * h < N then {(⟨r + q.1 * h, h1⟩, ⟨r + q.2 * h, h2⟩)}
                else ∅
              else ∅)) := by
      intro p hp
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hp
      obtain ⟨hlt, hmod, _⟩ := hp
      have hmod_eq : p.1.1 % h = p.2.1 % h := by
        have hsub' : p.2.1 - p.1.1 + p.1.1 = p.2.1 := Nat.sub_add_cancel (le_of_lt hlt)
        calc p.1.1 % h = (0 + p.1.1 % h) % h := by simp
          _ = ((p.2.1 - p.1.1) % h + p.1.1 % h) % h := by rw [hmod]
          _ = (p.2.1 - p.1.1 + p.1.1) % h := (Nat.add_mod _ _ _).symm
          _ = p.2.1 % h := by rw [hsub']
      rw [Finset.mem_biUnion]
      refine ⟨p.1.1 % h, Finset.mem_range.mpr (Nat.mod_lt _ hh), ?_⟩
      rw [Finset.mem_biUnion]
      have hq1 : p.1.1 / h < N / h + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt p.1.2))
      have hq2 : p.2.1 / h < N / h + 1 := Nat.lt_succ_of_le (Nat.div_le_div_right (le_of_lt p.2.2))
      have hqlt : p.1.1 / h < p.2.1 / h := by
        have h1 := Nat.div_add_mod p.1.1 h
        have h2 := Nat.div_add_mod p.2.1 h
        have : p.1.1 < p.2.1 := hlt
        nlinarith
      refine ⟨(p.1.1 / h, p.2.1 / h), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
        exact ⟨⟨hq1, hq2⟩, hqlt⟩
      · have heq1 : p.1.1 % h + p.1.1 / h * h = p.1.1 := by
          have := Nat.div_add_mod p.1.1 h; linarith
        have heq2 : p.1.1 % h + p.2.1 / h * h = p.2.1 := by
          have := Nat.div_add_mod p.2.1 h; linarith
        have hlt1 : p.1.1 % h + p.1.1 / h * h < N := by rw [heq1]; exact p.1.2
        have hlt2 : p.1.1 % h + p.2.1 / h * h < N := by rw [heq2]; exact p.2.2
        simp only [hlt1, hlt2, ↓reduceDIte, Finset.mem_singleton]
        exact Prod.ext (Fin.ext heq1.symm) (Fin.ext heq2.symm)
    have hcard_pairs : ∀ m : ℕ,
        ((Finset.range m ×ˢ Finset.range m).filter (fun q : ℕ × ℕ ↦ q.1 < q.2)).card =
          m * (m - 1) / 2 := by
      intro m
      have hbij : ((Finset.range m ×ˢ Finset.range m).filter (fun q : ℕ × ℕ ↦ q.1 < q.2)).card =
          ∑ j ∈ Finset.range m, j := by
        have hpart : (Finset.range m ×ˢ Finset.range m).filter (fun q : ℕ × ℕ ↦ q.1 < q.2) =
            (Finset.range m).biUnion (fun j ↦ (Finset.range j).image (fun i ↦ (i, j))) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range, Finset.mem_biUnion,
            Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨_, hb⟩, hab⟩; exact ⟨b, hb, a, hab, rfl, rfl⟩
          · rintro ⟨j, hj, i, hij, rfl, rfl⟩; exact ⟨⟨lt_trans hij hj, hj⟩, hij⟩
        rw [hpart, Finset.card_biUnion]
        · refine Finset.sum_congr rfl (fun j _ ↦ ?_)
          rw [Finset.card_image_of_injective _ (fun a b h ↦ congrArg Prod.fst h), Finset.card_range]
        · intro j₁ _ j₂ _ hne
          refine Finset.disjoint_left.mpr (fun p hp1 hp2 ↦ ?_)
          simp only [Finset.mem_image, Finset.mem_range] at hp1 hp2
          obtain ⟨_, _, rfl⟩ := hp1
          obtain ⟨_, _, heq⟩ := hp2
          exact hne (congrArg Prod.snd heq).symm
      rw [hbij, Finset.sum_range_id]
    calc ((Finset.univ ×ˢ Finset.univ).filter _).card
        ≤ ((Finset.range h).biUnion _).card := Finset.card_le_card hsub
      _ ≤ ∑ r ∈ Finset.range h, (((Finset.range (N / h + 1) ×ˢ Finset.range (N / h + 1)).filter
            (fun q : ℕ × ℕ ↦ q.1 < q.2)).biUnion _).card := Finset.card_biUnion_le
      _ ≤ ∑ _r ∈ Finset.range h,
            ((Finset.range (N / h + 1) ×ˢ Finset.range (N / h + 1)).filter
              (fun q : ℕ × ℕ ↦ q.1 < q.2)).card := by
          refine Finset.sum_le_sum (fun r _ ↦ ?_)
          calc (((Finset.range (N / h + 1) ×ˢ Finset.range (N / h + 1)).filter _).biUnion _).card
              ≤ ∑ q ∈ (Finset.range (N / h + 1) ×ˢ Finset.range (N / h + 1)).filter
                  (fun q : ℕ × ℕ ↦ q.1 < q.2), 1 := by
                refine le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun q _ ↦ ?_))
                split_ifs <;> simp
            _ = _ := by simp
      _ = h * ((N / h + 1) * (N / h) / 2) := by
          rw [Finset.sum_const, Finset.card_range, smul_eq_mul, hcard_pairs (N / h + 1)]
          simp
  have hhpos : (0 : ℝ) < h := Nat.cast_pos.mpr hh
  rw [le_div_iff₀ hhpos]
  have hmul : hInversions N h σ * h ≤ N * N := by
    have hq_le : h * (N / h) ≤ N := Nat.mul_div_le N h
    have hq1 : 1 ≤ N / h := (Nat.le_div_iff_mul_le hh).mpr (by simpa using hN)
    have hdiv_le : (N / h + 1) * (N / h) / 2 ≤ (N / h) * (N / h) :=
      Nat.div_le_of_le_mul (by nlinarith)
    have h1 : hInversions N h σ ≤ h * ((N / h) * (N / h)) :=
      le_trans hcount (Nat.mul_le_mul_left h hdiv_le)
    calc hInversions N h σ * h
        ≤ h * ((N / h) * (N / h)) * h := Nat.mul_le_mul_right h h1
      _ = (h * (N / h)) * (h * (N / h)) := by ring
      _ ≤ N * N := Nat.mul_le_mul hq_le hq_le
  have hcast : ((hInversions N h σ * h : ℕ) : ℝ) ≤ ((N * N : ℕ) : ℝ) := Nat.cast_le.mpr hmul
  push_cast at hcast
  linarith

/-! ### `gapCount` Semantic Extraction -/

/-- Enumerate the `gapCount L N x` entries `s ∈ L` satisfying `x ≤ s < N` as a function
`Fin (gapCount L N x) → ℕ`. -/
public theorem exists_fin_of_gapCount (L : List ℕ) (N : ℕ) (x : ℝ) :
    ∃ a : Fin (gapCount L N x) → ℕ,
      (∀ i, a i ∈ L ∧ x ≤ (a i : ℝ) ∧ a i < N) ∧
      (∀ s ∈ L, x ≤ (s : ℝ) → s < N → ∃ i, a i = s) := by
  classical
  set p : ℕ → Bool := fun s ↦ decide (x ≤ (s : ℝ) ∧ s < N)
  set F := L.filter p
  have hlen : F.length = gapCount L N x := by
    unfold gapCount
    rw [List.countP_eq_length_filter]
  refine ⟨fun i ↦ F[i.1]'(by omega), ?_, ?_⟩
  · intro i
    have hmem : F[i.1]'(by omega) ∈ F := List.getElem_mem _
    obtain ⟨hmL, hmp⟩ := List.mem_filter.mp hmem
    obtain ⟨hx, hlt⟩ := of_decide_eq_true hmp
    exact ⟨hmL, hx, hlt⟩
  · intro s hs hx hlt
    have hmem : s ∈ F := List.mem_filter.mpr ⟨hs, decide_eq_true ⟨hx, hlt⟩⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hmem
    exact ⟨⟨k, by omega⟩, rfl⟩

end Papers.arxiv_2607_08997

end
