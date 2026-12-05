module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bjorn Andreas Ager-Hart, Melissa Beerbower,
   Pamela E. Harris, Joakim Jakovleski, Matt McClinton, "Counting ℓ-Interval Fubini Rankings
   Through their Parking Outcomes", arXiv:2603.00693 (v1), https://arxiv.org/abs/2603.00693v1.
   Original paper copyright (c) 2026 the authors, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import PaperLib.Combinatorics.Derangements.EulerianSeries
public import PaperLib.Combinatorics.Derangements.Excedance
public import PaperLib.Combinatorics.Enumerative.Composition
public import Mathlib.Data.Fin.Tuple.Sort

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Perm

/-!
# Maximal Increasing Runs of Permutations and Composition Enumeration

This module models the maximal contiguous increasing runs of a permutation
`π : Equiv.Perm (Fin n)` via Mathlib's `Composition n`, connects the number of runs to
`Equiv.Perm.descentCount` and `Nat.eulerianNumber` (including Worpitzky's explicit formula, Eq. 1),
defines the composition-indexed permutation count `Papers.arxiv_2603_00693.compPermCount`
(`A(n, c)`), and proves the block-sorting multinomial coarsening identity used to compute `A(n, c)`.

## Main declarations

- `Papers.arxiv_2603_00693.permDescentIndices`, `Papers.arxiv_2603_00693.runComposition`,
  `Papers.arxiv_2603_00693.runCount`, `Papers.arxiv_2603_00693.runSlice`: internal descent
  indices, the `Composition n` of maximal increasing runs of `π`, the number of runs, and the
  `r`-th run slice.
- `Papers.arxiv_2603_00693.length_runComposition_of_pos`,
  `Papers.arxiv_2603_00693.runSlice_strictMono`,
  `Papers.arxiv_2603_00693.runSlice_boundary_gt`: fundamental structural properties of runs and
  descents.
- `Papers.arxiv_2603_00693.eulerianNumber_eq_worpitzky_sum`,
  `Papers.arxiv_2603_00693.compPermCount`,
  `Papers.arxiv_2603_00693.sum_compPermCount_filter_length`: Worpitzky's alternating sum
  formula for `Nat.eulerianNumber` (Eq. 1), the count `A(n, c)` of permutations with run
  composition `c`, and summation over `c.length = k` to `Nat.eulerianNumber n (k - 1)`.
- `Papers.arxiv_2603_00693.card_filter_le_runComposition_mul_prod_factorial`,
  `Papers.arxiv_2603_00693.sum_compPermCount_ge`: exact multinomial coarsening formula counting
  permutations whose run composition coarsens `c`.
- `Papers.arxiv_2603_00693.permRuns_witness_371246598`,
  `Papers.arxiv_2603_00693.compPermCount_fin3_witness`: verification of the `n = 9` permutation
  `371246598` (`[2, 4, 2, 1]`) and all `A(3, c)` values.

## Source correspondence

- `Final.tex` (`arXiv:2603.00693v1`):
  - Section 1 (L139–L147): runs of `π`, `371246598` example, Eulerian numbers `A(n, k)` and
    Worpitzky formula (Eq. 1, L146).
  - Section 3: `A(n, c)` and
    `n = 3` example (`A(3, (3)) = 1`, `A(3, (2,1)) = 2`, `A(3, (1,2)) = 2`, `A(3, (1,1,1)) = 1`).
  - Section 4: `A(n, c)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2603_00693

open scoped BigOperators

/-! ### Run composition and run slices of a permutation -/

/-- The finset of internal descent indices `j : Fin (n - 1)` of `π : Equiv.Perm (Fin n)` where
`π (j + 1) < π j`. -/
def permDescentIndices {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin (n - 1)) :=
  Finset.univ.filter fun j : Fin (n - 1) ↦
    π ⟨j.1 + 1, by omega⟩ < π ⟨j.1, by omega⟩

/-- Membership characterization for `permDescentIndices`. -/
@[simp, grind =]
theorem mem_permDescentIndices {n : ℕ} (π : Equiv.Perm (Fin n)) (j : Fin (n - 1)) :
    j ∈ permDescentIndices π ↔ π ⟨j.1 + 1, by omega⟩ < π ⟨j.1, by omega⟩ := by
  simp [permDescentIndices]

/-- The cardinality of `permDescentIndices π` equals `π.descentCount`. -/
@[simp, grind =]
theorem card_permDescentIndices {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (permDescentIndices π).card = π.descentCount := by
  rcases n with _ | m
  · simp [permDescentIndices]
  · rw [Equiv.Perm.descentCount_succ_eq_card_filter]
    congr 1

/-- The `Composition n` whose blocks are the lengths of the maximal contiguous increasing runs of
`π : Equiv.Perm (Fin n)`. -/
def runComposition {n : ℕ} (π : Equiv.Perm (Fin n)) : Composition n :=
  (compositionEquiv n).symm ((compositionAsSetEquiv n).symm (permDescentIndices π))

/-- Definitional unfolding of `runComposition`. -/
theorem runComposition_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    runComposition π =
      (compositionEquiv n).symm ((compositionAsSetEquiv n).symm (permDescentIndices π)) :=
  rfl

/-- Number of maximal increasing runs of `π : Equiv.Perm (Fin n)`. -/
def runCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (runComposition π).length

/-- Definitional unfolding of `runCount`. -/
theorem runCount_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    runCount π = (runComposition π).length :=
  rfl

/-- Boundary characterization for `runComposition π`: for `j : Fin (n - 1)`, `j + 1` is a
boundary of `runComposition π` if and only if `π` has a descent at `j`. -/
@[simp]
theorem succ_mem_boundaries_runComposition {n : ℕ} (π : Equiv.Perm (Fin n))
    (j : Fin (n - 1)) :
    (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (runComposition π).boundaries ↔
      π ⟨j.1 + 1, by omega⟩ < π ⟨j.1, by omega⟩ := by
  have hmem :
      j ∈ compositionAsSetEquiv n (runComposition π).toCompositionAsSet ↔
        (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (runComposition π).boundaries := by
    simp only [compositionAsSetEquiv, Equiv.coe_fn_mk, Set.mem_toFinset]
    change (⟨1 + j.1, by omega⟩ : Fin (n + 1)) ∈ (runComposition π).boundaries ↔
      (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (runComposition π).boundaries
    exact iff_of_eq (congrArg (· ∈ (runComposition π).boundaries) (Fin.ext (Nat.add_comm 1 j.1)))
  have hcomp : compositionAsSetEquiv n (runComposition π).toCompositionAsSet =
      permDescentIndices π := by
    change compositionAsSetEquiv n
      ((compositionEquiv n) ((compositionEquiv n).symm
        ((compositionAsSetEquiv n).symm (permDescentIndices π)))) = _
    simp
  rw [← hmem, hcomp, mem_permDescentIndices]

/-- Complete characterization of `(runComposition π).boundaries`. -/
theorem mem_boundaries_runComposition {n : ℕ} (π : Equiv.Perm (Fin n)) (x : Fin (n + 1)) :
    x ∈ (runComposition π).boundaries ↔
      x = 0 ∨ x = Fin.last n ∨
        ∃ j ∈ permDescentIndices π, (x : ℕ) = j.1 + 1 := by
  have hbd : (runComposition π).boundaries =
      ((compositionAsSetEquiv n).symm (permDescentIndices π)).boundaries :=
    CompositionAsSet.toComposition_boundaries
      ((compositionAsSetEquiv n).symm (permDescentIndices π))
  rw [hbd]
  simp [compositionAsSetEquiv]

/-- For `1 ≤ n`, the number of runs of `π` equals `π.descentCount + 1`. -/
@[simp, grind =]
theorem length_runComposition_of_pos {n : ℕ} (hn : 1 ≤ n) (π : Equiv.Perm (Fin n)) :
    (runComposition π).length = π.descentCount + 1 := by
  have h1 := Composition.card_internalBoundaries_add_one hn (runComposition π)
  have hcomp : compositionAsSetEquiv n (runComposition π).toCompositionAsSet =
      permDescentIndices π := by
    change compositionAsSetEquiv n
      ((compositionEquiv n) ((compositionEquiv n).symm
        ((compositionAsSetEquiv n).symm (permDescentIndices π)))) = _
    simp
  rw [hcomp, card_permDescentIndices] at h1
  exact h1.symm

/-- Exact run count formula for all `n : ℕ`: `0` when `n = 0`, and `π.descentCount + 1` when
`1 ≤ n`. -/
theorem runCount_eq {n : ℕ} (π : Equiv.Perm (Fin n)) :
    runCount π = if n = 0 then 0 else π.descentCount + 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [runCount]
  · simp [runCount, hn.ne', length_runComposition_of_pos hn]

/-- The `r`-th run of `π : Equiv.Perm (Fin n)`, viewed as a map from
`Fin ((runComposition π).blocksFun r)` to `Fin n`. -/
def runSlice {n : ℕ} (π : Equiv.Perm (Fin n)) (r : Fin (runComposition π).length) :
    Fin ((runComposition π).blocksFun r) → Fin n :=
  fun j ↦ π ((runComposition π).embedding r j)

/-- Definitional evaluation of `runSlice`. -/
@[simp, grind =]
theorem runSlice_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (r : Fin (runComposition π).length) (j : Fin ((runComposition π).blocksFun r)) :
    runSlice π r j = π ((runComposition π).embedding r j) :=
  rfl

private lemma fin_strictMono_of_step {m n : ℕ} {f : Fin m → Fin n}
    (hstep : ∀ j : ℕ, (hj : j + 1 < m) → f ⟨j, Nat.lt_of_succ_lt hj⟩ < f ⟨j + 1, hj⟩) :
    StrictMono f := by
  intro a b hab
  have hdiff : ∀ d : ℕ, ∀ i : ℕ, (hi : i + d + 1 < m) →
      f ⟨i, by omega⟩ < f ⟨i + d + 1, hi⟩ := by
    intro d
    induction d with
    | zero =>
      intro i hi
      simpa using hstep i hi
    | succ d ih =>
      intro i hi
      have hi' : i + d + 1 < m := by omega
      exact (ih i hi').trans (hstep (i + d + 1) (by simpa [Nat.add_assoc] using hi))
  have hb_sub : b.1 = a.1 + (b.1 - a.1 - 1) + 1 := by
    have hlt : a.1 < b.1 := hab
    omega
  have ha_eq : (⟨a.1, by omega⟩ : Fin m) = a := Fin.ext rfl
  have hb_eq : (⟨a.1 + (b.1 - a.1 - 1) + 1, by omega⟩ : Fin m) = b := Fin.ext hb_sub.symm
  rw [← ha_eq, ← hb_eq]
  exact hdiff (b.1 - a.1 - 1) a.1 (hb_sub ▸ b.isLt)

/-- Every block of a `Composition n` has positive size. -/
theorem blocksFun_pos {n : ℕ} (c : Composition n) (r : Fin c.length) :
    0 < c.blocksFun r :=
  c.blocks_pos (List.getElem_mem r.isLt)

/-- Every run of `π` is strictly increasing. -/
theorem runSlice_strictMono {n : ℕ} (π : Equiv.Perm (Fin n))
    (r : Fin (runComposition π).length) : StrictMono (runSlice π r) := by
  refine fin_strictMono_of_step fun j hj ↦ ?_
  have h2 : (runComposition π).sizeUpTo r + (runComposition π).blocksFun r =
      (runComposition π).sizeUpTo (r.1 + 1) := (runComposition π).sizeUpTo_succ r.isLt |>.symm
  have h3 : (runComposition π).sizeUpTo (r.1 + 1) ≤ n := (runComposition π).sizeUpTo_le _
  have hj_lt : ((runComposition π).sizeUpTo r + j) + 1 < n := by omega
  let k : Fin (n - 1) := ⟨(runComposition π).sizeUpTo r + j, by omega⟩
  have hk_nmem : k ∉ permDescentIndices π := by
    intro hk_mem
    have hk_bd : (⟨k.1 + 1, by omega⟩ : Fin (n + 1)) ∈ (runComposition π).boundaries :=
      (succ_mem_boundaries_runComposition π k).mpr
        ((mem_permDescentIndices π k).mp hk_mem)
    rcases Finset.mem_map.mp hk_bd with ⟨q, _, hq_eq⟩
    have hq_val : (runComposition π).sizeUpTo q.1 = k.1 + 1 := congrArg Fin.val hq_eq
    have hlo : (runComposition π).sizeUpTo r < (runComposition π).sizeUpTo q.1 := by
      rw [hq_val]
      dsimp only [k]
      omega
    have hhi : (runComposition π).sizeUpTo q.1 < (runComposition π).sizeUpTo (r.1 + 1) := by
      rw [hq_val]
      dsimp only [k]
      omega
    have hrq : r.1 < q.1 := by
      by_contra hle
      exact not_lt_of_ge ((runComposition π).monotone_sizeUpTo (le_of_not_gt hle)) hlo
    have hqr1 : q.1 < r.1 + 1 := by
      by_contra hle
      exact not_lt_of_ge ((runComposition π).monotone_sizeUpTo (le_of_not_gt hle)) hhi
    omega
  rw [mem_permDescentIndices] at hk_nmem
  have hle : π ⟨k.1, by omega⟩ ≤ π ⟨k.1 + 1, by omega⟩ := le_of_not_gt hk_nmem
  have hne : π ⟨k.1, by omega⟩ ≠ π ⟨k.1 + 1, by omega⟩ := by
    intro heq
    have hinj := Fin.ext_iff.mp (π.injective heq)
    dsimp only at hinj
    omega
  have hlt := lt_of_le_of_ne hle hne
  dsimp only [runSlice]
  have hleft : (runComposition π).embedding r ⟨j, Nat.lt_of_succ_lt hj⟩ = ⟨k.1, by omega⟩ := by
    apply Fin.ext
    simp [Composition.coe_embedding, k]
  have hright : (runComposition π).embedding r ⟨j + 1, hj⟩ = ⟨k.1 + 1, by omega⟩ := by
    apply Fin.ext
    simp [Composition.coe_embedding, k, Nat.add_assoc]
  rw [hleft, hright]
  exact hlt

/-- Across the boundary between adjacent runs `r` and `r + 1`, the last element of run `r` is
strictly greater than the first element of run `r + 1`. -/
theorem runSlice_boundary_gt {n : ℕ} (π : Equiv.Perm (Fin n))
    (r : ℕ) (hr : r + 1 < (runComposition π).length) :
    let c := runComposition π
    let r₁ : Fin c.length := ⟨r, Nat.lt_of_succ_lt hr⟩
    let r₂ : Fin c.length := ⟨r + 1, hr⟩
    runSlice π r₂ ⟨0, blocksFun_pos c r₂⟩ <
      runSlice π r₁ ⟨c.blocksFun r₁ - 1, Nat.sub_lt (blocksFun_pos c r₁) Nat.one_pos⟩ := by
  intro c r₁ r₂
  have hr₁_pos : 0 < c.blocksFun r₁ := blocksFun_pos c r₁
  have hsum : c.sizeUpTo (r + 1) = c.sizeUpTo r + c.blocksFun r₁ :=
    c.sizeUpTo_succ r₁.isLt
  have hbd_pos : 0 < c.sizeUpTo (r + 1) := by omega
  have hbd_lt : c.sizeUpTo (r + 1) < n := by
    have hr₂_pos : 0 < c.blocksFun r₂ := blocksFun_pos c r₂
    have h2 : c.sizeUpTo (r + 2) = c.sizeUpTo (r + 1) + c.blocksFun r₂ := c.sizeUpTo_succ hr
    have h3 : c.sizeUpTo (r + 2) ≤ n := c.sizeUpTo_le _
    omega
  let j : Fin (n - 1) := ⟨c.sizeUpTo (r + 1) - 1, by omega⟩
  have hmem_bd : (⟨j.1 + 1, by omega⟩ : Fin (n + 1)) ∈ c.boundaries := by
    refine Finset.mem_map.mpr ⟨⟨r + 1, Nat.lt_succ_of_lt hr⟩, Finset.mem_univ _, ?_⟩
    apply Fin.ext
    change c.sizeUpTo (r + 1) = j.1 + 1
    dsimp [j]
    omega
  have hj_desc := (succ_mem_boundaries_runComposition π j).mp hmem_bd
  have hleft : c.embedding r₂ ⟨0, blocksFun_pos c r₂⟩ = ⟨j.1 + 1, by omega⟩ := by
    apply Fin.ext
    simp only [Composition.coe_embedding, add_zero, r₂]
    dsimp [j]
    omega
  have hright : c.embedding r₁ ⟨c.blocksFun r₁ - 1, Nat.sub_lt hr₁_pos Nat.one_pos⟩ =
      ⟨j.1, by omega⟩ := by
    apply Fin.ext
    simp only [Composition.coe_embedding]
    change c.sizeUpTo r + (c.blocksFun r₁ - 1) = j.1
    dsimp [j]
    omega
  dsimp only [runSlice]
  rw [hleft, hright]
  exact hj_desc

/-! ### Worpitzky formula, composition run counts `A(n, c)`, and Eulerian numbers -/

/-- **Worpitzky's explicit Eulerian formula** (`arXiv:2603.00693v1`, Eq. 1, L146):
for `1 ≤ n` and any commutative ring `R`,
`A(n, k) = ∑ i ∈ Finset.range (k + 1), (-1) ^ i * (n + 1).choose i * (k + 1 - i) ^ n`. -/
theorem eulerianNumber_eq_worpitzky_sum {R : Type*} [CommRing R] {n : ℕ} (hn : 1 ≤ n)
    (k : ℕ) :
    (Nat.eulerianNumber n k : R) =
      ∑ i ∈ Finset.range (k + 1),
        (-1 : R) ^ i * ((n + 1).choose i : R) * ((k + 1 - i : ℕ) : R) ^ n :=
  Nat.cast_eulerianNumber_eq_sum hn k

/-- Number `A(n, c)` of permutations `π : Equiv.Perm (Fin n)` whose maximal increasing runs have
lengths given by `c : Composition n`. -/
def compPermCount (n : ℕ) (c : Composition n) : ℕ :=
  (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ runComposition π = c).card

/-- Definitional unfolding of `compPermCount`. -/
theorem compPermCount_def (n : ℕ) (c : Composition n) :
    compPermCount n c =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ runComposition π = c).card :=
  rfl

/-- Summing `compPermCount n c` over all `k`-block compositions `c : Composition n` yields the
Eulerian number `Nat.eulerianNumber n (k - 1)` for `1 ≤ n` and `1 ≤ k`. -/
theorem sum_compPermCount_filter_length {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k) :
    ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = k), compPermCount n c =
      Nat.eulerianNumber n (k - 1) := by
  have hfib :
      ∑ c ∈ Finset.univ.filter (fun c : Composition n ↦ c.length = k),
          (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ runComposition π = c).card =
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ (runComposition π).length = k).card := by
    symm
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun π : Equiv.Perm (Fin n) ↦ runComposition π)
      (t := Finset.univ.filter (fun c : Composition n ↦ c.length = k))]
    · refine Finset.sum_congr rfl fun c hc ↦ congrArg Finset.card ?_
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc ⊢
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hc, h⟩⟩
    · intro π hπ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      exact hπ
  simp_rw [compPermCount_def]
  rw [hfib]
  have heq :
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ (runComposition π).length = k) =
        Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ π.descentCount = k - 1 := by
    ext π
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, length_runComposition_of_pos hn]
    omega
  rw [heq, Equiv.Perm.card_filter_descentCount_eq_eulerianNumber]

/-- Characterization of the refinement comparison `c ≤ runComposition π` in `Composition n`:
every block of `c` is strictly increasing under `π`. -/
theorem le_runComposition_iff {n : ℕ} (c : Composition n) (π : Equiv.Perm (Fin n)) :
    c ≤ runComposition π ↔
      ∀ r : Fin c.length, StrictMono (fun j : Fin (c.blocksFun r) ↦ π (c.embedding r j)) := by
  rw [Composition.le_iff_boundaries_subset]
  constructor
  · intro hsub r
    refine fin_strictMono_of_step fun j hj ↦ ?_
    have h2 : c.sizeUpTo r + c.blocksFun r = c.sizeUpTo (r.1 + 1) := (c.sizeUpTo_succ r.isLt).symm
    have h3 : c.sizeUpTo (r.1 + 1) ≤ n := c.sizeUpTo_le _
    have hj_lt : (c.sizeUpTo r + j) + 1 < n := by omega
    let k : Fin (n - 1) := ⟨c.sizeUpTo r + j, by omega⟩
    have hk_nmem : k ∉ permDescentIndices π := by
      intro hk_mem
      have hk_bd : (⟨k.1 + 1, by omega⟩ : Fin (n + 1)) ∈ c.boundaries :=
        hsub ((succ_mem_boundaries_runComposition π k).mpr ((mem_permDescentIndices π k).mp hk_mem))
      rcases Finset.mem_map.mp hk_bd with ⟨q, _, hq_eq⟩
      have hq_val : c.sizeUpTo q.1 = k.1 + 1 := congrArg Fin.val hq_eq
      have hlo : c.sizeUpTo r < c.sizeUpTo q.1 := by
        rw [hq_val]
        dsimp only [k]
        omega
      have hhi : c.sizeUpTo q.1 < c.sizeUpTo (r.1 + 1) := by
        rw [hq_val]
        dsimp only [k]
        omega
      have hrq : r.1 < q.1 := by
        by_contra hle
        exact not_lt_of_ge (c.monotone_sizeUpTo (le_of_not_gt hle)) hlo
      have hqr1 : q.1 < r.1 + 1 := by
        by_contra hle
        exact not_lt_of_ge (c.monotone_sizeUpTo (le_of_not_gt hle)) hhi
      omega
    rw [mem_permDescentIndices] at hk_nmem
    have hle : π ⟨k.1, by omega⟩ ≤ π ⟨k.1 + 1, by omega⟩ := le_of_not_gt hk_nmem
    have hne : π ⟨k.1, by omega⟩ ≠ π ⟨k.1 + 1, by omega⟩ := fun heq ↦ by
      have hinj := Fin.ext_iff.mp (π.injective heq)
      dsimp only at hinj
      omega
    have hlt := lt_of_le_of_ne hle hne
    have hleft : c.embedding r ⟨j, Nat.lt_of_succ_lt hj⟩ = ⟨k.1, by omega⟩ := by
      apply Fin.ext; simp [Composition.coe_embedding, k]
    have hright : c.embedding r ⟨j + 1, hj⟩ = ⟨k.1 + 1, by omega⟩ := by
      apply Fin.ext; simp [Composition.coe_embedding, k, Nat.add_assoc]
    change π (c.embedding r ⟨j, Nat.lt_of_succ_lt hj⟩) < π (c.embedding r ⟨j + 1, hj⟩)
    rw [hleft, hright]
    exact hlt
  · intro hstrict x hx
    rw [mem_boundaries_runComposition] at hx
    rcases hx with rfl | rfl | ⟨j, hj_mem, hxj⟩
    · exact c.zero_mem_boundaries
    · exact c.last_mem_boundaries
    · have hj_lt : j.1 < n := by omega
      let i0 : Fin n := ⟨j.1, hj_lt⟩
      let r := c.index i0
      let j0 := c.invEmbedding i0
      have hj0_eq : c.embedding r j0 = i0 := c.embedding_comp_inv i0
      have hj0_val : c.sizeUpTo r + j0.1 = j.1 := by
        have := congrArg Fin.val hj0_eq
        simpa [Composition.coe_embedding, i0] using this
      by_cases hlast : j0.1 + 1 = c.blocksFun r
      · have hbd_val : (x : ℕ) = c.sizeUpTo (r.1 + 1) := by
          have h2 : c.sizeUpTo r + c.blocksFun r = c.sizeUpTo (r.1 + 1) :=
            (c.sizeUpTo_succ r.isLt).symm
          omega
        refine Finset.mem_map.mpr ⟨⟨r.1 + 1, Nat.succ_lt_succ r.isLt⟩, Finset.mem_univ _, ?_⟩
        apply Fin.ext
        exact hbd_val.symm
      · exfalso
        have hj0_succ_lt : j0.1 + 1 < c.blocksFun r := Nat.lt_of_le_of_ne j0.isLt hlast
        have hlt : π (c.embedding r j0) < π (c.embedding r ⟨j0.1 + 1, hj0_succ_lt⟩) :=
          hstrict r (a := j0) (b := ⟨j0.1 + 1, hj0_succ_lt⟩)
            (Fin.lt_def.mpr (Nat.lt_succ_self j0.1))
        have hleft : c.embedding r j0 = ⟨j.1, by omega⟩ := hj0_eq
        have hright : c.embedding r ⟨j0.1 + 1, hj0_succ_lt⟩ = ⟨j.1 + 1, by omega⟩ := by
          apply Fin.ext
          simp only [Composition.coe_embedding]
          omega
        rw [hleft, hright] at hlt
        exact not_lt_of_gt ((mem_permDescentIndices π j).mp hj_mem) hlt

/-- Blockwise permutation on `Fin n` induced by permutations `τ r` within each block of `c`. -/
def blockPerm {n : ℕ} (c : Composition n)
    (τ : ∀ r : Fin c.length, Equiv.Perm (Fin (c.blocksFun r))) : Equiv.Perm (Fin n) :=
  c.blocksFinEquiv.symm.trans ((Equiv.sigmaCongrRight τ).trans c.blocksFinEquiv)

private lemma blockPerm_embedding {n : ℕ} (c : Composition n)
    (τ : ∀ r : Fin c.length, Equiv.Perm (Fin (c.blocksFun r)))
    (r : Fin c.length) (j : Fin (c.blocksFun r)) :
    blockPerm c τ (c.embedding r j) = c.embedding r (τ r j) := by
  have hsymm : c.blocksFinEquiv.symm (c.embedding r j) = ⟨r, j⟩ := by
    apply c.blocksFinEquiv.injective
    simp [Composition.blocksFinEquiv]
  simp only [blockPerm, Equiv.trans_apply, hsymm, Equiv.sigmaCongrRight_apply]
  rfl

private lemma blockPerm_symm {n : ℕ} (c : Composition n)
    (τ : ∀ r : Fin c.length, Equiv.Perm (Fin (c.blocksFun r))) :
    (blockPerm c τ).symm = blockPerm c (fun r ↦ (τ r).symm) := by
  ext x : 1
  apply (blockPerm c τ).injective
  rw [Equiv.apply_symm_apply]
  obtain ⟨⟨r, j⟩, rfl⟩ := c.blocksFinEquiv.surjective x
  have h_emb : c.blocksFinEquiv ⟨r, j⟩ = c.embedding r j := rfl
  rw [h_emb, blockPerm_embedding, blockPerm_embedding, Equiv.apply_symm_apply]

/-- Block-sorting bijection: every permutation `σ : Equiv.Perm (Fin n)` factors uniquely as
`((blockPerm c τ).symm).trans π` where `c ≤ runComposition π` (strictly increasing on each block
of `c`) and `τ r : Equiv.Perm (Fin (c.blocksFun r))` permutes within block `r`. -/
noncomputable def permSplitEquivOfComposition {n : ℕ} (c : Composition n) :
    {π : Equiv.Perm (Fin n) // c ≤ runComposition π} ×
      (∀ r : Fin c.length, Equiv.Perm (Fin (c.blocksFun r))) ≃ Equiv.Perm (Fin n) where
  toFun p := (blockPerm c p.2).symm.trans p.1.1
  invFun σ :=
    let τ : ∀ r : Fin c.length, Equiv.Perm (Fin (c.blocksFun r)) :=
      fun r ↦ Tuple.sort fun j : Fin (c.blocksFun r) ↦ σ (c.embedding r j)
    ⟨⟨(blockPerm c τ).trans σ, (le_runComposition_iff c _).mpr fun r ↦ by
      have hmono : Monotone fun j : Fin (c.blocksFun r) ↦ σ (c.embedding r (τ r j)) :=
        Tuple.monotone_sort fun j : Fin (c.blocksFun r) ↦ σ (c.embedding r j)
      have hinj : Function.Injective fun j : Fin (c.blocksFun r) ↦
          ((blockPerm c τ).trans σ) (c.embedding r j) :=
        fun j₁ j₂ h ↦ (τ r).injective ((c.embedding r).injective
          (by simpa [Equiv.trans_apply, blockPerm_embedding] using σ.injective h))
      have hmono' : Monotone fun j : Fin (c.blocksFun r) ↦
          ((blockPerm c τ).trans σ) (c.embedding r j) := by
        intro j₁ j₂ hle
        simpa [Equiv.trans_apply, blockPerm_embedding] using hmono hle
      exact hmono'.strictMono_of_injective hinj⟩, τ⟩
  left_inv p := by
    rcases p with ⟨⟨π, hπ⟩, τ₀⟩
    dsimp only
    have hstrict := (le_runComposition_iff c π).mp hπ
    have hτ : (fun r ↦ Tuple.sort fun j : Fin (c.blocksFun r) ↦
        ((blockPerm c τ₀).symm.trans π) (c.embedding r j)) = τ₀ := by
      ext1 r
      set f : Fin (c.blocksFun r) → Fin n :=
        fun j ↦ ((blockPerm c τ₀).symm.trans π) (c.embedding r j)
      have hf_inj : Function.Injective f := by
        intro j₁ j₂ heq
        exact (τ₀ r).symm.injective ((c.embedding r).injective
          (by simpa [f, Equiv.trans_apply, blockPerm_symm, blockPerm_embedding] using
            π.injective heq))
      have hcomp_mono : Monotone (f ∘ τ₀ r) := by
        intro j₁ j₂ hle
        have heq : ∀ j, f (τ₀ r j) = π (c.embedding r j) := by
          intro j
          simp [f, Equiv.trans_apply, blockPerm_symm, blockPerm_embedding]
        rw [Function.comp_apply, Function.comp_apply, heq j₁, heq j₂]
        exact (hstrict r).monotone hle
      have huniq := Tuple.unique_monotone (Tuple.monotone_sort f) hcomp_mono
      ext j : 1
      exact hf_inj (congrFun huniq j)
    refine Prod.ext (Subtype.ext ?_) hτ
    ext x : 1
    dsimp only
    rw [hτ]
    simp [Equiv.trans_apply]
  right_inv σ := by
    ext x : 1
    simp [Equiv.trans_apply]

/-- Exact multinomial product identity: the number of permutations `π : Equiv.Perm (Fin n)` with
`c ≤ runComposition π` times `∏ r : Fin c.length, (c.blocksFun r)!` equals `n!`. -/
theorem card_filter_le_runComposition_mul_prod_factorial {n : ℕ} (c : Composition n) :
    (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ c ≤ runComposition π).card *
      ∏ r : Fin c.length, (c.blocksFun r).factorial = n.factorial := by
  have h1 : Fintype.card {π : Equiv.Perm (Fin n) // c ≤ runComposition π} =
      (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ c ≤ runComposition π).card :=
    Fintype.card_subtype _
  have h2 : Fintype.card (∀ r : Fin c.length, Equiv.Perm (Fin (c.blocksFun r))) =
      ∏ r : Fin c.length, (c.blocksFun r).factorial := by
    rw [Fintype.card_pi]
    refine Finset.prod_congr rfl fun r _ ↦ ?_
    rw [Fintype.card_perm, Fintype.card_fin]
  have h3 : Fintype.card (Equiv.Perm (Fin n)) = n.factorial := by
    rw [Fintype.card_perm, Fintype.card_fin]
  rw [← h1, ← h2, ← Fintype.card_prod, Fintype.card_congr (permSplitEquivOfComposition c), h3]

/-- Coarsening sum formula for `compPermCount`: summing `compPermCount n c'` over all
compositions `c' ≥ c` equals `n! / ∏ r, (c.blocksFun r)!`. -/
theorem sum_compPermCount_ge {n : ℕ} (c : Composition n) :
    ∑ c' ∈ Finset.univ.filter (fun c' : Composition n ↦ c ≤ c'), compPermCount n c' =
      n.factorial / ∏ r : Fin c.length, (c.blocksFun r).factorial := by
  have hfib :
      ∑ c' ∈ Finset.univ.filter (fun c' : Composition n ↦ c ≤ c'), compPermCount n c' =
        (Finset.univ.filter fun π : Equiv.Perm (Fin n) ↦ c ≤ runComposition π).card := by
    simp_rw [compPermCount_def]
    symm
    rw [Finset.card_eq_sum_card_fiberwise
      (f := fun π : Equiv.Perm (Fin n) ↦ runComposition π)
      (t := Finset.univ.filter (fun c' : Composition n ↦ c ≤ c'))]
    · refine Finset.sum_congr rfl fun c' hc' ↦ congrArg Finset.card ?_
      ext π
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hc' ⊢
      exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hc', h⟩⟩
    · intro π hπ
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hπ ⊢
      exact hπ
  rw [hfib]
  have hpos : 0 < ∏ r : Fin c.length, (c.blocksFun r).factorial :=
    Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr fun r _ ↦ (Nat.factorial_pos _).ne')
  exact Nat.eq_div_of_mul_eq_left hpos.ne'
    (card_filter_le_runComposition_mul_prod_factorial c)

/-- Recursive coarsening identity for `compPermCount`: `A(n, c)` plus the sum of `A(n, c')` over
all strictly coarser compositions `c' > c` equals `n! / ∏ r, (c.blocksFun r)!`. -/
theorem compPermCount_add_sum_gt {n : ℕ} (c : Composition n) :
    compPermCount n c +
        ∑ c' ∈ (Finset.univ.filter (fun c' : Composition n ↦ c ≤ c')).erase c,
          compPermCount n c' =
      n.factorial / ∏ r : Fin c.length, (c.blocksFun r).factorial := by
  have hc_mem : c ∈ Finset.univ.filter (fun c' : Composition n ↦ c ≤ c') :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ c, le_rfl⟩
  rw [← sum_compPermCount_ge c, Finset.add_sum_erase _ _ hc_mem]

/-! ### Section 1 and Section 3 witnesses -/

/-- Section 1 (`arXiv:2603.00693v1`, L140): the permutation `π = 371246598`
(0-indexed `![2, 6, 0, 1, 3, 5, 4, 8, 7]`) has `3` descents and run composition `[2, 4, 2, 1]`. -/
theorem permRuns_witness_371246598 :
    let π : Equiv.Perm (Fin 9) :=
      Equiv.ofBijective (![2, 6, 0, 1, 3, 5, 4, 8, 7] : Fin 9 → Fin 9) (by decide)
    π.descentCount = 3 ∧ runCount π = 4 ∧ (runComposition π).blocks = [2, 4, 2, 1] := by
  intro π
  have hdesc : permDescentIndices π = {⟨1, by decide⟩, ⟨5, by decide⟩, ⟨7, by decide⟩} := by
    ext j
    fin_cases j <;> decide
  have hcard : π.descentCount = 3 := by
    rw [← card_permDescentIndices, hdesc]
    decide
  have hrc : runCount π = 4 := by
    rw [runCount_eq]
    simp [hcard]
  have hbd : (runComposition π).blocks = [2, 4, 2, 1] := by
    have hcomp : runComposition π =
        ⟨[2, 4, 2, 1], by decide, by decide⟩ := by
      apply Composition.boundaries_injective 9
      ext x
      rw [mem_boundaries_runComposition, hdesc]
      fin_cases x <;> decide
    rw [hcomp]
  exact ⟨hcard, hrc, hbd⟩

private lemma filter_le_erase_eq_singleton_len1 {n : ℕ} (hn : 0 < n) (c : Composition n)
    (hlen : c.length = 2) :
    let ctop : Composition n := ⟨[n], by simp [hn], by simp⟩
    (Finset.univ.filter (fun c' : Composition n ↦ c ≤ c')).erase c = {ctop} := by
  intro ctop
  have hlt_top : c < ctop := by
    refine lt_of_le_of_ne (Composition.le_iff_boundaries_subset.mpr fun x hx ↦ ?_) fun h ↦ ?_
    · have hbd : ctop.boundaries = {0, Fin.last n} :=
        Composition.boundaries_single hn
      rw [hbd] at hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact c.zero_mem_boundaries
      · rw [Finset.mem_singleton.mp hx]
        exact c.last_mem_boundaries
    · have h1 := congrArg Composition.length h
      have hctop_len : ctop.length = 1 := rfl
      omega
  ext c'
  simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨hne, hle⟩
    apply Composition.boundaries_injective n
    have hlt : c < c' := lt_of_le_of_ne hle hne.symm
    have hsub_len : c'.length < c.length := Composition.length_strictAnti hlt
    have hc'_pos : 0 < c'.length := c'.length_pos_of_pos hn
    have hc'_len : c'.length = 1 := by omega
    have hcard := c'.card_boundaries_eq_succ_length
    rw [hc'_len] at hcard
    have h0 : (0 : Fin (n + 1)) ∈ c'.boundaries := c'.zero_mem_boundaries
    have hn_bd : Fin.last n ∈ c'.boundaries := c'.last_mem_boundaries
    have hsub_top : ({0, Fin.last n} : Finset (Fin (n + 1))) ⊆ c'.boundaries := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact h0
      · rw [Finset.mem_singleton.mp hx]; exact hn_bd
    have hne0last : (0 : Fin (n + 1)) ≠ Fin.last n := by
      intro h
      have hval := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_last] at hval
      omega
    have hcard2 : ({0, Fin.last n} : Finset (Fin (n + 1))).card = 2 :=
      Finset.card_pair hne0last
    have heq_bd : c'.boundaries = {0, Fin.last n} :=
      (Finset.eq_of_subset_of_card_le hsub_top (by omega)).symm
    rw [heq_bd]
    exact (Composition.boundaries_single hn).symm
  · rintro rfl
    exact ⟨hlt_top.ne', hlt_top.le⟩

/-- Section 3 example (`arXiv:2603.00693v1`, L1054–L1060): exact `A(3, c)` values for all
compositions of `3`, namely `A(3, (3)) = 1`, `A(3, (2, 1)) = 2`, `A(3, (1, 2)) = 2`, and
`A(3, (1, 1, 1)) = 1`. -/
theorem compPermCount_fin3_witness :
    compPermCount 3 ⟨[3], by decide, by decide⟩ = 1 ∧
      compPermCount 3 ⟨[2, 1], by decide, by decide⟩ = 2 ∧
      compPermCount 3 ⟨[1, 2], by decide, by decide⟩ = 2 ∧
      compPermCount 3 ⟨[1, 1, 1], by decide, by decide⟩ = 1 := by
  let c3 : Composition 3 := ⟨[3], by decide, by decide⟩
  let c21 : Composition 3 := ⟨[2, 1], by decide, by decide⟩
  let c12 : Composition 3 := ⟨[1, 2], by decide, by decide⟩
  let c111 : Composition 3 := ⟨[1, 1, 1], by decide, by decide⟩
  have hc3_gt : (Finset.univ.filter (fun c' : Composition 3 ↦ c3 ≤ c')).erase c3 = ∅ := by
    ext c'
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.notMem_empty, iff_false]
    rintro ⟨hne, hle⟩
    have hlt := Composition.length_strictAnti (lt_of_le_of_ne hle hne.symm)
    have hc3_len : c3.length = 1 := rfl
    have hc'_pos : 0 < c'.length := c'.length_pos_of_pos (by decide)
    omega
  have hc3 : compPermCount 3 c3 = 1 := by
    have h := compPermCount_add_sum_gt c3
    rw [hc3_gt, Finset.sum_empty, add_zero] at h
    have hprod : ∏ r : Fin c3.length, (c3.blocksFun r).factorial = 6 := by
      change ∏ r : Fin 1, (c3.blocksFun r).factorial = 6
      rw [Fin.prod_univ_one]
      rfl
    rw [h, hprod]
    decide
  have hc21 : compPermCount 3 c21 = 2 := by
    have h := compPermCount_add_sum_gt c21
    have hgt : (Finset.univ.filter (fun c' : Composition 3 ↦ c21 ≤ c')).erase c21 = {c3} :=
      filter_le_erase_eq_singleton_len1 (by decide) c21 rfl
    rw [hgt, Finset.sum_singleton, hc3] at h
    have hrhs : (Nat.factorial 3) / ∏ r : Fin c21.length, (c21.blocksFun r).factorial = 3 := by
      have hprod : ∏ r : Fin 2, (c21.blocksFun r).factorial = 2 := by
        rw [Fin.prod_univ_two]
        rfl
      change Nat.factorial 3 / ∏ r : Fin 2, (c21.blocksFun r).factorial = 3
      rw [hprod]
      decide
    omega
  have hc12 : compPermCount 3 c12 = 2 := by
    have h := compPermCount_add_sum_gt c12
    have hgt : (Finset.univ.filter (fun c' : Composition 3 ↦ c12 ≤ c')).erase c12 = {c3} :=
      filter_le_erase_eq_singleton_len1 (by decide) c12 rfl
    rw [hgt, Finset.sum_singleton, hc3] at h
    have hrhs : (Nat.factorial 3) / ∏ r : Fin c12.length, (c12.blocksFun r).factorial = 3 := by
      have hprod : ∏ r : Fin 2, (c12.blocksFun r).factorial = 2 := by
        rw [Fin.prod_univ_two]
        rfl
      change Nat.factorial 3 / ∏ r : Fin 2, (c12.blocksFun r).factorial = 3
      rw [hprod]
      decide
    omega
  have hc111 : compPermCount 3 c111 = 1 := by
    have hsum := sum_compPermCount_filter_length (n := 3) (k := 3) (by decide) (by decide)
    have hfilt : Finset.univ.filter (fun c : Composition 3 ↦ c.length = 3) = {c111} := by
      ext c
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hlen
        have hcard : c.boundaries.card = 4 := by
          rw [c.card_boundaries_eq_succ_length, hlen]
        have hbd : c.boundaries = Finset.univ :=
          Finset.eq_univ_of_card c.boundaries (by simpa using hcard)
        apply Composition.boundaries_injective 3
        rw [hbd]
        have hones : (Composition.ones 3).boundaries = Finset.univ := Composition.boundaries_ones 3
        have hc111_ones : c111 = Composition.ones 3 := by
          apply Composition.boundaries_injective 3
          rw [hones]
          ext x
          fin_cases x <;> decide
        rw [hc111_ones, hones]
      · rintro rfl; rfl
    rw [hfilt, Finset.sum_singleton] at hsum
    have heul : Nat.eulerianNumber 3 (3 - 1) = 1 := Nat.eulerianNumber_pred (by omega)
    exact hsum.trans heul
  exact ⟨hc3, hc21, hc12, hc111⟩

end Papers.arxiv_2603_00693
