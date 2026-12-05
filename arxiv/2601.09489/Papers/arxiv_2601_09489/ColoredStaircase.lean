module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peyman Afshani, Rezaul Chowdhury, Inge Li
   Gørtz, Mayank Goswami, Francesco Silvestri, Mariafiore Tognon, "How many users have been here
   for a long time? Efficient solutions for counting long aggregated visits", arXiv:2601.09489,
   https://arxiv.org/abs/2601.09489. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_09489.WaveletTree
public import Papers.arxiv_2601_09489.FusionPredTree
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Staircase Reduction & Per-Strip 2D Colored Dominance Counting

This module establishes the core colored-to-uncolored reduction and per-strip cell-probe scheme
needed for the optimal `O(N)`-space, `O(log_w(ans + 2))`-probe 2D Colored Dominance Counting data
structure (Section 4.4.2, `main.tex:903-920`):

1. **Colored 2D dominance count (`coloredDomCount`, `coloredDomRankCount`)**:
   number of distinct colors `c` having a point `(x, y, c)` dominated by a query `(qx, qy)`
   (with monotonicity and `+1` x-step Lipschitz lemmas).
2. **Staircase `+1 / -1` reduction (`staircasePlusY`, `staircaseMinusY`,
   `staircase_reduction_exact`)**: reduces colored 2D dominance counting on `m` distinct-`x`
   points `(i, ys i, cs i)` to the exact difference of two uncolored 2D dominance counts on
   `≤ m` points each (`+1` Pareto-minimal points minus `-1` staircase corners).
3. **Per-strip cell-probe scheme (`stripColoredDom_scheme`, `stripColoredDom_exists`)**:
   produces a SINGLE instance-independent query function `qStrip` operating directly in any
   ambient memory `totMem : Mem S_tot w` using packed `y`-rank representative pointers
   (`packedNatArray_scheme`), indirect predecessor search (`fusionPredTree_scheme` when
   `useFusion = true` or `binaryPredTree_scheme` when `useFusion = false`), and two `B`-ary
   wavelet trees (`waveletDom2D_scheme`).

All proofs use standard Lean axioms only.
-/

public section

namespace Papers.arxiv_2601_09489

open Finset Cslib.CellProbe Cslib.DataStructure.FusionTree
open scoped BigOperators

/-! ### 1. Colored 2D Dominance Counting Definitions & Monotonicity -/

/-- Exact 2D colored dominance count (`main.tex:904-911`): number of distinct colors `c : Fin n`
present in `S` at some point `(x, y, c)` dominated by `q = (qx, qy)` (`x ≤ qx ∧ y ≤ qy`). -/
def coloredDomCount {U n : ℕ} (S : Finset (Fin U × Fin U × Fin n)) (q : Fin U × Fin U) : ℕ :=
  (univ.filter fun c : Fin n => ∃ p ∈ S, p.1 ≤ q.1 ∧ p.2.1 ≤ q.2 ∧ p.2.2 = c).card

/-- Distinct-`x` rank-space colored dominance count: for `m` points with strictly increasing
`x`-ranks `0, 1, …, m - 1`, `y`-values `ys : Fin m → ℕ`, and colors `cs : Fin m → Fin n`,
returns the number of distinct colors appearing at some `i < rx` with `ys i ≤ qy`. -/
def coloredDomRankCount {m n : ℕ} (ys : Fin m → ℕ) (cs : Fin m → Fin n) (rx qy : ℕ) : ℕ :=
  (univ.filter fun c : Fin n => ∃ i : Fin m, i.val < rx ∧ ys i ≤ qy ∧ cs i = c).card

/-- `coloredDomRankCount` at `rx = 0` is `0`. -/
theorem coloredDomRankCount_zero_x {m n : ℕ} (ys : Fin m → ℕ) (cs : Fin m → Fin n) (qy : ℕ) :
    coloredDomRankCount ys cs 0 qy = 0 := by
  unfold coloredDomRankCount
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro c hc
  rcases (mem_filter.mp hc).2 with ⟨i, hi, _⟩
  omega

/-- Monotonicity of `coloredDomRankCount` in both coordinates `(rx, qy)`. -/
theorem coloredDomRankCount_mono {m n : ℕ} (ys : Fin m → ℕ) (cs : Fin m → Fin n)
    {rx₁ rx₂ qy₁ qy₂ : ℕ} (hx : rx₁ ≤ rx₂) (hy : qy₁ ≤ qy₂) :
    coloredDomRankCount ys cs rx₁ qy₁ ≤ coloredDomRankCount ys cs rx₂ qy₂ := by
  unfold coloredDomRankCount
  refine card_le_card fun c hc => ?_
  rcases (mem_filter.mp hc).2 with ⟨i, hi, hyi, hci⟩
  exact mem_filter.mpr ⟨mem_univ c, i, lt_of_lt_of_le hi hx, hyi.trans hy, hci⟩

/-- Incrementing `rx` by `1` increases `coloredDomRankCount` by at most `1` (at most the single
new color `cs rx` can enter the dominated region). -/
theorem coloredDomRankCount_step_x {m n : ℕ} (ys : Fin m → ℕ) (cs : Fin m → Fin n)
    (rx qy : ℕ) :
    coloredDomRankCount ys cs (rx + 1) qy ≤ coloredDomRankCount ys cs rx qy + 1 := by
  unfold coloredDomRankCount
  by_cases hrx : rx < m
  · let A := univ.filter fun c : Fin n => ∃ i : Fin m, i.val < rx ∧ ys i ≤ qy ∧ cs i = c
    let B := univ.filter fun c : Fin n => ∃ i : Fin m, i.val < rx + 1 ∧ ys i ≤ qy ∧ cs i = c
    have hsub : B ⊆ insert (cs ⟨rx, hrx⟩) A := by
      intro c hc
      rcases (mem_filter.mp hc).2 with ⟨i, hi, hy, hci⟩
      by_cases hlt : i.val < rx
      · exact mem_insert_of_mem (mem_filter.mpr ⟨mem_univ c, i, hlt, hy, hci⟩)
      · have heq : i = ⟨rx, hrx⟩ := Fin.ext (by dsimp only; omega)
        subst heq
        exact mem_insert.mpr (Or.inl hci.symm)
    exact (card_le_card hsub).trans (card_insert_le _ _)
  · have heq : (univ.filter fun c : Fin n => ∃ i : Fin m, i.val < rx + 1 ∧ ys i ≤ qy ∧ cs i = c) =
        univ.filter fun c : Fin n => ∃ i : Fin m, i.val < rx ∧ ys i ≤ qy ∧ cs i = c := by
      ext c
      simp only [mem_filter, mem_univ, true_and]
      constructor <;> rintro ⟨i, hi, hy, hci⟩
      · exact ⟨i, by have := i.isLt; omega, hy, hci⟩
      · exact ⟨i, by omega, hy, hci⟩
    rw [heq]
    omega

/-- Incrementing `rx` by `k` increases `coloredDomRankCount` by at most `k`. -/
theorem coloredDomRankCount_add_x_le {m n : ℕ} (ys : Fin m → ℕ) (cs : Fin m → Fin n)
    (rx k qy : ℕ) :
    coloredDomRankCount ys cs (rx + k) qy ≤ coloredDomRankCount ys cs rx qy + k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h1 := coloredDomRankCount_step_x ys cs (rx + k) qy
    have h2 : rx + (k + 1) = (rx + k) + 1 := by omega
    rw [h2]
    omega

/-- `coloredDomRankCount ys cs rx qy ≤ rx`. -/
theorem coloredDomRankCount_le_x {m n : ℕ} (ys : Fin m → ℕ) (cs : Fin m → Fin n)
    (rx qy : ℕ) :
    coloredDomRankCount ys cs rx qy ≤ rx := by
  have h := coloredDomRankCount_add_x_le ys cs 0 rx qy
  simpa [coloredDomRankCount_zero_x] using h

/-- `coloredDomRankCount ys cs rx qy` never exceeds the number of points `m`. -/
theorem coloredDomRankCount_le_points {m n : ℕ} (ys : Fin m → ℕ) (cs : Fin m → Fin n)
    (rx qy : ℕ) :
    coloredDomRankCount ys cs rx qy ≤ m := by
  unfold coloredDomRankCount
  have hsub : (univ.filter fun c : Fin n =>
        ∃ i : Fin m, i.val < rx ∧ ys i ≤ qy ∧ cs i = c) ⊆ univ.image cs := by
    intro c hc
    rcases (mem_filter.mp hc).2 with ⟨i, _, _, rfl⟩
    exact mem_image.mpr ⟨i, mem_univ i, rfl⟩
  exact (card_le_card hsub).trans (card_image_le.trans_eq (Fintype.card_fin m))

/-- `coloredDomRankCount` vanishes when every point has `y`-coordinate strictly above `qy`. -/
theorem coloredDomRankCount_eq_zero_of_all_gt {m n : ℕ} (ys : Fin m → ℕ) (cs : Fin m → Fin n)
    {rx qy : ℕ} (hgt : ∀ i : Fin m, qy < ys i) :
    coloredDomRankCount ys cs rx qy = 0 := by
  unfold coloredDomRankCount
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro c hc
  rcases (mem_filter.mp hc).2 with ⟨i, _, hyi, _⟩
  have := hgt i
  omega

/-- Congruence for `coloredDomRankCount` from pointwise color-membership equivalence. -/
theorem coloredDomRankCount_eq_of_iff {m₁ m₂ n : ℕ}
    (ys₁ : Fin m₁ → ℕ) (cs₁ : Fin m₁ → Fin n) (rx₁ qy₁ : ℕ)
    (ys₂ : Fin m₂ → ℕ) (cs₂ : Fin m₂ → Fin n) (rx₂ qy₂ : ℕ)
    (hiff : ∀ c : Fin n,
      (∃ i : Fin m₁, i.val < rx₁ ∧ ys₁ i ≤ qy₁ ∧ cs₁ i = c) ↔
      (∃ j : Fin m₂, j.val < rx₂ ∧ ys₂ j ≤ qy₂ ∧ cs₂ j = c)) :
    coloredDomRankCount ys₁ cs₁ rx₁ qy₁ = coloredDomRankCount ys₂ cs₂ rx₂ qy₂ := by
  unfold coloredDomRankCount
  congr 1; ext c; simp only [mem_filter, mem_univ, true_and]; exact hiff c

/-- Equivalence between `coloredDomRankCount` and the cardinality of a filtered color set. -/
theorem coloredDomRankCount_eq_card_filter {m n : ℕ} (ys : Fin m → ℕ) (cs : Fin m → Fin n)
    (rx qy : ℕ) (P : Fin n → Prop) [DecidablePred P]
    (hiff : ∀ c : Fin n, P c ↔ ∃ i : Fin m, i.val < rx ∧ ys i ≤ qy ∧ cs i = c) :
    (univ.filter P).card = coloredDomRankCount ys cs rx qy := by
  unfold coloredDomRankCount
  congr 1; ext c; simp only [mem_filter, mem_univ, true_and]; exact hiff c

/-- `coloredDomCount` of the empty point set is `0`. -/
theorem coloredDomCount_empty {U n : ℕ} (q : Fin U × Fin U) :
    coloredDomCount (∅ : Finset (Fin U × Fin U × Fin n)) q = 0 := by
  unfold coloredDomCount
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro c hc
  rcases (mem_filter.mp hc).2 with ⟨p, hp, _⟩
  exact Finset.notMem_empty p hp

/-- `coloredDomCount` vanishes when there are `0` colors. -/
theorem coloredDomCount_zero_colors {U : ℕ} (S : Finset (Fin U × Fin U × Fin 0))
    (q : Fin U × Fin U) :
    coloredDomCount S q = 0 := by
  unfold coloredDomCount
  rw [card_eq_zero, eq_empty_iff_forall_notMem]
  intro c
  exact Fin.elim0 c

/-- Equivalence between `coloredDomCount` and a filtered color set cardinality. -/
theorem coloredDomCount_eq_card_filter {U n : ℕ} (S : Finset (Fin U × Fin U × Fin n))
    (q : Fin U × Fin U) (P : Fin n → Prop) [DecidablePred P]
    (hiff : ∀ c : Fin n, P c ↔ ∃ p ∈ S, p.1 ≤ q.1 ∧ p.2.1 ≤ q.2 ∧ p.2.2 = c) :
    (univ.filter P).card = coloredDomCount S q := by
  unfold coloredDomCount
  congr 1; ext c; simp only [mem_filter, mem_univ, true_and]; exact hiff c

/-- Equivalence between `coloredDomCount` and `coloredDomRankCount` via color-membership iff. -/
theorem coloredDomCount_eq_rankCount_of_iff {U m n : ℕ} (S : Finset (Fin U × Fin U × Fin n))
    (q : Fin U × Fin U) (ys : Fin m → ℕ) (cs : Fin m → Fin n) (rx qy : ℕ)
    (hiff : ∀ c : Fin n,
      (∃ p ∈ S, p.1 ≤ q.1 ∧ p.2.1 ≤ q.2 ∧ p.2.2 = c) ↔
      (∃ i : Fin m, i.val < rx ∧ ys i ≤ qy ∧ cs i = c)) :
    coloredDomCount S q = coloredDomRankCount ys cs rx qy := by
  unfold coloredDomCount coloredDomRankCount
  congr 1; ext c; simp only [mem_filter, mem_univ, true_and]; exact hiff c

/-! ### 2. Staircase `+1 / -1` Reduction for Distinct-`x` Colored Dominance -/

/-- A point `i : Fin m` is Pareto-minimal for its color `cs i` iff every earlier point `j < i` of
the same color has strictly larger `y`-coordinate (`ys i < ys j`). -/
def isParetoMin {m n : ℕ} (ys : Fin m → ℕ) (cs : Fin m → Fin n) (i : Fin m) : Prop :=
  ∀ j : Fin m, cs j = cs i → j < i → ys i < ys j

instance {m n : ℕ} (ys : Fin m → ℕ) (cs : Fin m → Fin n) (i : Fin m) :
    Decidable (isParetoMin ys cs i) :=
  inferInstanceAs (Decidable (∀ j : Fin m, cs j = cs i → j < i → ys i < ys j))

/-- The `+1` staircase `y`-value at `x = i`: `some (ys i)` if `i` is Pareto-minimal, else `none`. -/
def staircasePlusY {m n : ℕ} (ys : Fin m → ℕ) (cs : Fin m → Fin n) (i : Fin m) : Option ℕ :=
  if isParetoMin ys cs i then some (ys i) else none

/-- The `-1` staircase `y`-value at `x = i`: when `i` is Pareto-minimal and has a previous
Pareto-minimal point `j < i` of the same color, `some (ys j_prev)` for the largest such `j_prev`;
otherwise `none`. -/
def staircaseMinusY {m n : ℕ} (ys : Fin m → ℕ) (cs : Fin m → Fin n) (i : Fin m) : Option ℕ :=
  let prevs := univ.filter fun j : Fin m => j < i ∧ cs j = cs i ∧ isParetoMin ys cs j
  if h : isParetoMin ys cs i ∧ prevs.Nonempty then
    some (ys (prevs.max' h.2))
  else none

/-- Every `some y` returned by `staircasePlusY` belongs to `univ.image ys`. -/
theorem staircasePlusY_mem_image {m n : ℕ} (ys : Fin m → ℕ) (cs : Fin m → Fin n)
    {i : Fin m} {y : ℕ} (hy : staircasePlusY ys cs i = some y) :
    y ∈ univ.image ys := by
  unfold staircasePlusY at hy
  split_ifs at hy
  simp only [Option.some.injEq] at hy
  exact mem_image.mpr ⟨i, mem_univ i, hy⟩

/-- Every `some y` returned by `staircaseMinusY` belongs to `univ.image ys`. -/
theorem staircaseMinusY_mem_image {m n : ℕ} (ys : Fin m → ℕ) (cs : Fin m → Fin n)
    {i : Fin m} {y : ℕ} (hy : staircaseMinusY ys cs i = some y) :
    y ∈ univ.image ys := by
  unfold staircaseMinusY at hy
  dsimp only at hy
  split_ifs at hy
  simp only [Option.some.injEq] at hy
  exact mem_image.mpr ⟨_, mem_univ _, hy⟩

/-- **Exact Staircase `+1 / -1` Reduction**:
for every `rx ≤ m` and `qy : ℕ`, the count of dominated `-1` points is at most the count of
dominated `+1` points, and their difference equals `coloredDomRankCount ys cs rx qy`! -/
theorem staircase_reduction_exact {m n : ℕ} (ys : Fin m → ℕ) (cs : Fin m → Fin n) (rx qy : ℕ) :
    let plusCnt := (univ.filter fun i : Fin m =>
      i.val < rx ∧ ∃ y, staircasePlusY ys cs i = some y ∧ y ≤ qy).card
    let minusCnt := (univ.filter fun i : Fin m =>
      i.val < rx ∧ ∃ y, staircaseMinusY ys cs i = some y ∧ y ≤ qy).card
    minusCnt ≤ plusCnt ∧ plusCnt - minusCnt = coloredDomRankCount ys cs rx qy := by
  classical
  dsimp only
  let A (c : Fin n) : Finset (Fin m) := univ.filter fun i : Fin m =>
    cs i = c ∧ i.val < rx ∧ ∃ y, staircasePlusY ys cs i = some y ∧ y ≤ qy
  let B (c : Fin n) : Finset (Fin m) := univ.filter fun i : Fin m =>
    cs i = c ∧ i.val < rx ∧ ∃ y, staircaseMinusY ys cs i = some y ∧ y ≤ qy
  have hplus_sum : (univ.filter fun i : Fin m =>
        i.val < rx ∧ ∃ y, staircasePlusY ys cs i = some y ∧ y ≤ qy).card =
      ∑ c : Fin n, (A c).card := by
    have hbi : (univ.filter fun i : Fin m =>
          i.val < rx ∧ ∃ y, staircasePlusY ys cs i = some y ∧ y ≤ qy) =
        univ.biUnion A := by
      ext i
      simp only [A, mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨cs i, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
    rw [hbi, card_biUnion]
    intro c₁ _ c₂ _ hne
    exact Finset.disjoint_left.mpr fun i h1 h2 =>
      hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
  have hminus_sum : (univ.filter fun i : Fin m =>
        i.val < rx ∧ ∃ y, staircaseMinusY ys cs i = some y ∧ y ≤ qy).card =
      ∑ c : Fin n, (B c).card := by
    have hbi : (univ.filter fun i : Fin m =>
          i.val < rx ∧ ∃ y, staircaseMinusY ys cs i = some y ∧ y ≤ qy) =
        univ.biUnion B := by
      ext i
      simp only [B, mem_biUnion, mem_filter, mem_univ, true_and]
      exact ⟨fun h => ⟨cs i, rfl, h⟩, fun ⟨_, _, h⟩ => h⟩
    rw [hbi, card_biUnion]
    intro c₁ _ c₂ _ hne
    exact Finset.disjoint_left.mpr fun i h1 h2 =>
      hne ((mem_filter.mp h1).2.1.symm.trans (mem_filter.mp h2).2.1)
  have hcolor : ∀ c : Fin n,
      (B c).card + (if ∃ i : Fin m, i.val < rx ∧ ys i ≤ qy ∧ cs i = c then 1 else 0) =
        (A c).card := by
    intro c
    let domC := univ.filter fun i : Fin m => i.val < rx ∧ ys i ≤ qy ∧ cs i = c
    by_cases hne : domC.Nonempty
    · have hex : ∃ i : Fin m, i.val < rx ∧ ys i ≤ qy ∧ cs i = c := by
        obtain ⟨i, hi⟩ := hne; exact ⟨i, (mem_filter.mp hi).2⟩
      simp only [hex, ↓reduceIte]
      let i0 := domC.min' hne
      have hi0_mem : i0 ∈ domC := min'_mem domC hne
      have hi0 := (mem_filter.mp hi0_mem).2
      have hi0_min : ∀ j ∈ domC, i0 ≤ j := fun j hj => min'_le domC j hj
      have hi0_pareto : isParetoMin ys cs i0 := by
        intro j hcj hlt
        by_contra hge
        have hyj : ys j ≤ qy := (not_lt.mp hge).trans hi0.2.1
        have hj_mem : j ∈ domC := mem_filter.mpr ⟨mem_univ j,
          lt_trans (Fin.lt_def.mp hlt) hi0.1, hyj, hcj.trans hi0.2.2⟩
        exact not_lt_of_ge (hi0_min j hj_mem) hlt
      have hi0_A : i0 ∈ A c := by
        refine mem_filter.mpr ⟨mem_univ i0, hi0.2.2, hi0.1, ys i0, ?_, hi0.2.1⟩
        simp [staircasePlusY, hi0_pareto]
      have hBeq : B c = (A c).erase i0 := by
        ext i
        simp only [B, A, mem_erase, mem_filter, mem_univ, true_and]
        constructor
        · rintro ⟨hci, hrx_i, y, hminY, hy⟩
          unfold staircaseMinusY at hminY
          dsimp only at hminY
          split_ifs at hminY with hcond
          simp only [Option.some.injEq] at hminY
          set prevs := univ.filter fun j : Fin m => j < i ∧ cs j = cs i ∧ isParetoMin ys cs j
          let j := prevs.max' hcond.2
          have hj_mem : j ∈ prevs := max'_mem prevs hcond.2
          have hj := (mem_filter.mp hj_mem).2
          have hyi_lt : ys i < ys j := hcond.1 j hj.2.1 hj.1
          have hyi_le : ys i ≤ qy := hyi_lt.le.trans (hminY ▸ hy)
          have hne_i0 : i ≠ i0 := by
            intro heq
            subst heq
            have hj_dom : j ∈ domC := mem_filter.mpr ⟨mem_univ j,
              lt_trans (Fin.lt_def.mp hj.1) hrx_i, hminY ▸ hy, hj.2.1.trans hci⟩
            exact not_lt_of_ge (hi0_min j hj_dom) hj.1
          refine ⟨hne_i0, hci, hrx_i, ys i, ?_, hyi_le⟩
          simp [staircasePlusY, hcond.1]
        · rintro ⟨hne_i0, hci, hrx_i, y, hplusY, hy⟩
          unfold staircasePlusY at hplusY
          split_ifs at hplusY with hpar
          simp only [Option.some.injEq] at hplusY
          have hi_dom : i ∈ domC := mem_filter.mpr ⟨mem_univ i, hrx_i, hplusY ▸ hy, hci⟩
          have hi0_lt : i0 < i := lt_of_le_of_ne (hi0_min i hi_dom) hne_i0.symm
          let prevs := univ.filter fun j : Fin m => j < i ∧ cs j = cs i ∧ isParetoMin ys cs j
          have hi0_prev : i0 ∈ prevs :=
            mem_filter.mpr ⟨mem_univ i0, hi0_lt, hi0.2.2.trans hci.symm, hi0_pareto⟩
          have hprev_ne : prevs.Nonempty := ⟨i0, hi0_prev⟩
          let j := prevs.max' hprev_ne
          have hj_ge : i0 ≤ j := le_max' prevs i0 hi0_prev
          have hj_mem : j ∈ prevs := max'_mem prevs hprev_ne
          have hj := (mem_filter.mp hj_mem).2
          have hyj_le : ys j ≤ ys i0 := by
            rcases eq_or_lt_of_le hj_ge with heq | hlt
            · rw [heq]
            · exact (hj.2.2 i0 (hi0.2.2.trans (hci.symm.trans hj.2.1.symm)) hlt).le
          refine ⟨hci, hrx_i, ys j, ?_, hyj_le.trans hi0.2.1⟩
          unfold staircaseMinusY
          dsimp only
          split_ifs with hcond
          · rfl
          · exact absurd ⟨hpar, hprev_ne⟩ hcond
      rw [hBeq, card_erase_of_mem hi0_A]
      have hpos : 0 < (A c).card := card_pos.mpr ⟨i0, hi0_A⟩
      omega
    · have hnot : ¬ ∃ i : Fin m, i.val < rx ∧ ys i ≤ qy ∧ cs i = c := by
        rintro ⟨i, hi⟩
        exact hne ⟨i, mem_filter.mpr ⟨mem_univ i, hi⟩⟩
      simp only [hnot, ↓reduceIte, add_zero]
      have hA0 : A c = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro i hi
        rcases (mem_filter.mp hi).2 with ⟨hci, hrx_i, y, hplusY, hy⟩
        unfold staircasePlusY at hplusY
        split_ifs at hplusY
        simp only [Option.some.injEq] at hplusY
        exact hnot ⟨i, hrx_i, hplusY ▸ hy, hci⟩
      have hB0 : B c = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro i hi
        rcases (mem_filter.mp hi).2 with ⟨hci, hrx_i, y, hminY, hy⟩
        unfold staircaseMinusY at hminY
        dsimp only at hminY
        split_ifs at hminY with hcond
        simp only [Option.some.injEq] at hminY
        set prevs := univ.filter fun j : Fin m => j < i ∧ cs j = cs i ∧ isParetoMin ys cs j
        have hj := (mem_filter.mp (max'_mem prevs hcond.2)).2
        exact hnot ⟨prevs.max' hcond.2, lt_trans (Fin.lt_def.mp hj.1) hrx_i,
          hminY ▸ hy, hj.2.1.trans hci⟩
      rw [hA0, hB0]
  have hsum_eq : (∑ c : Fin n, (B c).card) + coloredDomRankCount ys cs rx qy =
      ∑ c : Fin n, (A c).card := by
    have hcard : coloredDomRankCount ys cs rx qy =
        ∑ c : Fin n, if ∃ i : Fin m, i.val < rx ∧ ys i ≤ qy ∧ cs i = c then 1 else 0 := by
      unfold coloredDomRankCount
      rw [Finset.card_filter]
    rw [hcard, ← sum_add_distrib]
    exact sum_congr rfl fun c _ => hcolor c
  rw [hplus_sum, hminus_sum]
  omega

/-! ### 3. Per-Strip Colored Dominance Scheme (`O(m log m / w + m / B + 1)` Words) -/

/-- Exact memory footprint (in `w`-bit words) of the per-strip colored dominance data structure on
`m` distinct-`x` points with branching factor `B` and optional fusion predecessor tree. -/
def stripColoredDomSpace (m w B : ℕ) (useFusion : Bool) : ℕ :=
  let bits := max 1 (Nat.log 2 (m + 1) + 1)
  packedNatArraySpace m w bits +
  (if useFusion then fusionTreeSpace B m else 0) +
  2 * (waveletHeight B (m + 1) * packedDigitSpace (m + 1) w B)

/-- Probe budget of `stripColoredDom_scheme` given a `c_k`-probe indirect `y`-value reader. -/
def stripColoredDomProbes (m B c_k : ℕ) (useFusion : Bool) : ℕ :=
  (if useFusion then (1 + 2 * (c_k + 1)) * (Nat.log B (m + 1) + 1)
   else (c_k + 1) * (Nat.log 2 m + 1)) +
  24 * waveletHeight B (m + 1)

/-- Probe budget formula in binary-predecessor mode (`useFusion = false`). -/
theorem stripColoredDomProbes_false (m B c_k : ℕ) :
    stripColoredDomProbes m B c_k false =
      (c_k + 1) * (Nat.log 2 m + 1) + 24 * waveletHeight B (m + 1) := by
  unfold stripColoredDomProbes; simp

/-- Probe budget formula in fusion-predecessor mode (`useFusion = true`). -/
theorem stripColoredDomProbes_true (m B c_k : ℕ) :
    stripColoredDomProbes m B c_k true =
      (1 + 2 * (c_k + 1)) * (Nat.log B (m + 1) + 1) + 24 * waveletHeight B (m + 1) := by
  unfold stripColoredDomProbes; simp

/-- Elementary upper bound on `stripColoredDomSpace m w B useFusion` in terms of `m`, `w`, `B`. -/
theorem stripColoredDomSpace_le {m w B : ℕ} (useFusion : Bool) (hB : 2 ≤ B)
    (hm : m + 1 < 2 ^ w) :
    let bits := max 1 (Nat.log 2 (m + 1) + 1)
    stripColoredDomSpace m w B useFusion ≤
      (2 * m * bits / w + 1) +
      (if useFusion then 4 * (m / B) + 1 else 0) +
      2 * (waveletHeight B (m + 1) * (3 * ((m + 1) / digitsPerWord w B) + 3)) := by
  intro bits
  have hbits_ge1 : 1 ≤ bits := le_max_left 1 _
  have hbits_le_w : bits ≤ w := by
    refine max_le ?_ ?_
    · by_contra hlt
      have hw0 : w = 0 := by omega
      rw [hw0] at hm
      simp at hm
    · have hlog : Nat.log 2 (m + 1) < w := Nat.log_lt_of_lt_pow (by omega) hm
      omega
  have h1 := packedNatArraySpace_le (k := m) hbits_ge1 hbits_le_w
  have h2 : (if useFusion then fusionTreeSpace B m else 0) ≤
      (if useFusion then 4 * (m / B) + 1 else 0) := by
    split_ifs
    · exact fusionTreeSpace_le hB
    · exact le_rfl
  have h3 := packedDigitSpace_le (m + 1) w B
  have h4 : waveletHeight B (m + 1) * packedDigitSpace (m + 1) w B ≤
      waveletHeight B (m + 1) * (3 * ((m + 1) / digitsPerWord w B) + 3) :=
    Nat.mul_le_mul_left _ h3
  unfold stripColoredDomSpace
  dsimp only [bits] at h1 ⊢
  omega

/-- Helper: 4-block layout sizes for `stripColoredDomSpace`. -/
private def stripBlockSz (m w B : ℕ) (useFusion : Bool) : Fin 4 → ℕ
  | ⟨0, _⟩ => packedNatArraySpace m w (max 1 (Nat.log 2 (m + 1) + 1))
  | ⟨1, _⟩ => if useFusion then fusionTreeSpace B m else 0
  | ⟨2, _⟩ => waveletHeight B (m + 1) * packedDigitSpace (m + 1) w B
  | ⟨3, _⟩ => waveletHeight B (m + 1) * packedDigitSpace (m + 1) w B

private theorem sum_stripBlockSz (m w B : ℕ) (useFusion : Bool) :
    (∑ b : Fin 4, stripBlockSz m w B useFusion b) = stripColoredDomSpace m w B useFusion := by
  rw [Fin.sum_univ_four]
  unfold stripColoredDomSpace stripBlockSz
  dsimp only
  omega

/-- **Uniform Per-Strip Colored Dominance Scheme**:
produces a SINGLE instance-independent query function `qStrip` operating directly in any ambient
memory `totMem : Mem S_tot w` where a strip's payload sits at
`[stripOff, stripOff + stripColoredDomSpace m w B useFusion)` and `readY : Fin m → ProbeTree`
reads the strip's `y`-coordinates indirectly from `totMem`! -/
theorem stripColoredDom_scheme {w B : ℕ} (useFusion : Bool) (hB : 2 ≤ B)
    (hwB : Nat.log 2 B + 1 ≤ w)
    (hsumFit : ((B + 1) * digitsPerWord w B + 1) ^ B ≤ 2 ^ w)
    (hfusionFit : useFusion = true → Fintype.card (FusionNodePayload w B) ≤ 2 ^ w) :
    ∃ qStrip : ∀ {S_tot : ℕ} (stripOff m k_y : ℕ),
        m + 1 < 2 ^ w → k_y ≤ m →
        stripOff + stripColoredDomSpace m w B useFusion ≤ S_tot →
        (Fin m → ProbeTree S_tot w ℕ) → ℕ → ℕ → ProbeTree S_tot w ℕ,
      (∀ {S_tot} stripOff m k_y hm hky hst (readY : Fin m → ProbeTree S_tot w ℕ) rx qy,
        (∀ i, IsReadOnly (readY i)) →
        IsReadOnly (qStrip stripOff m k_y hm hky hst readY rx qy)) ∧
      (∀ {S_tot c_k} stripOff m k_y hm hky hst (totMem : Mem S_tot w)
          (readY : Fin m → ProbeTree S_tot w ℕ) rx qy,
        (∀ i, IsReadOnly (readY i)) →
        (∀ i, (readY i).probes totMem ≤ c_k) →
        (qStrip stripOff m k_y hm hky hst readY rx qy).probes totMem ≤
          stripColoredDomProbes m B c_k useFusion) ∧
      (∀ {m n : ℕ} (hm : m + 1 < 2 ^ w) (ys : Fin m → ℕ) (cs : Fin m → Fin n),
        (∀ i, ys i < 2 ^ w) →
        ∃ (k_y : ℕ) (hky : k_y ≤ m) (mem_strip : Mem (stripColoredDomSpace m w B useFusion) w),
          ∀ {S_tot} stripOff hst (totMem : Mem S_tot w)
            (readY : Fin m → ProbeTree S_tot w ℕ),
            (∀ i, IsReadOnly (readY i)) →
            (∀ i, (readY i).eval totMem = ys i) →
            (∀ i : Fin (stripColoredDomSpace m w B useFusion),
              totMem ⟨stripOff + i.val, by omega⟩ = mem_strip i) →
            ∀ rx qy, rx ≤ m → qy < 2 ^ w →
              (qStrip stripOff m k_y hm hky hst readY rx qy).eval totMem =
                coloredDomRankCount ys cs rx qy) := by
  classical
  -- Extract uniform sub-schemes once, completely independent of any strip data `(ys, cs)`
  obtain ⟨qBin, hroBin, hprBin, hevBin⟩ := binaryPredTree_scheme (w := w)
  have hbits_ok : ∀ m, m + 1 < 2 ^ w →
      1 ≤ max 1 (Nat.log 2 (m + 1) + 1) ∧ max 1 (Nat.log 2 (m + 1) + 1) ≤ w := by
    intro m hm
    refine ⟨le_max_left 1 _, max_le ?_ ?_⟩
    · by_contra hlt
      have hw0 : w = 0 := by omega
      rw [hw0] at hm
      simp at hm
    · have hlog : Nat.log 2 (m + 1) < w := Nat.log_lt_of_lt_pow (by omega) hm
      omega
  let readRepFn : ∀ (m : ℕ) (_ : m + 1 < 2 ^ w),
      Fin m → ProbeTree (packedNatArraySpace m w (max 1 (Nat.log 2 (m + 1) + 1))) w ℕ :=
    fun m hm => Classical.choose (packedNatArray_scheme (hbits_ok m hm).1 (hbits_ok m hm).2)
  have hreadRepSpec : ∀ (m : ℕ) (hm : m + 1 < 2 ^ w),
      (∀ i, IsReadOnly (readRepFn m hm i)) ∧
      (∀ i mem, (readRepFn m hm i).probes mem ≤ 1) ∧
      (∀ vals : Fin m → ℕ, (∀ i, vals i < 2 ^ max 1 (Nat.log 2 (m + 1) + 1)) →
        ∃ mem, ∀ i, (readRepFn m hm i).eval mem = vals i) :=
    fun m hm => Classical.choose_spec (packedNatArray_scheme (hbits_ok m hm).1 (hbits_ok m hm).2)
  let qWvFn : ∀ (m : ℕ) (_ : m + 1 < 2 ^ w),
      ℕ × ℕ → ProbeTree (waveletHeight B (m + 1) * packedDigitSpace (m + 1) w B) w ℕ :=
    fun m hm => Classical.choose (waveletDom2D_scheme hB hm hwB hsumFit)
  have hqWvSpec : ∀ (m : ℕ) (hm : m + 1 < 2 ^ w),
      (∀ q, IsReadOnly (qWvFn m hm q)) ∧
      (∀ mem q, (qWvFn m hm q).probes mem ≤ 12 * waveletHeight B (m + 1)) ∧
      (∀ ys : Fin (m + 1) → Fin (m + 1),
        ∃ mem, ∀ rx ry, rx ≤ m + 1 → ry ≤ m + 1 →
          (qWvFn m hm (rx, ry)).eval mem = rankDomCount ys rx ry) :=
    fun m hm => Classical.choose_spec (waveletDom2D_scheme hB hm hwB hsumFit)
  -- Uniform predecessor query function (either `qBin` or `fusionPredTree_scheme`)
  have hpred_scheme : ∃ qPred : ∀ {S_tot k_y : ℕ} (m predOff : ℕ),
        k_y ≤ m →
        predOff + (if useFusion then fusionTreeSpace B m else 0) ≤ S_tot →
        (Fin k_y → ProbeTree S_tot w ℕ) → ℕ → ProbeTree S_tot w ℕ,
      (∀ {S_tot k_y} m predOff (hky : k_y ≤ m)
          (hp : predOff + (if useFusion then fusionTreeSpace B m else 0) ≤ S_tot)
          (rk : Fin k_y → ProbeTree S_tot w ℕ) qy,
        (∀ r, IsReadOnly (rk r)) → IsReadOnly (qPred m predOff hky hp rk qy)) ∧
      (∀ {S_tot k_y c} m predOff (hky : k_y ≤ m)
          (hp : predOff + (if useFusion then fusionTreeSpace B m else 0) ≤ S_tot)
          (totMem : Mem S_tot w) (rk : Fin k_y → ProbeTree S_tot w ℕ) qy,
        (∀ r, IsReadOnly (rk r)) → (∀ r, (rk r).probes totMem ≤ c) →
        (qPred m predOff hky hp rk qy).probes totMem ≤
          if useFusion then (1 + 2 * c) * (Nat.log B (m + 1) + 1) else c * (Nat.log 2 m + 1)) ∧
      (∀ {m k_y} (hky : k_y ≤ m) {keys : Fin k_y → ℕ}, StrictMono keys → (∀ r, keys r < 2 ^ w) →
        ∃ mem_pred : Mem (if useFusion then fusionTreeSpace B m else 0) w,
          ∀ {S_tot} predOff
            (hp : predOff + (if useFusion then fusionTreeSpace B m else 0) ≤ S_tot)
            (totMem : Mem S_tot w) (rk : Fin k_y → ProbeTree S_tot w ℕ),
            (∀ r, IsReadOnly (rk r)) → (∀ r, (rk r).eval totMem = keys r) →
            (∀ i : Fin (if useFusion then fusionTreeSpace B m else 0),
              totMem ⟨predOff + i.val, by omega⟩ = mem_pred i) →
            ∀ qy < 2 ^ w, (qPred m predOff hky hp rk qy).eval totMem = upperRank keys qy) := by
    cases huf : useFusion
    · refine ⟨fun {_ _} _ _ _ _ rk qy => qBin rk qy,
        fun _ _ _ _ rk qy hro => hroBin rk qy hro,
        fun _ _ hky _ totMem rk qy hro hpr => by
          simp only [Bool.false_eq_true, ↓reduceIte]
          exact (hprBin totMem rk qy hro hpr).trans
            (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right hky) 1)),
        fun _ _ hsorted _ =>
          ⟨fun _ => ⟨0, Nat.two_pow_pos w⟩, fun _ _ totMem rk hro hev _ qy _ =>
            hevBin totMem rk hsorted hro hev qy⟩⟩
    · obtain ⟨qFT, hroFT, hprFT, hevFT⟩ := fusionPredTree_scheme hB (hfusionFit huf)
      refine ⟨fun {_ k_y} m predOff hky hp rk qy =>
          qFT predOff (by
            simp only [↓reduceIte] at hp
            have := fusionTreeSpace_mono (B := B) hky
            omega) rk qy,
        fun m predOff hky hp rk qy hro => hroFT predOff _ rk qy hro,
        fun m predOff hky hp totMem rk qy hro hpr => by
          simp only [↓reduceIte]
          exact (hprFT predOff _ totMem rk qy hro hpr).trans
            (Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.log_mono_right (by omega)) 1)),
        fun {m k_y} hky keys hsorted hbound => by
          obtain ⟨mem_ft, hev_ft⟩ := hevFT hsorted hbound
          let mem_pred : Mem (if true then fusionTreeSpace B m else 0) w := fun i =>
            if h : i.val < fusionTreeSpace B k_y then mem_ft ⟨i.val, h⟩
            else ⟨0, Nat.two_pow_pos w⟩
          refine ⟨mem_pred, fun predOff hp totMem rk hro hev hagree qy hqy => ?_⟩
          refine hev_ft predOff _ totMem rk hro hev (fun i => ?_) qy hqy
          have hle : fusionTreeSpace B k_y ≤ fusionTreeSpace B m := fusionTreeSpace_mono hky
          have h1 := hagree ⟨i.val, by simp only [↓reduceIte]; exact lt_of_lt_of_le i.isLt hle⟩
          dsimp only [mem_pred] at h1
          simp only [i.isLt, ↓reduceDIte] at h1
          exact h1⟩
  obtain ⟨qPred, hroPred, hprPred, hevPred⟩ := hpred_scheme
  -- Build the single uniform `qStrip`
  let qStrip : ∀ {S_tot : ℕ} (stripOff m k_y : ℕ),
      m + 1 < 2 ^ w → k_y ≤ m →
      stripOff + stripColoredDomSpace m w B useFusion ≤ S_tot →
      (Fin m → ProbeTree S_tot w ℕ) → ℕ → ℕ → ProbeTree S_tot w ℕ :=
    fun {S_tot} stripOff m k_y hm hky hst readY rx qy =>
      let sz := stripBlockSz m w B useFusion
      have hsum : (∑ b : Fin 4, sz b) = stripColoredDomSpace m w B useFusion :=
        sum_stripBlockSz m w B useFusion
      let off0 := stripOff + blockOffset sz ⟨0, by decide⟩
      let off1 := stripOff + blockOffset sz ⟨1, by decide⟩
      let off2 := stripOff + blockOffset sz ⟨2, by decide⟩
      let off3 := stripOff + blockOffset sz ⟨3, by decide⟩
      have hoff0 : off0 + sz ⟨0, by decide⟩ ≤ S_tot := by
        have := blockOffset_add_le sz ⟨0, by decide⟩; omega
      have hoff1 : off1 + sz ⟨1, by decide⟩ ≤ S_tot := by
        have := blockOffset_add_le sz ⟨1, by decide⟩; omega
      have hoff2 : off2 + sz ⟨2, by decide⟩ ≤ S_tot := by
        have := blockOffset_add_le sz ⟨2, by decide⟩; omega
      have hoff3 : off3 + sz ⟨3, by decide⟩ ≤ S_tot := by
        have := blockOffset_add_le sz ⟨3, by decide⟩; omega
      let readSortedY : Fin k_y → ProbeTree S_tot w ℕ := fun r =>
        (shiftTree off0 hoff0 (readRepFn m hm ⟨r.val, lt_of_lt_of_le r.isLt hky⟩)) >>= fun idxVal =>
          if h : idxVal < m then readY ⟨idxVal, h⟩ else pure 0
      (qPred m off1 hky hoff1 readSortedY qy) >>= fun ry =>
      (shiftTree off2 hoff2 (qWvFn m hm (rx, ry))) >>= fun cPlus =>
      (shiftTree off3 hoff3 (qWvFn m hm (rx, ry))) >>= fun cMinus =>
      pure (cPlus - cMinus)
  refine ⟨qStrip, ?_, ?_, ?_⟩
  · -- 1. Read-only
    intro S_tot stripOff m k_y hm hky hst readY rx qy hroY
    dsimp only [qStrip]
    let sz := stripBlockSz m w B useFusion
    have hsum : (∑ b : Fin 4, sz b) = stripColoredDomSpace m w B useFusion :=
      sum_stripBlockSz m w B useFusion
    have hoff0 : stripOff + blockOffset sz ⟨0, by decide⟩ + sz ⟨0, by decide⟩ ≤ S_tot := by
      have := blockOffset_add_le sz ⟨0, by decide⟩; omega
    have hroS : ∀ r : Fin k_y, IsReadOnly
        ((shiftTree (stripOff + blockOffset sz ⟨0, by decide⟩) hoff0
          (readRepFn m hm ⟨r.val, lt_of_lt_of_le r.isLt hky⟩)) >>= fun idxVal =>
            if h : idxVal < m then readY ⟨idxVal, h⟩ else pure 0) := fun r =>
      isReadOnly_bind (isReadOnly_shiftTree _ hoff0 ((hreadRepSpec m hm).1 _)) fun idxVal => by
        split_ifs
        · exact hroY _
        · exact isReadOnly_pure 0
    exact isReadOnly_bind (hroPred m _ hky _ _ qy hroS) fun ry =>
      isReadOnly_bind (isReadOnly_shiftTree _ _ ((hqWvSpec m hm).1 _)) fun _ =>
      isReadOnly_bind (isReadOnly_shiftTree _ _ ((hqWvSpec m hm).1 _)) fun _ =>
      isReadOnly_pure _
  · -- 2. Probe bound
    intro S_tot c_k stripOff m k_y hm hky hst totMem readY rx qy hroY hprY
    dsimp only [qStrip]
    let sz := stripBlockSz m w B useFusion
    have hsum : (∑ b : Fin 4, sz b) = stripColoredDomSpace m w B useFusion :=
      sum_stripBlockSz m w B useFusion
    let off0 := stripOff + blockOffset sz ⟨0, by decide⟩
    let off1 := stripOff + blockOffset sz ⟨1, by decide⟩
    let off2 := stripOff + blockOffset sz ⟨2, by decide⟩
    let off3 := stripOff + blockOffset sz ⟨3, by decide⟩
    have hoff0 : off0 + sz ⟨0, by decide⟩ ≤ S_tot := by
      have := blockOffset_add_le sz ⟨0, by decide⟩; omega
    have hoff1 : off1 + sz ⟨1, by decide⟩ ≤ S_tot := by
      have := blockOffset_add_le sz ⟨1, by decide⟩; omega
    have hoff2 : off2 + sz ⟨2, by decide⟩ ≤ S_tot := by
      have := blockOffset_add_le sz ⟨2, by decide⟩; omega
    have hoff3 : off3 + sz ⟨3, by decide⟩ ≤ S_tot := by
      have := blockOffset_add_le sz ⟨3, by decide⟩; omega
    let readSortedY : Fin k_y → ProbeTree S_tot w ℕ := fun r =>
      (shiftTree off0 hoff0 (readRepFn m hm ⟨r.val, lt_of_lt_of_le r.isLt hky⟩)) >>= fun idxVal =>
        if h : idxVal < m then readY ⟨idxVal, h⟩ else pure 0
    have hroS : ∀ r, IsReadOnly (readSortedY r) := fun r =>
      isReadOnly_bind (isReadOnly_shiftTree off0 hoff0 ((hreadRepSpec m hm).1 _)) fun idxVal => by
        split_ifs
        · exact hroY _
        · exact isReadOnly_pure 0
    have hprS : ∀ r, (readSortedY r).probes totMem ≤ c_k + 1 := fun r => by
      dsimp only [readSortedY]
      rw [probes_bind_of_readOnly (isReadOnly_shiftTree off0 hoff0
        ((hreadRepSpec m hm).1 ⟨r.val, lt_of_lt_of_le r.isLt hky⟩))]
      let sl0 : Mem (sz ⟨0, by decide⟩) w := fun j => totMem ⟨off0 + j.val, by omega⟩
      have h1 := shiftTree_eval_and_probes off0 hoff0
        ((hreadRepSpec m hm).1 ⟨r.val, lt_of_lt_of_le r.isLt hky⟩) sl0 totMem (fun _ => rfl)
      have hp1 : (shiftTree off0 hoff0
          (readRepFn m hm ⟨r.val, lt_of_lt_of_le r.isLt hky⟩)).probes totMem ≤ 1 :=
        h1.2.trans_le ((hreadRepSpec m hm).2.1 _ sl0)
      have hp2 : ∀ v : ℕ, (if h : v < m then readY ⟨v, h⟩ else pure 0).probes totMem ≤ c_k := by
        intro v
        split_ifs
        · exact hprY _
        · simp
      exact (Nat.add_le_add hp1 (hp2 _)).trans (by omega)
    rw [probes_bind_of_readOnly (hroPred m off1 hky hoff1 readSortedY qy hroS),
      probes_bind_of_readOnly (isReadOnly_shiftTree off2 hoff2 ((hqWvSpec m hm).1 _)),
      probes_bind_of_readOnly (isReadOnly_shiftTree off3 hoff3 ((hqWvSpec m hm).1 _)),
      ProbeTree.probes_pure]
    have hpPred := hprPred m off1 hky hoff1 totMem readSortedY qy hroS hprS
    let sl2 : Mem (sz ⟨2, by decide⟩) w := fun j => totMem ⟨off2 + j.val, by omega⟩
    let sl3 : Mem (sz ⟨3, by decide⟩) w := fun j => totMem ⟨off3 + j.val, by omega⟩
    set ry := (qPred m off1 hky hoff1 readSortedY qy).eval totMem
    have h2 := shiftTree_eval_and_probes off2 hoff2 ((hqWvSpec m hm).1 (rx, ry)) sl2 totMem
      (fun _ => rfl)
    have h3 := shiftTree_eval_and_probes off3 hoff3 ((hqWvSpec m hm).1 (rx, ry)) sl3 totMem
      (fun _ => rfl)
    have hp2 : (shiftTree off2 hoff2 (qWvFn m hm (rx, ry))).probes totMem ≤
        12 * waveletHeight B (m + 1) := h2.2.trans_le ((hqWvSpec m hm).2.1 sl2 _)
    have hp3 : (shiftTree off3 hoff3 (qWvFn m hm (rx, ry))).probes totMem ≤
        12 * waveletHeight B (m + 1) := h3.2.trans_le ((hqWvSpec m hm).2.1 sl3 _)
    unfold stripColoredDomProbes
    omega
  · -- 3. Encoding & exactness for any `(ys, cs)`
    intro m n hm ys cs hy_bound
    let ySet : Finset ℕ := univ.image ys
    let yList : List ℕ := ySet.sort (· ≤ ·)
    let k_y : ℕ := yList.length
    have hky_eq : k_y = ySet.card := Finset.length_sort _
    have hky_le : k_y ≤ m := by
      rw [hky_eq]
      exact Finset.card_image_le.trans_eq (Fintype.card_fin m)
    let sortedY : Fin k_y → ℕ := fun r => yList[r.val]
    have hsortedY_strict : StrictMono sortedY := by
      intro r₁ r₂ hlt
      have hnd : yList.Nodup := Finset.sort_nodup _ _
      have hpw : yList.Pairwise (· ≤ ·) := Finset.pairwise_sort _ _
      have hle : sortedY r₁ ≤ sortedY r₂ := List.pairwise_iff_getElem.mp hpw r₁.val r₂.val
        r₁.isLt r₂.isLt (Fin.lt_def.mp hlt)
      refine lt_of_le_of_ne hle fun heq => ?_
      have hidx : r₁.val = r₂.val := (List.Nodup.getElem_inj_iff hnd).mp heq
      have := Fin.lt_def.mp hlt
      omega
    have hsortedY_mem : ∀ r : Fin k_y, sortedY r ∈ ySet := fun r =>
      (mem_sort _).mp (List.getElem_mem r.isLt)
    have hsortedY_bound : ∀ r : Fin k_y, sortedY r < 2 ^ w := by
      intro r
      obtain ⟨i, _, hi⟩ := mem_image.mp (hsortedY_mem r)
      exact hi ▸ hy_bound i
    have hyRep_ex : ∀ r : Fin k_y, ∃ i : Fin m, ys i = sortedY r := fun r => by
      obtain ⟨i, _, hi⟩ := mem_image.mp (hsortedY_mem r)
      exact ⟨i, hi⟩
    choose yRep hyRep using hyRep_ex
    -- Block 0: packed `yRep` array
    let bits := max 1 (Nat.log 2 (m + 1) + 1)
    let repVals : Fin m → ℕ := fun idx =>
      if h : idx.val < k_y then (yRep ⟨idx.val, h⟩).val else 0
    have hrepVals_bound : ∀ idx : Fin m, repVals idx < 2 ^ bits := by
      intro idx
      have hlt_pow : m + 1 < 2 ^ (Nat.log 2 (m + 1) + 1) :=
        Nat.lt_pow_succ_log_self (by decide) (m + 1)
      have hpow_le : 2 ^ (Nat.log 2 (m + 1) + 1) ≤ 2 ^ bits :=
        Nat.pow_le_pow_right (by decide) (le_max_right _ _)
      dsimp only [repVals]
      split_ifs with h
      · exact lt_of_lt_of_le ((yRep ⟨idx.val, h⟩).isLt.trans (Nat.lt_succ_self m))
          (hlt_pow.le.trans hpow_le)
      · exact Nat.two_pow_pos bits
    obtain ⟨mem_rep, hev_rep⟩ := (hreadRepSpec m hm).2.2 repVals hrepVals_bound
    -- Block 1: predecessor tree memory on `sortedY`
    obtain ⟨mem_pred, hev_pred⟩ := hevPred hky_le hsortedY_strict hsortedY_bound
    -- Blocks 2 & 3: wavelet trees for `staircasePlusY` and `staircaseMinusY`
    let yRank (y : ℕ) : ℕ :=
      if h : ∃ r : Fin k_y, sortedY r = y then (Classical.choose h).val else m
    have hyRank_lt : ∀ y (hy : y ∈ ySet), yRank y < k_y ∧ sortedY ⟨yRank y, by
        dsimp only [yRank]
        have hex : ∃ r : Fin k_y, sortedY r = y := by
          obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ((mem_sort (· ≤ ·)).mpr hy)
          exact ⟨⟨j, hj⟩, hget⟩
        simp only [hex, ↓reduceDIte]
        exact (Classical.choose hex).isLt⟩ = y := by
      intro y hy
      have hex : ∃ r : Fin k_y, sortedY r = y := by
        obtain ⟨j, hj, hget⟩ := List.getElem_of_mem ((mem_sort (· ≤ ·)).mpr hy)
        exact ⟨⟨j, hj⟩, hget⟩
      have hspec := Classical.choose_spec hex
      dsimp only [yRank]
      simp only [hex, ↓reduceDIte]
      exact ⟨(Classical.choose hex).isLt, hspec⟩
    have hyRank_le_iff : ∀ y ∈ ySet, ∀ qy : ℕ, yRank y < upperRank sortedY qy ↔ y ≤ qy := by
      intro y hy qy
      have h1 := hyRank_lt y hy
      have hiff := upperRank_iff_le hsortedY_strict qy ⟨yRank y, h1.1⟩
      have h2 : sortedY ⟨yRank y, h1.1⟩ = y := h1.2
      exact hiff.trans (by rw [h2])
    let encodeOpt (opt : Fin m → Option ℕ) : Fin (m + 1) → Fin (m + 1) := fun i =>
      if h : i.val < m then
        match opt ⟨i.val, h⟩ with
        | none => ⟨m, Nat.lt_succ_self m⟩
        | some y => ⟨yRank y, by
            have : yRank y ≤ m := by
              dsimp only [yRank]
              split_ifs with hEx
              · exact (Classical.choose hEx).isLt.le.trans hky_le
              · exact le_rfl
            omega⟩
      else ⟨m, Nat.lt_succ_self m⟩
    let ysPlus := encodeOpt (staircasePlusY ys cs)
    let ysMinus := encodeOpt (staircaseMinusY ys cs)
    obtain ⟨mem_plus, hev_plus⟩ := (hqWvSpec m hm).2.2 ysPlus
    obtain ⟨mem_minus, hev_minus⟩ := (hqWvSpec m hm).2.2 ysMinus
    -- Assemble all 4 blocks flatly via `concatBlocks`
    let sz := stripBlockSz m w B useFusion
    have hsum : (∑ b : Fin 4, sz b) = stripColoredDomSpace m w B useFusion :=
      sum_stripBlockSz m w B useFusion
    let blocks : ∀ b : Fin 4, Mem (sz b) w
      | ⟨0, _⟩ => mem_rep
      | ⟨1, _⟩ => mem_pred
      | ⟨2, _⟩ => mem_plus
      | ⟨3, _⟩ => mem_minus
    let mem_raw : Mem (∑ b : Fin 4, sz b) w := concatBlocks sz blocks
    let mem_strip : Mem (stripColoredDomSpace m w B useFusion) w :=
      fun i => mem_raw ⟨i.val, hsum.symm ▸ i.isLt⟩
    refine ⟨k_y, hky_le, mem_strip, fun {S_tot} stripOff hst totMem readY hroY hevY hagree
        rx qy hrx hqy => ?_⟩
    have hblk_agree : ∀ (b : Fin 4) (i : Fin (sz b)),
        totMem ⟨stripOff + blockOffset sz b + i.val, by
          have := blockOffset_add_le sz b; have := i.isLt; omega⟩ = blocks b i := by
      intro b i
      have hlt_b : blockOffset sz b + i.val < ∑ b', sz b' :=
        lt_of_lt_of_le (Nat.add_lt_add_left i.isLt _) (blockOffset_add_le sz b)
      have h1 := hagree ⟨blockOffset sz b + i.val, hsum ▸ hlt_b⟩
      have hidx : (⟨stripOff + blockOffset sz b + i.val, by
          have := blockOffset_add_le sz b; have := i.isLt; omega⟩ : Fin S_tot) =
          ⟨stripOff + (blockOffset sz b + i.val), by omega⟩ := Fin.ext (by dsimp only; omega)
      rw [hidx, h1]
      exact concatBlocks_apply sz blocks b i
    -- Evaluate `qStrip`
    dsimp only [qStrip]
    let off0 := stripOff + blockOffset sz ⟨0, by decide⟩
    let off1 := stripOff + blockOffset sz ⟨1, by decide⟩
    let off2 := stripOff + blockOffset sz ⟨2, by decide⟩
    let off3 := stripOff + blockOffset sz ⟨3, by decide⟩
    have hoff0 : off0 + sz ⟨0, by decide⟩ ≤ S_tot := by
      have := blockOffset_add_le sz ⟨0, by decide⟩; omega
    have hoff1 : off1 + sz ⟨1, by decide⟩ ≤ S_tot := by
      have := blockOffset_add_le sz ⟨1, by decide⟩; omega
    have hoff2 : off2 + sz ⟨2, by decide⟩ ≤ S_tot := by
      have := blockOffset_add_le sz ⟨2, by decide⟩; omega
    have hoff3 : off3 + sz ⟨3, by decide⟩ ≤ S_tot := by
      have := blockOffset_add_le sz ⟨3, by decide⟩; omega
    let readSortedY : Fin k_y → ProbeTree S_tot w ℕ := fun r =>
      (shiftTree off0 hoff0 (readRepFn m hm ⟨r.val, lt_of_lt_of_le r.isLt hky_le⟩)) >>=
        fun idxVal => if h : idxVal < m then readY ⟨idxVal, h⟩ else pure 0
    have hroS : ∀ r, IsReadOnly (readSortedY r) := fun r =>
      isReadOnly_bind (isReadOnly_shiftTree _ _ ((hreadRepSpec m hm).1 _)) fun idxVal => by
        split_ifs
        · exact hroY _
        · exact isReadOnly_pure 0
    have hevS : ∀ r, (readSortedY r).eval totMem = sortedY r := fun r => by
      dsimp only [readSortedY]
      rw [ProbeTree.eval_bind,
        (isReadOnly_shiftTree off0 hoff0 ((hreadRepSpec m hm).1 _)).nextMem_eq]
      have h0 := shiftTree_eval_and_probes off0 hoff0
        ((hreadRepSpec m hm).1 ⟨r.val, lt_of_lt_of_le r.isLt hky_le⟩)
        mem_rep totMem (fun i => hblk_agree ⟨0, by decide⟩ i)
      have hval : (shiftTree off0 hoff0
          (readRepFn m hm ⟨r.val, lt_of_lt_of_le r.isLt hky_le⟩)).eval totMem = (yRep r).val := by
        refine h0.1.trans ((hev_rep ⟨r.val, lt_of_lt_of_le r.isLt hky_le⟩).trans ?_)
        dsimp only [repVals]
        simp only [r.isLt, ↓reduceDIte]
      split_ifs with hlt
      · have heq : (⟨_, hlt⟩ : Fin m) = yRep r := Fin.ext hval
        rw [heq]
        exact (hevY (yRep r)).trans (hyRep r)
      · exfalso
        exact hlt (hval.symm ▸ (yRep r).isLt)
    rw [ProbeTree.eval_bind, (hroPred m off1 hky_le hoff1 readSortedY qy hroS).nextMem_eq,
      hev_pred off1 hoff1 totMem readSortedY hroS hevS
        (fun i => hblk_agree ⟨1, by decide⟩ i) qy hqy]
    set ry := upperRank sortedY qy
    have hry_le_m : ry ≤ m := (upperRank_le sortedY qy).trans hky_le
    rw [ProbeTree.eval_bind, (isReadOnly_shiftTree off2 hoff2 ((hqWvSpec m hm).1 _)).nextMem_eq,
      ProbeTree.eval_bind, (isReadOnly_shiftTree off3 hoff3 ((hqWvSpec m hm).1 _)).nextMem_eq,
      ProbeTree.eval_pure]
    have h2 := shiftTree_eval_and_probes off2 hoff2 ((hqWvSpec m hm).1 (rx, ry))
      mem_plus totMem (fun i => hblk_agree ⟨2, by decide⟩ i)
    have h3 := shiftTree_eval_and_probes off3 hoff3 ((hqWvSpec m hm).1 (rx, ry))
      mem_minus totMem (fun i => hblk_agree ⟨3, by decide⟩ i)
    have h2_ev : (shiftTree off2 hoff2 (qWvFn m hm (rx, ry))).eval totMem =
        rankDomCount ysPlus rx ry :=
      h2.1.trans (hev_plus rx ry (by omega) (by omega))
    have h3_ev : (shiftTree off3 hoff3 (qWvFn m hm (rx, ry))).eval totMem =
        rankDomCount ysMinus rx ry :=
      h3.1.trans (hev_minus rx ry (by omega) (by omega))
    rw [h2_ev, h3_ev]
    have hplus_eq : rankDomCount ysPlus rx ry =
        (univ.filter fun i : Fin m =>
          i.val < rx ∧ ∃ y, staircasePlusY ys cs i = some y ∧ y ≤ qy).card := by
      refine rankDomCount_eq_card_filter ysPlus hrx _ fun i _ => ?_
      dsimp only [ysPlus, encodeOpt]
      simp only [i.isLt, ↓reduceDIte]
      cases hst_i : staircasePlusY ys cs i with
      | none =>
        dsimp only
        constructor
        · intro hlt; omega
        · rintro ⟨_, h, _⟩; simp at h
      | some y =>
        dsimp only
        have hymem : y ∈ ySet := staircasePlusY_mem_image ys cs hst_i
        rw [hyRank_le_iff y hymem qy]
        simp
    have hminus_eq : rankDomCount ysMinus rx ry =
        (univ.filter fun i : Fin m =>
          i.val < rx ∧ ∃ y, staircaseMinusY ys cs i = some y ∧ y ≤ qy).card := by
      refine rankDomCount_eq_card_filter ysMinus hrx _ fun i _ => ?_
      dsimp only [ysMinus, encodeOpt]
      simp only [i.isLt, ↓reduceDIte]
      cases hst_i : staircaseMinusY ys cs i with
      | none =>
        dsimp only
        constructor
        · intro hlt; omega
        · rintro ⟨_, h, _⟩; simp at h
      | some y =>
        dsimp only
        have hymem : y ∈ ySet := staircaseMinusY_mem_image ys cs hst_i
        rw [hyRank_le_iff y hymem qy]
        simp
    rw [hplus_eq, hminus_eq]
    exact (staircase_reduction_exact ys cs rx qy).2

/-- Per-strip colored dominance counting data structure (corollary of `stripColoredDom_scheme`). -/
theorem stripColoredDom_exists {m n S_ref w B c_k : ℕ} (useFusion : Bool)
    (hB : 2 ≤ B) (hm_lt : m + 1 < 2 ^ w) (hwB : Nat.log 2 B + 1 ≤ w)
    (hsumFit : ((B + 1) * digitsPerWord w B + 1) ^ B ≤ 2 ^ w)
    (hfusionFit : useFusion = true → Fintype.card (FusionNodePayload w B) ≤ 2 ^ w)
    (ys : Fin m → ℕ) (cs : Fin m → Fin n) (hy_bound : ∀ i, ys i < 2 ^ w)
    (mem_ref : Mem S_ref w) (readY : Fin m → ProbeTree S_ref w ℕ)
    (hro_y : ∀ i, IsReadOnly (readY i))
    (hpr_y : ∀ i, (readY i).probes mem_ref ≤ c_k)
    (hev_y : ∀ i, (readY i).eval mem_ref = ys i) :
    ∃ (mem_strip : Mem (stripColoredDomSpace m w B useFusion) w)
      (qTree : ℕ → ℕ → ProbeTree (S_ref + stripColoredDomSpace m w B useFusion) w ℕ),
      (∀ rx qy, IsReadOnly (qTree rx qy)) ∧
      (∀ rx qy, (qTree rx qy).probes (concatMem mem_ref mem_strip) ≤
        stripColoredDomProbes m B c_k useFusion) ∧
      (∀ rx qy, rx ≤ m → qy < 2 ^ w →
        (qTree rx qy).eval (concatMem mem_ref mem_strip) =
          coloredDomRankCount ys cs rx qy) := by
  obtain ⟨qStrip, hro, hpr, hex⟩ :=
    stripColoredDom_scheme useFusion hB hwB hsumFit hfusionFit
  obtain ⟨k_y, hky, mem_strip, hev⟩ := hex hm_lt ys cs hy_bound
  let readYTot : Fin m → ProbeTree (S_ref + stripColoredDomSpace m w B useFusion) w ℕ :=
    fun i => shiftTree 0 (by omega : 0 + S_ref ≤ S_ref + stripColoredDomSpace m w B useFusion)
      (readY i)
  have hro_tot : ∀ i, IsReadOnly (readYTot i) := fun i => isReadOnly_shiftTree 0 _ (hro_y i)
  have hspec_tot : ∀ i, (readYTot i).eval (concatMem mem_ref mem_strip) = ys i ∧
      (readYTot i).probes (concatMem mem_ref mem_strip) ≤ c_k := fun i => by
    have hs := shiftTree_eval_and_probes 0 (by omega) (hro_y i) mem_ref
      (concatMem mem_ref mem_strip) (fun x => concatMem_left mem_ref mem_strip x)
    exact ⟨hs.1.trans (hev_y i), hs.2.trans_le (hpr_y i)⟩
  refine ⟨mem_strip, fun rx qy => qStrip S_ref m k_y hm_lt hky le_rfl readYTot rx qy,
    fun rx qy => hro S_ref m k_y hm_lt hky le_rfl readYTot rx qy hro_tot,
    fun rx qy => hpr S_ref m k_y hm_lt hky le_rfl (concatMem mem_ref mem_strip) readYTot rx qy
      hro_tot (fun i => (hspec_tot i).2),
    fun rx qy hrx hqy => hev S_ref le_rfl (concatMem mem_ref mem_strip) readYTot hro_tot
      (fun i => (hspec_tot i).1) (fun i => concatMem_right mem_ref mem_strip i) rx qy hrx hqy⟩

end Papers.arxiv_2601_09489
