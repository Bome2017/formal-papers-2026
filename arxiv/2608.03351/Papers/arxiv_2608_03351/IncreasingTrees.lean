module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hiroki Shibata, Yuto Fujie, "Sensitivity
   and Size Relationships of the Lempel-Ziv Factorization", arXiv:2608.03351,
   https://arxiv.org/abs/2608.03351. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.ENat.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Nat.Log
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Cost Bounds for Height-Bounded Increasing Trees

This module formalizes the increasing-tree machinery from Section 4.3 of Shibata and Fujie
(`arXiv:2608.03351`), proving the exact recurrence (Lemma `lem:recursive_tree_recurrence`),
the auxiliary lower bound (Lemma `lem:recursive_tree_bound`), and the logarithmic cost lower
bound (Theorem `thm:recursive_tree_cost_bound`).

## Main definitions

* `Papers.arxiv_2608_03351.IncreasingTree`: a rooted tree on `{0, ..., n - 1}` with root `0`
  and `parent i < i` for every `i > 0`.
* `Papers.arxiv_2608_03351.IncreasingTree.depth`, `IncreasingTree.height`,
  `IncreasingTree.cost`: vertex depth, tree height, and total edge length
  `∑_{i=1}^{n-1} (i - p(i))`.
* `Papers.arxiv_2608_03351.minTreeCost`: minimum cost `C(n, h) ∈ ℕ∞` of an increasing tree on
  `n` vertices with height at most `h`.

## Main results

* `Papers.arxiv_2608_03351.recursive_tree_recurrence` (Lemma `lem:recursive_tree_recurrence`).
* `Papers.arxiv_2608_03351.recursive_tree_bound` (Lemma `lem:recursive_tree_bound`).
* `Papers.arxiv_2608_03351.recursive_tree_cost_bound` (Theorem `thm:recursive_tree_cost_bound`).
-/

public section

namespace Papers.arxiv_2608_03351

/-! ## Increasing Trees, Depth, Height, Cost, and `C(n, h)` -/

section IncreasingTreeDefs

/-- An increasing tree on `n ≥ 1` vertices `{0, ..., n - 1}` rooted at `0`, where every
nonzero vertex `i` has a parent `parent i < i` (`main.tex` line 920). -/
@[ext]
structure IncreasingTree (n : ℕ) where
  /-- The tree has at least one vertex (the root `0`). -/
  hn : 1 ≤ n
  /-- Parent map (with `parent 0 = 0`). -/
  parent : Fin n → Fin n
  /-- The root `0` is its own parent sentinel. -/
  parent_zero : parent ⟨0, hn⟩ = ⟨0, hn⟩
  /-- Every nonzero vertex has strictly smaller parent. -/
  parent_lt : ∀ i : Fin n, 0 < i.val → (parent i).val < i.val

/-- Depth of vertex `i` in an increasing tree `T`: the number of edges on the path to root `0`. -/
def IncreasingTree.depth {n : ℕ} (T : IncreasingTree n) (i : Fin n) : ℕ :=
  if h0 : i.val = 0 then 0
  else T.depth (T.parent i) + 1
termination_by i.val
decreasing_by exact T.parent_lt i (Nat.pos_of_ne_zero h0)

theorem IncreasingTree.depth_zero {n : ℕ} (T : IncreasingTree n) :
    T.depth ⟨0, T.hn⟩ = 0 := by
  rw [IncreasingTree.depth]
  simp

theorem IncreasingTree.depth_of_pos {n : ℕ} (T : IncreasingTree n) {i : Fin n} (hi : 0 < i.val) :
    T.depth i = T.depth (T.parent i) + 1 := by
  rw [IncreasingTree.depth]
  have hne : i.val ≠ 0 := by omega
  simp only [hne, ↓reduceDIte]

theorem IncreasingTree.depth_eq_zero_iff {n : ℕ} (T : IncreasingTree n) (i : Fin n) :
    T.depth i = 0 ↔ i.val = 0 := by
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, T.hn⟩ := Fin.ext h0
    subst hi
    simp [T.depth_zero]
  · rw [T.depth_of_pos (Nat.pos_of_ne_zero h0)]
    omega

/-- Height of an increasing tree `T`: `max_{i ∈ Z_n} depth_T(i)`. -/
def IncreasingTree.height {n : ℕ} (T : IncreasingTree n) : ℕ :=
  Finset.univ.sup T.depth

theorem IncreasingTree.depth_le_height {n : ℕ} (T : IncreasingTree n) (i : Fin n) :
    T.depth i ≤ T.height :=
  Finset.le_sup (f := T.depth) (Finset.mem_univ i)

theorem IncreasingTree.height_le_iff {n : ℕ} (T : IncreasingTree n) {h : ℕ} :
    T.height ≤ h ↔ ∀ i : Fin n, T.depth i ≤ h := by
  unfold IncreasingTree.height
  simp

/-- Cost of an increasing tree `T`: `∑_{i = 1}^{n - 1} (i - parent_T(i))` (the `i = 0` term is
`0` since `parent 0 = 0`). -/
def IncreasingTree.cost {n : ℕ} (T : IncreasingTree n) : ℕ :=
  ∑ i : Fin n, (i.val - (T.parent i).val)

/-- Definitional expansion of `IncreasingTree.cost`. -/
theorem IncreasingTree.cost_eq {n : ℕ} (T : IncreasingTree n) :
    T.cost = ∑ i : Fin n, (i.val - (T.parent i).val) := by
  rfl

theorem IncreasingTree.cost_eq_sum_pos {n : ℕ} (T : IncreasingTree n) :
    T.cost = ∑ i ∈ Finset.univ.filter (fun i : Fin n => 0 < i.val), (i.val - (T.parent i).val) := by
  unfold IncreasingTree.cost
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n => 0 < i.val)]
  have hzero : ∑ i ∈ Finset.univ.filter (fun i : Fin n => ¬ 0 < i.val),
      (i.val - (T.parent i).val) = 0 := by
    refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_filter] at hi
    have hi0 : i.val = 0 := by omega
    simp [hi0]
  omega

/-- The star increasing tree on `n ≥ 1` vertices (every nonzero vertex has parent `0`). -/
def IncreasingTree.star {n : ℕ} (hn : 1 ≤ n) : IncreasingTree n where
  hn := hn
  parent := fun _ => ⟨0, hn⟩
  parent_zero := rfl
  parent_lt := fun _ hi => hi

theorem IncreasingTree.height_star_le {n : ℕ} (hn : 1 ≤ n) :
    (IncreasingTree.star hn).height ≤ 1 := by
  rw [IncreasingTree.height_le_iff]
  intro i
  by_cases h0 : i.val = 0
  · have hi : i = ⟨0, hn⟩ := Fin.ext h0
    subst hi; rw [IncreasingTree.depth_zero]; omega
  · rw [IncreasingTree.depth_of_pos _ (Nat.pos_of_ne_zero h0)]
    change (IncreasingTree.star hn).depth ⟨0, hn⟩ + 1 ≤ 1
    rw [IncreasingTree.depth_zero]

/-- Minimum cost `C(n, h) ∈ ℕ∞` of an increasing tree on `n` vertices with height at most `h`
(`⊤` when no such tree exists, e.g. `n ≥ 2` and `h = 0`). -/
noncomputable def minTreeCost (n h : ℕ) : ENat := by
  classical
  exact if hex : ∃ T : IncreasingTree n, T.height ≤ h then
    ((Nat.find (p := fun c => ∃ T : IncreasingTree n, T.height ≤ h ∧ T.cost = c)
      (let ⟨T, hT⟩ := hex; ⟨T.cost, T, hT, rfl⟩) : ℕ) : ENat)
  else ⊤

theorem minTreeCost_le {n h : ℕ} (T : IncreasingTree n) (hT : T.height ≤ h) :
    minTreeCost n h ≤ (T.cost : ENat) := by
  classical
  unfold minTreeCost
  have hex : ∃ T' : IncreasingTree n, T'.height ≤ h := ⟨T, hT⟩
  simp only [hex, ↓reduceDIte]
  exact_mod_cast Nat.find_min' (p := fun c => ∃ T' : IncreasingTree n, T'.height ≤ h ∧ T'.cost = c)
    (let ⟨T', hT'⟩ := hex; ⟨T'.cost, T', hT', rfl⟩) ⟨T, hT, rfl⟩

theorem le_minTreeCost {n h : ℕ} {x : ENat}
    (hx : ∀ T : IncreasingTree n, T.height ≤ h → x ≤ (T.cost : ENat)) :
    x ≤ minTreeCost n h := by
  classical
  unfold minTreeCost
  split_ifs with hex
  · obtain ⟨T, hT, hcost⟩ :=
      Nat.find_spec (p := fun c => ∃ T : IncreasingTree n, T.height ≤ h ∧ T.cost = c)
        (let ⟨T, hT⟩ := hex; ⟨T.cost, T, hT, rfl⟩)
    rw [← hcost]
    exact hx T hT
  · exact le_top

theorem exists_increasingTree_eq_minTreeCost {n h : ℕ} (hne : minTreeCost n h ≠ ⊤) :
    ∃ T : IncreasingTree n, T.height ≤ h ∧ (T.cost : ENat) = minTreeCost n h := by
  classical
  unfold minTreeCost at hne ⊢
  split_ifs at hne ⊢ with hex
  · obtain ⟨T, hT, hcost⟩ :=
      Nat.find_spec (p := fun c => ∃ T : IncreasingTree n, T.height ≤ h ∧ T.cost = c)
        (let ⟨T, hT⟩ := hex; ⟨T.cost, T, hT, rfl⟩)
    exact ⟨T, hT, by exact_mod_cast hcost⟩
  · exact absurd rfl hne

theorem minTreeCost_one (h : ℕ) : minTreeCost 1 h = 0 := by
  apply le_antisymm
  · let T : IncreasingTree 1 := IncreasingTree.star le_rfl
    have hht : T.height ≤ h := by
      rw [IncreasingTree.height_le_iff]
      intro i
      have hi : i = ⟨0, Nat.zero_lt_one⟩ := Fin.ext (by omega)
      subst hi; rw [T.depth_zero]; exact Nat.zero_le _
    have hcost : T.cost = 0 := by simp [IncreasingTree.cost, T, IncreasingTree.star]
    have hle := minTreeCost_le T hht
    rwa [hcost] at hle
  · exact OrderBot.bot_le _

theorem minTreeCost_zero_of_two_le {n : ℕ} (hn : 2 ≤ n) : minTreeCost n 0 = ⊤ := by
  classical
  unfold minTreeCost
  have hno : ¬ ∃ T : IncreasingTree n, T.height ≤ 0 := by
    rintro ⟨T, hT⟩
    have h1 : T.depth ⟨1, by omega⟩ ≤ 0 := (T.height_le_iff.mp hT) ⟨1, by omega⟩
    have h0 : T.depth ⟨1, by omega⟩ = 0 := by omega
    have := (T.depth_eq_zero_iff ⟨1, by omega⟩).mp h0
    simp at this
  simp only [hno, ↓reduceDIte]

theorem minTreeCost_ne_top_of_pos {n h : ℕ} (hn : 1 ≤ n) (hh : 1 ≤ h) :
    minTreeCost n h ≠ ⊤ := by
  have hle := minTreeCost_le (IncreasingTree.star hn)
    ((IncreasingTree.height_star_le hn).trans hh)
  intro htop
  rw [htop] at hle
  exact WithTop.top_ne_coe (le_antisymm hle le_top)

/-- Monotonicity of `C(n, h)` in `n`: `C(n, h) ≤ C(n + 1, h)` for `n ≥ 1` (`main.tex` L927). -/
theorem minTreeCost_mono_left {n h : ℕ} (hn : 1 ≤ n) :
    minTreeCost n h ≤ minTreeCost (n + 1) h := by
  refine le_minTreeCost fun T hT => ?_
  let T' : IncreasingTree n := {
    hn := hn
    parent := fun i => ⟨(T.parent ⟨i.val, by omega⟩).val, by
      by_cases h0 : i.val = 0
      · have heq : (⟨i.val, by omega⟩ : Fin (n + 1)) = ⟨0, T.hn⟩ := Fin.ext h0
        rw [heq, T.parent_zero]
        exact hn
      · have := T.parent_lt ⟨i.val, by omega⟩ (Nat.pos_of_ne_zero h0); omega⟩
    parent_zero := by ext; simpa using congrArg Fin.val T.parent_zero
    parent_lt := fun i hi => T.parent_lt ⟨i.val, by omega⟩ hi
  }
  have hdep : ∀ k (hk : k < n), T'.depth ⟨k, hk⟩ = T.depth ⟨k, by omega⟩ := by
    intro k
    induction k using Nat.strongRecOn with
    | ind k ih =>
      intro hk
      by_cases h0 : k = 0
      · subst h0; rw [T'.depth_zero, T.depth_zero]
      · rw [T'.depth_of_pos (Nat.pos_of_ne_zero h0), T.depth_of_pos (Nat.pos_of_ne_zero h0)]
        have hlt := T.parent_lt ⟨k, by omega⟩ (Nat.pos_of_ne_zero h0)
        have hpar : (T'.parent ⟨k, hk⟩).val = (T.parent ⟨k, by omega⟩).val := rfl
        have hih := ih (T.parent ⟨k, by omega⟩).val hlt (by omega)
        have h1 : T'.parent ⟨k, hk⟩ = ⟨(T.parent ⟨k, by omega⟩).val, by omega⟩ := Fin.ext rfl
        rw [h1, hih]
  have hht' : T'.height ≤ h := by
    rw [IncreasingTree.height_le_iff]
    intro i
    rw [show i = ⟨i.val, i.isLt⟩ from rfl, hdep i.val i.isLt]
    exact T.height_le_iff.mp hT ⟨i.val, by omega⟩
  have hcost' : T'.cost ≤ T.cost := by
    unfold IncreasingTree.cost
    rw [Fin.sum_univ_castSucc]
    exact Nat.le_add_right _ _
  exact (minTreeCost_le T' hht').trans (by exact_mod_cast hcost')

/-- Monotonicity of `C(n, h)` in `n`: `C(n₁, h) ≤ C(n₂, h)` for `1 ≤ n₁ ≤ n₂`. -/
theorem minTreeCost_mono_left_le {n₁ n₂ h : ℕ} (hn₁ : 1 ≤ n₁) (hle : n₁ ≤ n₂) :
    minTreeCost n₁ h ≤ minTreeCost n₂ h := by
  induction n₂ with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hle with rfl | hlt
    · exact le_rfl
    · exact (ih (by omega)).trans (minTreeCost_mono_left (by omega))

/-- Antitonicity of `C(n, h)` in `h`: `C(n, h₂) ≤ C(n, h₁)` for `h₁ ≤ h₂` (`main.tex` L927). -/
theorem minTreeCost_antitone_right {n h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) :
    minTreeCost n h₂ ≤ minTreeCost n h₁ :=
  le_minTreeCost fun T hT => minTreeCost_le T (hT.trans hle)

end IncreasingTreeDefs

/-! ## Recurrence and Cost Lower Bounds

Proves `lem:recursive_tree_recurrence`, `lem:recursive_tree_bound`, and
`thm:recursive_tree_cost_bound`. -/

section TreeCostBounds

/-- **Lemma `lem:recursive_tree_recurrence`** (`main.tex` lines 930--983):
For every `h ≥ 1` and `r ≥ 2`,
`C(r, h) = min_{1 ≤ k < r} (C(k, h) + k + C(r - k, h - 1))`. -/
theorem recursive_tree_recurrence {r h : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) :
    minTreeCost r h =
      (Finset.Ico 1 r).inf' ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
        (fun k => minTreeCost k h + (k : ENat) + minTreeCost (r - k) (h - 1)) := by
  have hne_Ico : (Finset.Ico 1 r).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  apply le_antisymm
  · -- Direction `≤`: glue minimizers `T_L` (size `k`, height `≤ h`) and
    -- `T_R` (size `r - k`, height `≤ h - 1`).
    refine Finset.le_inf' _ _ fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    by_cases htopR : minTreeCost (r - k) (h - 1) = ⊤
    · simp [htopR]
    · have hneL : minTreeCost k h ≠ ⊤ := minTreeCost_ne_top_of_pos hk.1 hh
      obtain ⟨TL, hTL_ht, hTL_cost⟩ := exists_increasingTree_eq_minTreeCost hneL
      obtain ⟨TR, hTR_ht, hTR_cost⟩ := exists_increasingTree_eq_minTreeCost htopR
      let T : IncreasingTree r := {
        hn := by omega
        parent := fun x =>
          if hxk : x.val < k then
            ⟨(TL.parent ⟨x.val, hxk⟩).val, by have := (TL.parent ⟨x.val, hxk⟩).isLt; omega⟩
          else if hxeq : x.val = k then
            ⟨0, by omega⟩
          else
            ⟨k + (TR.parent ⟨x.val - k, by omega⟩).val, by
              have := (TR.parent ⟨x.val - k, by omega⟩).isLt; omega⟩
        parent_zero := by
          ext
          have h0k : 0 < k := hk.1
          simp [h0k, TL.parent_zero]
        parent_lt := fun x hx => by
          split_ifs with hxk hxeq
          · exact TL.parent_lt ⟨x.val, hxk⟩ hx
          · exact hx
          · have hgt : 0 < x.val - k := by omega
            have := TR.parent_lt ⟨x.val - k, by omega⟩ hgt
            dsimp only at this ⊢
            omega
      }
      have hdep_L : ∀ i (hi : i < k), T.depth ⟨i, by omega⟩ = TL.depth ⟨i, hi⟩ := by
        intro i
        induction i using Nat.strongRecOn with
        | ind i ih =>
          intro hi
          by_cases h0 : i = 0
          · subst h0; rw [T.depth_zero, TL.depth_zero]
          · rw [T.depth_of_pos (Nat.pos_of_ne_zero h0), TL.depth_of_pos (Nat.pos_of_ne_zero h0)]
            have hpar : T.parent ⟨i, by omega⟩ = ⟨(TL.parent ⟨i, hi⟩).val, by
              have := (TL.parent ⟨i, hi⟩).isLt; omega⟩ := by
              ext; simp [T, hi]
            rw [hpar, ih _ (TL.parent_lt ⟨i, hi⟩ (Nat.pos_of_ne_zero h0)) (TL.parent ⟨i, hi⟩).isLt]
      have hdep_k : T.depth ⟨k, hk.2⟩ = 1 := by
        rw [T.depth_of_pos (show 0 < (⟨k, hk.2⟩ : Fin r).val from hk.1)]
        have hpar : T.parent ⟨k, hk.2⟩ = ⟨0, by omega⟩ := by ext; simp [T]
        rw [hpar, T.depth_zero]
      have hdep_R : ∀ j (hj : j < r - k), T.depth ⟨k + j, by omega⟩ = TR.depth ⟨j, hj⟩ + 1 := by
        intro j
        induction j using Nat.strongRecOn with
        | ind j ih =>
          intro hj
          by_cases h0 : j = 0
          · subst h0; simpa [TR.depth_zero] using hdep_k
          · rw [T.depth_of_pos (show 0 < (⟨k + j, by omega⟩ : Fin r).val by dsimp; omega),
              TR.depth_of_pos (Nat.pos_of_ne_zero h0)]
            have hpar : T.parent ⟨k + j, by omega⟩ =
                ⟨k + (TR.parent ⟨j, hj⟩).val, by
                  have := (TR.parent ⟨j, hj⟩).isLt; omega⟩ := by
              ext
              simp only [T]
              have h1 : ¬ k + j < k := by omega
              have h2 : ¬ k + j = k := by omega
              simp only [h1, h2, ↓reduceDIte, Nat.add_sub_cancel_left]
            rw [hpar, ih _ (TR.parent_lt ⟨j, hj⟩ (Nat.pos_of_ne_zero h0)) (TR.parent ⟨j, hj⟩).isLt]
      have hT_ht : T.height ≤ h := by
        rw [IncreasingTree.height_le_iff]
        intro x
        by_cases hxk : x.val < k
        · rw [show x = ⟨x.val, x.isLt⟩ from rfl, hdep_L x.val hxk]
          exact TL.height_le_iff.mp hTL_ht ⟨x.val, hxk⟩
        · have hx_eq : x = ⟨k + (x.val - k), by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hx_eq, hdep_R (x.val - k) (by omega)]
          have := TR.height_le_iff.mp hTR_ht ⟨x.val - k, by omega⟩
          omega
      have hT_cost : T.cost = TL.cost + k + TR.cost := by
        unfold IncreasingTree.cost
        -- Split `∑ x : Fin r` into `x < k` and `k ≤ x`.
        have hsum_split :
            ∑ x : Fin r, (x.val - (T.parent x).val) =
              (∑ x ∈ Finset.univ.filter (fun x : Fin r => x.val < k),
                (x.val - (T.parent x).val)) +
              (∑ x ∈ Finset.univ.filter (fun x : Fin r => ¬ x.val < k),
                (x.val - (T.parent x).val)) :=
          (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
        rw [hsum_split]
        have hL_eq : ∑ x ∈ Finset.univ.filter (fun x : Fin r => x.val < k),
            (x.val - (T.parent x).val) = ∑ i : Fin k, (i.val - (TL.parent i).val) := by
          refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro x₁ _ x₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro i _
            exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
          · intro x hx
            have hxk : x.val < k := (Finset.mem_filter.mp hx).2
            simp [T, hxk]
        have hR_eq : ∑ x ∈ Finset.univ.filter (fun x : Fin r => ¬ x.val < k),
            (x.val - (T.parent x).val) = k + ∑ j : Fin (r - k), (j.val - (TR.parent j).val) := by
          have hk_mem : (⟨k, hk.2⟩ : Fin r) ∈
              Finset.univ.filter (fun x : Fin r => ¬ x.val < k) := by
            simp
          rw [← Finset.add_sum_erase _ _ hk_mem]
          have hk_term : (⟨k, hk.2⟩ : Fin r).val - (T.parent ⟨k, hk.2⟩).val = k := by
            simp [T]
          rw [hk_term]
          congr 1
          have h0_term : ∑ j : Fin (r - k), (j.val - (TR.parent j).val) =
              ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (r - k)),
                (j.val - (TR.parent j).val) := by
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (r - k)))]
            simp
          rw [h0_term]
          refine Finset.sum_bij (fun x hx => ⟨x.val - k, by omega⟩) ?_ ?_ ?_ ?_
          · intro x hx
            rw [Finset.mem_erase, Finset.mem_filter] at hx
            rw [Finset.mem_erase]
            refine ⟨?_, Finset.mem_univ _⟩
            intro h0
            apply hx.1
            have : x.val - k = 0 := by simpa using congrArg Fin.val h0
            exact Fin.ext (by dsimp; omega)
          · intro x₁ hx₁ x₂ hx₂ h
            rw [Finset.mem_erase, Finset.mem_filter] at hx₁ hx₂
            have : x₁.val - k = x₂.val - k := by simpa using congrArg Fin.val h
            exact Fin.ext (by omega)
          · intro j hj
            rw [Finset.mem_erase] at hj
            have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h0 => hj.1 (Fin.ext h0))
            refine ⟨⟨k + j.val, by omega⟩, ?_, Fin.ext (by simp)⟩
            rw [Finset.mem_erase, Finset.mem_filter]
            exact ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
              Finset.mem_univ _, by dsimp; omega⟩
          · intro x hx
            rw [Finset.mem_erase, Finset.mem_filter] at hx
            have hxk : ¬ x.val < k := hx.2.2
            have hneq : x.val ≠ k := fun h => hx.1 (Fin.ext h)
            simp only [T, hxk, hneq, ↓reduceDIte]
            omega
        rw [hL_eq, hR_eq, Nat.add_assoc]
      have hle := minTreeCost_le T hT_ht
      rw [hT_cost, Nat.cast_add, Nat.cast_add, hTL_cost, hTR_cost] at hle
      exact hle
  · -- Direction `≥`: take a minimizer `T`, re-parent `J` to largest child `k` of `0`, and split.
    obtain ⟨T, hT_ht, hT_cost⟩ :=
      exists_increasingTree_eq_minTreeCost (minTreeCost_ne_top_of_pos (n := r) (by omega) hh)
    set children0 := Finset.univ.filter (fun i : Fin r => 0 < i.val ∧ (T.parent i).val = 0)
    have h1_mem : (⟨1, by omega⟩ : Fin r) ∈ children0 := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, by simp, ?_⟩
      have := T.parent_lt ⟨1, by omega⟩ (by simp)
      dsimp only at this
      omega
    have hch_ne : children0.Nonempty := ⟨⟨1, by omega⟩, h1_mem⟩
    set kFin := children0.max' hch_ne
    set k := kFin.val
    have hk_mem_ch : kFin ∈ children0 := Finset.max'_mem children0 hch_ne
    rw [Finset.mem_filter] at hk_mem_ch
    have hk1 : 1 ≤ k := hk_mem_ch.2.1
    have hkr : k < r := kFin.isLt
    have hk_par0 : (T.parent kFin).val = 0 := hk_mem_ch.2.2
    have hk_max : ∀ j : Fin r, k < j.val → 0 < (T.parent j).val := by
      intro j hj
      by_contra h0
      have hj_mem : j ∈ children0 := by
        rw [Finset.mem_filter]
        exact ⟨Finset.mem_univ _, by omega, by omega⟩
      have hle := Finset.le_max' children0 j hj_mem
      have : j.val ≤ k := hle
      omega
    -- Construct modified tree `T'` where every `j ∈ J` (`k < j ∧ parent j < k`) is
    -- re-parented to `k`.
    let T' : IncreasingTree r := {
      hn := T.hn
      parent := fun x => if k < x.val ∧ (T.parent x).val < k then kFin else T.parent x
      parent_zero := by
        have hnot : ¬ (k < 0 ∧ (T.parent ⟨0, T.hn⟩).val < k) := by omega
        simp only [T.parent_zero, show ¬ (k < 0) by omega, false_and, ↓reduceIte]
      parent_lt := fun x hx => by
        split_ifs with hJ
        · exact hJ.1
        · exact T.parent_lt x hx
    }
    have hT'_par_k : T'.parent kFin = T.parent kFin := by
      simp [T', k]
    have hT'_dep_k : T'.depth kFin = 1 := by
      rw [T'.depth_of_pos (by omega), hT'_par_k]
      have hp0 : T.parent kFin = ⟨0, T.hn⟩ := Fin.ext hk_par0
      rw [hp0, T'.depth_zero]
    have hT'_dep_le : ∀ x : Fin r, T'.depth x ≤ T.depth x := by
      intro x
      obtain ⟨xv, hxv⟩ := x
      induction xv using Nat.strongRecOn with
      | ind xv ih =>
        by_cases h0 : xv = 0
        · subst h0; rw [T'.depth_zero, T.depth_zero]
        · rw [T'.depth_of_pos (Nat.pos_of_ne_zero h0), T.depth_of_pos (Nat.pos_of_ne_zero h0)]
          by_cases hJ : k < xv ∧ (T.parent ⟨xv, hxv⟩).val < k
          · have hpar' : T'.parent ⟨xv, hxv⟩ = kFin := by simp [T', hJ]
            rw [hpar', hT'_dep_k]
            have hpar_pos : 0 < (T.parent ⟨xv, hxv⟩).val := hk_max ⟨xv, hxv⟩ hJ.1
            have hdep_pos : 1 ≤ T.depth (T.parent ⟨xv, hxv⟩) := by
              rw [T.depth_of_pos hpar_pos]; omega
            omega
          · have hpar' : T'.parent ⟨xv, hxv⟩ = T.parent ⟨xv, hxv⟩ := by simp [T', hJ]
            rw [hpar']
            have hlt := T.parent_lt ⟨xv, hxv⟩ (Nat.pos_of_ne_zero h0)
            exact Nat.succ_le_succ (ih _ hlt (T.parent ⟨xv, hxv⟩).isLt)
    have hT'_ht : T'.height ≤ h := by
      rw [IncreasingTree.height_le_iff]
      intro x
      exact (hT'_dep_le x).trans (T.height_le_iff.mp hT_ht x)
    have hT'_cost_le : T'.cost ≤ T.cost := by
      unfold IncreasingTree.cost
      refine Finset.sum_le_sum fun x _ => ?_
      dsimp only [T']
      split_ifs with hJ
      · omega
      · exact le_rfl
    -- Split `T'` into `TL : IncreasingTree k` and `TR : IncreasingTree (r - k)`.
    let TL : IncreasingTree k := {
      hn := hk1
      parent := fun i => ⟨(T'.parent ⟨i.val, by omega⟩).val, by
        by_cases h0 : i.val = 0
        · have : (⟨i.val, by omega⟩ : Fin r) = ⟨0, T'.hn⟩ := Fin.ext h0
          rw [this, T'.parent_zero]; exact hk1
        · have := T'.parent_lt ⟨i.val, by omega⟩ (Nat.pos_of_ne_zero h0)
          dsimp only at this; omega⟩
      parent_zero := by ext; simpa using congrArg Fin.val T'.parent_zero
      parent_lt := fun i hi => T'.parent_lt ⟨i.val, by omega⟩ hi
    }
    have hT'_ge_k : ∀ x : Fin r, k < x.val → k ≤ (T'.parent x).val := by
      intro x hx
      dsimp only [T']
      split_ifs with hJ
      · exact le_rfl
      · omega
    let TR : IncreasingTree (r - k) := {
      hn := by omega
      parent := fun j =>
        if h0 : j.val = 0 then ⟨0, by omega⟩
        else ⟨(T'.parent ⟨k + j.val, by omega⟩).val - k, by
          have := T'.parent_lt ⟨k + j.val, by omega⟩ (by dsimp; omega)
          dsimp only at this; omega⟩
      parent_zero := by simp
      parent_lt := fun j hj => by
        have hne0 : j.val ≠ 0 := by omega
        simp only [hne0, ↓reduceDIte]
        have hlt := T'.parent_lt ⟨k + j.val, by omega⟩ (by dsimp; omega)
        have hge := hT'_ge_k ⟨k + j.val, by omega⟩ (by dsimp; omega)
        dsimp only at hlt hge ⊢
        omega
    }
    have hdep_L : ∀ i (hi : i < k), TL.depth ⟨i, hi⟩ = T'.depth ⟨i, by omega⟩ := by
      intro i
      induction i using Nat.strongRecOn with
      | ind i ih =>
        intro hi
        by_cases h0 : i = 0
        · subst h0; rw [TL.depth_zero, T'.depth_zero]
        · rw [TL.depth_of_pos (Nat.pos_of_ne_zero h0), T'.depth_of_pos (Nat.pos_of_ne_zero h0)]
          have hlt := T'.parent_lt ⟨i, by omega⟩ (Nat.pos_of_ne_zero h0)
          dsimp only at hlt
          have hih := ih _ hlt (by omega)
          have heq1 : TL.parent ⟨i, hi⟩ = ⟨(T'.parent ⟨i, by omega⟩).val, by omega⟩ := Fin.ext rfl
          rw [heq1, hih]
    have hdep_R : ∀ j (hj : j < r - k), TR.depth ⟨j, hj⟩ + 1 = T'.depth ⟨k + j, by omega⟩ := by
      intro j
      induction j using Nat.strongRecOn with
      | ind j ih =>
        intro hj
        by_cases h0 : j = 0
        · subst h0; simpa [TR.depth_zero] using hT'_dep_k.symm
        · rw [TR.depth_of_pos (Nat.pos_of_ne_zero h0),
            T'.depth_of_pos (show 0 < (⟨k + j, by omega⟩ : Fin r).val by dsimp; omega)]
          have hlt := T'.parent_lt ⟨k + j, by omega⟩ (by dsimp; omega)
          have hge := hT'_ge_k ⟨k + j, by omega⟩ (by dsimp; omega)
          dsimp only at hlt hge
          have hpar_R : TR.parent ⟨j, hj⟩ = ⟨(T'.parent ⟨k + j, by omega⟩).val - k, by omega⟩ := by
            ext; simp [TR, h0]
          rw [hpar_R, ih _ (by omega) (by omega)]
          have hfin : (⟨k + ((T'.parent ⟨k + j, by omega⟩).val - k), by omega⟩ : Fin r) =
              T'.parent ⟨k + j, by omega⟩ := Fin.ext (by dsimp; omega)
          rw [hfin]
    have hTL_ht : TL.height ≤ h := by
      rw [IncreasingTree.height_le_iff]
      intro i
      rw [show i = ⟨i.val, i.isLt⟩ from rfl, hdep_L i.val i.isLt]
      exact T'.height_le_iff.mp hT'_ht ⟨i.val, by omega⟩
    have hTR_ht : TR.height ≤ h - 1 := by
      rw [IncreasingTree.height_le_iff]
      intro j
      have h1 := hdep_R j.val j.isLt
      have h2 := T'.height_le_iff.mp hT'_ht ⟨k + j.val, by omega⟩
      have h3 : TR.depth j = TR.depth ⟨j.val, j.isLt⟩ := rfl
      omega
    have hT'_cost_eq : T'.cost = TL.cost + k + TR.cost := by
      unfold IncreasingTree.cost
      have hsum_split :
          ∑ x : Fin r, (x.val - (T'.parent x).val) =
            (∑ x ∈ Finset.univ.filter (fun x : Fin r => x.val < k),
              (x.val - (T'.parent x).val)) +
            (∑ x ∈ Finset.univ.filter (fun x : Fin r => ¬ x.val < k),
              (x.val - (T'.parent x).val)) :=
        (Finset.sum_filter_add_sum_filter_not Finset.univ _ _).symm
      rw [hsum_split]
      have hL_eq : ∑ x ∈ Finset.univ.filter (fun x : Fin r => x.val < k),
          (x.val - (T'.parent x).val) = ∑ i : Fin k, (i.val - (TL.parent i).val) := by
        refine Finset.sum_bij (fun x hx => ⟨x.val, (Finset.mem_filter.mp hx).2⟩) ?_ ?_ ?_ ?_
        · intro _ _; exact Finset.mem_univ _
        · intro x₁ _ x₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
        · intro i _
          exact ⟨⟨i.val, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.isLt⟩, rfl⟩
        · intro _ _; rfl
      have hR_eq : ∑ x ∈ Finset.univ.filter (fun x : Fin r => ¬ x.val < k),
          (x.val - (T'.parent x).val) = k + ∑ j : Fin (r - k), (j.val - (TR.parent j).val) := by
        have hk_mem : kFin ∈ Finset.univ.filter (fun x : Fin r => ¬ x.val < k) := by simp [k]
        rw [← Finset.add_sum_erase _ _ hk_mem]
        have hk_term : kFin.val - (T'.parent kFin).val = k := by
          rw [hT'_par_k, hk_par0]; simp [k]
        rw [hk_term]
        congr 1
        have h0_term : ∑ j : Fin (r - k), (j.val - (TR.parent j).val) =
            ∑ j ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin (r - k)),
              (j.val - (TR.parent j).val) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin (r - k)))]
          simp
        rw [h0_term]
        refine Finset.sum_bij (fun x hx => ⟨x.val - k, by omega⟩) ?_ ?_ ?_ ?_
        · intro x hx
          rw [Finset.mem_erase, Finset.mem_filter] at hx
          rw [Finset.mem_erase]
          refine ⟨?_, Finset.mem_univ _⟩
          intro h0
          apply hx.1
          have : x.val - k = 0 := by simpa using congrArg Fin.val h0
          exact Fin.ext (by omega)
        · intro x₁ hx₁ x₂ hx₂ h
          rw [Finset.mem_erase, Finset.mem_filter] at hx₁ hx₂
          have : x₁.val - k = x₂.val - k := by simpa using congrArg Fin.val h
          exact Fin.ext (by omega)
        · intro j hj
          rw [Finset.mem_erase] at hj
          have hj_pos : 0 < j.val := Nat.pos_of_ne_zero (fun h0 => hj.1 (Fin.ext h0))
          refine ⟨⟨k + j.val, by omega⟩, ?_, Fin.ext (by simp)⟩
          rw [Finset.mem_erase, Finset.mem_filter]
          exact ⟨fun h => by have := congrArg Fin.val h; dsimp only at this; omega,
            Finset.mem_univ _, by dsimp; omega⟩
        · intro x hx
          rw [Finset.mem_erase, Finset.mem_filter] at hx
          have hxgt : k < x.val := by
            have hne : x.val ≠ k := fun h => hx.1 (Fin.ext h)
            omega
          have hge := hT'_ge_k x hxgt
          have hne0 : x.val - k ≠ 0 := by omega
          have hfin : (⟨k + (x.val - k), by omega⟩ : Fin r) = x := Fin.ext (by dsimp; omega)
          simp only [TR, hne0, ↓reduceDIte, hfin]
          omega
      rw [hL_eq, hR_eq, Nat.add_assoc]
    have hinf_le :
        (Finset.Ico 1 r).inf' hne_Ico
          (fun k' => minTreeCost k' h + (k' : ENat) + minTreeCost (r - k') (h - 1)) ≤
          minTreeCost k h + (k : ENat) + minTreeCost (r - k) (h - 1) :=
      Finset.inf'_le _ (Finset.mem_Ico.mpr ⟨hk1, hkr⟩)
    calc
      (Finset.Ico 1 r).inf' hne_Ico
          (fun k' => minTreeCost k' h + (k' : ENat) + minTreeCost (r - k') (h - 1))
        ≤ minTreeCost k h + (k : ENat) + minTreeCost (r - k) (h - 1) := hinf_le
      _ ≤ (TL.cost : ENat) + (k : ENat) + (TR.cost : ENat) :=
          add_le_add (add_le_add (minTreeCost_le TL hTL_ht) le_rfl) (minTreeCost_le TR hTR_ht)
      _ = (T'.cost : ENat) := by rw [hT'_cost_eq]; push_cast; rfl
      _ ≤ (T.cost : ENat) := by exact_mod_cast hT'_cost_le
      _ = minTreeCost r h := hT_cost

/-- **Lemma `lem:recursive_tree_bound`** (`main.tex` lines 986--1013), stated cleanly in `ENat`
without subtraction: for all `h, q ≥ 0` and `r ≥ 1`,
`q * r ≤ C(r, h) + q * (h + 1) ^ q` (equivalently `C(r, h) ≥ q * (r - (h + 1) ^ q)`). -/
theorem recursive_tree_bound {r h q : ℕ} (hr : 1 ≤ r) :
    ((q * r : ℕ) : ENat) ≤ minTreeCost r h + ((q * (h + 1) ^ q : ℕ) : ENat) := by
  -- Strong induction on `s = q + h`.
  suffices ∀ s r h q, q + h = s → 1 ≤ r →
      ((q * r : ℕ) : ENat) ≤ minTreeCost r h + ((q * (h + 1) ^ q : ℕ) : ENat) from
    this (q + h) r h q rfl hr
  intro s
  induction s using Nat.strongRecOn with
  | ind s ih =>
    intro r h q hs hr
    by_cases hr1 : r = 1
    · subst hr1
      have h1 : 1 ≤ (h + 1) ^ q := Nat.one_le_pow q (h + 1) (by omega)
      have hnat : q * 1 ≤ q * (h + 1) ^ q := Nat.mul_le_mul_left q h1
      calc
        ((q * 1 : ℕ) : ENat) ≤ ((q * (h + 1) ^ q : ℕ) : ENat) := by exact_mod_cast hnat
        _ ≤ minTreeCost 1 h + ((q * (h + 1) ^ q : ℕ) : ENat) := le_add_self
    · by_cases hq0 : q = 0
      · subst hq0; simp
      · by_cases hh0 : h = 0
        · subst hh0
          rw [minTreeCost_zero_of_two_le (by omega), top_add]
          exact le_top
        · -- Inductive step: `r ≥ 2`, `h ≥ 1`, `q ≥ 1`.
          rw [recursive_tree_recurrence (by omega) (by omega)]
          have hne_Ico : (Finset.Ico 1 r).Nonempty := ⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
          obtain ⟨k, hk_mem, hk_eq⟩ := Finset.exists_mem_eq_inf' hne_Ico
            (fun k' => minTreeCost k' h + (k' : ENat) + minTreeCost (r - k') (h - 1))
          rw [hk_eq]
          rw [Finset.mem_Ico] at hk_mem
          have ih1 := ih (q - 1 + h) (by omega) k h (q - 1) rfl hk_mem.1
          have ih2 := ih (q + (h - 1)) (by omega) (r - k) (h - 1) q rfl (by omega)
          rw [show h - 1 + 1 = h by omega] at ih2
          have hpow_le : h ^ q ≤ h * (h + 1) ^ (q - 1) := by
            conv_lhs => rw [show q = (q - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
            exact Nat.mul_le_mul_left h (Nat.pow_le_pow_left (by omega) (q - 1))
          have hterm_le : (q - 1) * (h + 1) ^ (q - 1) + q * h ^ q ≤ q * (h + 1) ^ q := by
            have h1 : (q - 1) * (h + 1) ^ (q - 1) + q * h ^ q ≤
                (q - 1) * (h + 1) ^ (q - 1) + q * (h * (h + 1) ^ (q - 1)) :=
              Nat.add_le_add_left (Nat.mul_le_mul_left q hpow_le) _
            have h2 : (q - 1) * (h + 1) ^ (q - 1) + q * (h * (h + 1) ^ (q - 1)) =
                (q - 1 + q * h) * (h + 1) ^ (q - 1) := by ring
            have h3 : q - 1 + q * h ≤ q * (h + 1) := by
              rw [Nat.mul_add, Nat.mul_one]; omega
            have h4 : q * (h + 1) * (h + 1) ^ (q - 1) = q * (h + 1) ^ q := by
              rw [Nat.mul_assoc]
              congr 1
              conv_rhs => rw [show q = (q - 1) + 1 by omega, Nat.pow_succ, Nat.mul_comm]
            exact h1.trans (h2.le.trans ((Nat.mul_le_mul_right _ h3).trans h4.le))
          have hqr : q * r = (q - 1) * k + k + q * (r - k) := by
            have h1 : (q - 1) * k + k = q * k := by
              conv_rhs => rw [show q = (q - 1) + 1 by omega, Nat.add_mul, Nat.one_mul]
            rw [h1, ← Nat.mul_add, Nat.add_sub_of_le hk_mem.2.le]
          calc
            ((q * r : ℕ) : ENat)
              = (((q - 1) * k : ℕ) : ENat) + (k : ENat) + ((q * (r - k) : ℕ) : ENat) := by
                  rw [hqr]; push_cast; rfl
            _ ≤ (minTreeCost k h + (((q - 1) * (h + 1) ^ (q - 1) : ℕ) : ENat)) + (k : ENat) +
                  (minTreeCost (r - k) (h - 1) + ((q * h ^ q : ℕ) : ENat)) :=
                  add_le_add (add_le_add ih1 le_rfl) ih2
            _ = (minTreeCost k h + (k : ENat) + minTreeCost (r - k) (h - 1)) +
                  (((q - 1) * (h + 1) ^ (q - 1) + q * h ^ q : ℕ) : ENat) := by
                  push_cast; ac_rfl
            _ ≤ (minTreeCost k h + (k : ENat) + minTreeCost (r - k) (h - 1)) +
                  ((q * (h + 1) ^ q : ℕ) : ENat) :=
                  add_le_add le_rfl (by exact_mod_cast hterm_le)

/-- Integer form of Lemma `lem:recursive_tree_bound`: for any increasing tree `T` on `r` vertices
with height at most `h`, `q * (r - (h + 1) ^ q) ≤ T.cost`. -/
theorem recursive_tree_bound_int {r h q : ℕ} (T : IncreasingTree r) (hT : T.height ≤ h) :
    (q : ℤ) * ((r : ℤ) - ((h + 1 : ℤ) ^ q)) ≤ (T.cost : ℤ) := by
  have h1 := (recursive_tree_bound (r := r) (h := h) (q := q) T.hn).trans
    (add_le_add (minTreeCost_le T hT) le_rfl)
  have hnat : q * r ≤ T.cost + q * (h + 1) ^ q := by
    rw [← Nat.cast_add] at h1
    exact Nat.cast_le.mp h1
  have hz : (q : ℤ) * (r : ℤ) ≤ (T.cost : ℤ) + (q : ℤ) * ((h + 1 : ℤ) ^ q) := by
    exact_mod_cast hnat
  linarith

/-- Exact identity between `⌊log_{h+1}(r / 2)⌋` in `ℝ` and `Nat.log (h + 1) (r / 2)` for
all `r ≥ 2` and `h ≥ 1`. -/
theorem floor_log_div_two_eq_natLog {r h : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) :
    ⌊Real.log ((r : ℝ) / 2) / Real.log ((h : ℝ) + 1)⌋ = (Nat.log (h + 1) (r / 2) : ℤ) := by
  have hb2 : 2 ≤ h + 1 := by omega
  have hlogb_pos : 0 < Real.log ((h : ℝ) + 1) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < h + 1))
  have hr2_pos : 0 < r / 2 := by omega
  have hr2_real : (0 : ℝ) < (r : ℝ) / 2 := by positivity
  rw [Int.floor_eq_iff]
  constructor
  · rw [le_div_iff₀ hlogb_pos]
    have hpow : (h + 1) ^ Nat.log (h + 1) (r / 2) ≤ r / 2 := Nat.pow_log_le_self (h + 1) (by omega)
    have hpow_r : ((h : ℝ) + 1) ^ Nat.log (h + 1) (r / 2) ≤ (r : ℝ) / 2 := by
      have h2 : 2 * (h + 1) ^ Nat.log (h + 1) (r / 2) ≤ r := by omega
      have hcast : (2 : ℝ) * ((h : ℝ) + 1) ^ Nat.log (h + 1) (r / 2) ≤ (r : ℝ) := by
        exact_mod_cast h2
      linarith
    have hlog := Real.log_le_log (by positivity) hpow_r
    rw [Real.log_pow] at hlog
    simpa using hlog
  · rw [div_lt_iff₀ hlogb_pos]
    have hpow : r / 2 < (h + 1) ^ (Nat.log (h + 1) (r / 2) + 1) :=
      Nat.lt_pow_succ_log_self (by omega) (r / 2)
    have hpow_r : (r : ℝ) / 2 < ((h : ℝ) + 1) ^ (Nat.log (h + 1) (r / 2) + 1) := by
      have h2 : r < 2 * (h + 1) ^ (Nat.log (h + 1) (r / 2) + 1) := by omega
      have hcast : (r : ℝ) < (2 : ℝ) * ((h : ℝ) + 1) ^ (Nat.log (h + 1) (r / 2) + 1) := by
        exact_mod_cast h2
      linarith
    have hlog := Real.log_lt_log hr2_real hpow_r
    rw [Real.log_pow] at hlog
    push_cast at hlog ⊢
    exact hlog

/-- **Theorem `thm:recursive_tree_cost_bound`** (`main.tex` lines 1016--1025):
For all integers `r ≥ 2` and `h ≥ 1`, and every increasing tree `T` on `r` vertices with height
at most `h`, `T.cost ≥ (r / 2) * ⌊log_{h + 1}(r / 2)⌋` (and equivalently for `C(r, h)`). -/
theorem recursive_tree_cost_bound {r h : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h)
    (T : IncreasingTree r) (hT : T.height ≤ h) :
    ((r : ℝ) / 2) * (⌊Real.log ((r : ℝ) / 2) / Real.log ((h : ℝ) + 1)⌋ : ℝ) ≤ (T.cost : ℝ) := by
  rw [floor_log_div_two_eq_natLog hr hh]
  set q := Nat.log (h + 1) (r / 2)
  have hpow : (h + 1) ^ q ≤ r / 2 := Nat.pow_log_le_self (h + 1) (by omega)
  have hbound := recursive_tree_bound_int (q := q) T hT
  have hbound_r : (q : ℝ) * ((r : ℝ) - ((h : ℝ) + 1) ^ q) ≤ (T.cost : ℝ) := by
    exact_mod_cast hbound
  have hpow_r : ((h : ℝ) + 1) ^ q ≤ (r : ℝ) / 2 := by
    have h2 : 2 * (h + 1) ^ q ≤ r := by omega
    have hcast : (2 : ℝ) * ((h : ℝ) + 1) ^ q ≤ (r : ℝ) := by exact_mod_cast h2
    linarith
  have hq_nn : (0 : ℝ) ≤ (q : ℝ) := Nat.cast_nonneg q
  have hstep : ((r : ℝ) / 2) * (q : ℝ) ≤ (q : ℝ) * ((r : ℝ) - ((h : ℝ) + 1) ^ q) := by nlinarith
  simpa using hstep.trans hbound_r

/-- `minTreeCost` form of Theorem `thm:recursive_tree_cost_bound`:
`((r : ℝ) / 2) * ⌊log_{h + 1}(r / 2)⌋ ≤ ((minTreeCost r h).toNat : ℝ)`. -/
theorem minTreeCost_cost_bound {r h : ℕ} (hr : 2 ≤ r) (hh : 1 ≤ h) :
    ((r : ℝ) / 2) * (⌊Real.log ((r : ℝ) / 2) / Real.log ((h : ℝ) + 1)⌋ : ℝ) ≤
      ((minTreeCost r h).toNat : ℝ) := by
  obtain ⟨T, hT, hcost⟩ :=
    exists_increasingTree_eq_minTreeCost (minTreeCost_ne_top_of_pos (n := r) (by omega) hh)
  have hto : (minTreeCost r h).toNat = T.cost := by
    rw [← hcost, ENat.toNat_natCast]
  rw [hto]
  exact recursive_tree_cost_bound hr hh T hT

end TreeCostBounds

end Papers.arxiv_2608_03351
