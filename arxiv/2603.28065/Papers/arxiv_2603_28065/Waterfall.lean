module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergio Muñiz Subiñas, Alejandro Mata Ali,
   Jorge Martínez Martín, Miguel Franco Hernando, Javier Sedano, Ángel Miguel García-Vico,
   "Quantum-inspired Tensor Network for QUBO, QUDO and Tensor QUDO Problems with k-neighbors",
   arXiv:2603.28065, https://arxiv.org/abs/2603.28065. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Probability.Independence.Basic
public import Papers.arxiv_2603_28065.Defs
public import Papers.arxiv_2603_28065.MatrixMethod
public import Papers.arxiv_2603_28065.MeLoCoToN
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2603_28065.Complexity

/-!
# Waterfall Method, Cascading Determination, Subproblem Reduction, and Probability Decay

Formalizes Section 4 (`main.tex:378-465`) and Section 5.2 (`main.tex:562-571`) of
`arXiv:2603.28065`.

## Main definitions

* `IsWaterfallTable`: predicate characterizing valid precomputed waterfall decision tables
  `Y_m : WindowState k d → Fin d` (`T = d^k` combinations, `main.tex:444`).
* `waterfallRolloutFrom`, `waterfallRollout`: forward table-lookup extraction (`main.tex:444`).
* `ReducedSliceConstant`: the reduced-slice constancy condition on `Y_m, ..., Y_{m+k-1}`
  activating the $k$-neighbors waterfall cascade (`main.tex:457`).
* `reducedPrefixQhat`, `fixedSuffixCost`: reduced `m`-variable $k$-neighbors T-QUDO obtained
  after fixing a cascaded suffix (`main.tex:446, 563`).
* `windowIndex`: base-`d` encoding of `WindowState k d` into `{0, ..., d^k - 1}`.

## Main results

* `exists_isWaterfallTable`: existence of valid waterfall decision tables (`d > 0`).
* `waterfallRollout_maximizes_condMarginalWeight` and `waterfallRollout_optimal_of_large_tau`:
  forward waterfall lookup matches sequential MeLoCoToN reuse and yields a global minimizer
  for sufficiently large `τ` (`main.tex:444`).
* `waterfall_constant_table_fixes_var`, `waterfall_cascade_one_neighbor`, and
  `waterfall_cascade_k_neighbors`: constant-table fixing, 1-neighbor cascade, and general
  $k$-neighbors reduced-slice cascade independence (`main.tex:446, 457`).
* `card_reducedSlice` and `sum_card_reducedSlice_le`: exact component count `d^{k-r}` per
  slice and total constrained count `≤ 2 d^k` (`Θ(d^k)`, `main.tex:457`).
* `waterfall_subproblem_reduction`: exact cost reduction to an `m`-variable subproblem once
  a suffix is cascaded (`main.tex:446, 563`).
* `waterfall_cascade_prob_decay`: `p^k` joint cascade probability under independent uniform
  table events (`main.tex:457`).
* `windowIndex_lt` and `waterfall_pseudocode_index_overflow`: base-`d` index range `d^k` vs.
  the off-by-one upper bound `k` in `main.tex:451`.
* `waterfall_cascade_nonvacuity`: concrete non-degenerate 3-variable QUDO witness triggering
  a genuine waterfall cascade.
-/

public section

namespace Papers.arxiv_2603_28065

open scoped BigOperators
open MeasureTheory ProbabilityTheory

/-! ### Waterfall Decision Tables and Forward Rollout -/

/-- A family of precomputed waterfall decision tables `Y_m : WindowState k d → Fin d` is valid
when for every variable `m` and every preceding $k$-variable configuration `u` (`T = d^k`),
`Y m u` maximizes the local score `reuseScore hk Qhat τ m.isLt u` (`main.tex:444-454`). -/
def IsWaterfallTable {n d k : ℕ} (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ)
    (Y : (m : Fin n) → WindowState k d → Fin d) : Prop :=
  ∀ (m : Fin n) (u : WindowState k d) (z : Fin d),
    reuseScore hk Qhat τ m.isLt u z ≤ reuseScore hk Qhat τ m.isLt u (Y m u)

/-- Characterization of `IsWaterfallTable`. -/
theorem isWaterfallTable_iff {n d k : ℕ} {hk : 1 ≤ k}
    {Qhat : Fin n → Fin n → Fin d → Fin d → ℝ} {τ : ℝ}
    {Y : (m : Fin n) → WindowState k d → Fin d} :
    IsWaterfallTable hk Qhat τ Y ↔
      ∀ (m : Fin n) (u : WindowState k d) (z : Fin d),
        reuseScore hk Qhat τ m.isLt u z ≤ reuseScore hk Qhat τ m.isLt u (Y m u) := by rfl

/-- Whenever `d > 0`, a valid waterfall decision table exists. -/
theorem exists_isWaterfallTable {n d k : ℕ} [NeZero d] (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ) :
    ∃ Y : (m : Fin n) → WindowState k d → Fin d, IsWaterfallTable hk Qhat τ Y := by
  have hne : (Finset.univ : Finset (Fin d)).Nonempty := ⟨0, Finset.mem_univ _⟩
  have hex : ∀ (m : Fin n) (u : WindowState k d),
      ∃ zStar : Fin d, ∀ z : Fin d,
        reuseScore hk Qhat τ m.isLt u z ≤ reuseScore hk Qhat τ m.isLt u zStar := by
    intro m u
    obtain ⟨zStar, _, hz⟩ :=
      Finset.exists_max_image Finset.univ (reuseScore hk Qhat τ m.isLt u) hne
    exact ⟨zStar, fun z ↦ hz z (Finset.mem_univ z)⟩
  choose Y hY using hex
  exact ⟨Y, hY⟩

/-- Prefix extension helper appending one entry `z` to `pref : Fin m → Fin d`. -/
private def appendPref {d m : ℕ} (pref : Fin m → Fin d) (z : Fin d) : Fin (m + 1) → Fin d :=
  fun i ↦ if hi : (i : ℕ) < m then pref ⟨(i : ℕ), hi⟩ else z

/-- Recursive prefix builder continuing waterfall table lookup from length `m` up to `m + rem`. -/
private def rolloutPrefix {n d k : ℕ} [NeZero d]
    (Y : (i : Fin n) → WindowState k d → Fin d) :
    (rem : ℕ) → (m : ℕ) → m + rem ≤ n → (Fin m → Fin d) → Fin (m + rem) → Fin d
  | 0, _, _, pref => pref
  | rem + 1, m, h, pref =>
    let z : Fin d := Y ⟨m, by omega⟩ (prefixWindow (k := k) pref)
    let next : Fin (m + 1) → Fin d := appendPref pref z
    fun i ↦
      rolloutPrefix Y rem (m + 1) (by omega) next
        ⟨(i : ℕ), by have := i.isLt; omega⟩

/-- Full configuration obtained by running waterfall table lookup forward from an initial
prefix `pref : Fin m → Fin d` (`main.tex:444`). -/
def waterfallRolloutFrom {n d k m : ℕ} [NeZero d] (hm : m ≤ n)
    (pref : Fin m → Fin d) (Y : (i : Fin n) → WindowState k d → Fin d) : Config n d :=
  fun i ↦ rolloutPrefix Y (n - m) m (by omega) pref ⟨(i : ℕ), by have := i.isLt; omega⟩

/-- Full configuration obtained by running waterfall table lookup forward from `m = 0`
(`main.tex:444`). -/
def waterfallRollout {n d k : ℕ} [NeZero d]
    (Y : (i : Fin n) → WindowState k d → Fin d) : Config n d :=
  waterfallRolloutFrom (Nat.zero_le n) Fin.elim0 Y

private theorem rolloutPrefix_lt {n d k : ℕ} [NeZero d]
    (Y : (i : Fin n) → WindowState k d → Fin d) :
    ∀ (rem m : ℕ) (h : m + rem ≤ n) (pref : Fin m → Fin d)
      (j : ℕ) (hj : j < m),
      rolloutPrefix Y rem m h pref ⟨j, by omega⟩ = pref ⟨j, hj⟩ := by
  intro rem
  induction rem with
  | zero => intro m _ pref j hj; rfl
  | succ rem ih =>
    intro m h pref j hj
    dsimp only [rolloutPrefix]
    rw [ih (m + 1) (by omega) (appendPref pref _) j (by omega)]
    simp [appendPref, hj]

private theorem rolloutPrefix_step {n d k : ℕ} [NeZero d]
    (Y : (i : Fin n) → WindowState k d → Fin d) :
    ∀ (rem m : ℕ) (h : m + rem ≤ n) (pref : Fin m → Fin d)
      (j : ℕ), m ≤ j → (hj : j < m + rem) →
      rolloutPrefix Y rem m h pref ⟨j, hj⟩ =
        Y ⟨j, by omega⟩ (prefixWindow (k := k)
          (fun i : Fin j ↦ rolloutPrefix Y rem m h pref ⟨(i : ℕ), by omega⟩)) := by
  intro rem
  induction rem with
  | zero => intro m _ _ j hjm hj; omega
  | succ rem ih =>
    intro m h pref j hjm hj
    by_cases hEq : j = m
    · subst j
      let z0 : Fin d := Y ⟨m, by omega⟩ (prefixWindow (k := k) pref)
      dsimp only [rolloutPrefix]
      change rolloutPrefix Y rem (m + 1) (by omega) (appendPref pref z0) ⟨m, by omega⟩ = _
      rw [rolloutPrefix_lt Y rem (m + 1) (by omega) (appendPref pref z0) m (by omega)]
      have hnot : ¬(m < m) := lt_irrefl m
      simp only [appendPref, hnot, ↓reduceDIte]
      change z0 = _
      dsimp only [z0]
      congr 1
      have hprefEq :
          (fun i : Fin m ↦
            rolloutPrefix Y rem (m + 1) (by omega) (appendPref pref z0) ⟨(i : ℕ), by omega⟩) =
          pref := by
        funext i
        rw [rolloutPrefix_lt Y rem (m + 1) (by omega) (appendPref pref z0) (i : ℕ) (by omega)]
        simp [appendPref, i.isLt]
      rw [hprefEq]
    · dsimp only [rolloutPrefix]
      rw [ih (m + 1) (by omega) (appendPref pref _) j (by omega) (by omega)]

/-- On indices `< m`, `waterfallRolloutFrom hm pref Y` preserves `pref`. -/
theorem waterfallRolloutFrom_lt {n d k m : ℕ} [NeZero d] (hm : m ≤ n)
    (pref : Fin m → Fin d) (Y : (i : Fin n) → WindowState k d → Fin d)
    (i : Fin m) :
    waterfallRolloutFrom hm pref Y ⟨(i : ℕ), lt_of_lt_of_le i.isLt hm⟩ = pref i := by
  unfold waterfallRolloutFrom
  exact rolloutPrefix_lt Y (n - m) m (by omega) pref (i : ℕ) i.isLt

/-- For every `j ≥ m`, `waterfallRolloutFrom hm pref Y` satisfies the table-lookup recurrence
`x_j = Y_j(window(x, j))` (`main.tex:444`). -/
theorem waterfallRolloutFrom_apply {n d k m : ℕ} [NeZero d] (hm : m ≤ n)
    (pref : Fin m → Fin d) (Y : (i : Fin n) → WindowState k d → Fin d)
    {j : ℕ} (hjm : m ≤ j) (hj : j < n) :
    waterfallRolloutFrom hm pref Y ⟨j, hj⟩ =
      Y ⟨j, hj⟩ (prefixWindow (k := k)
        (fun i : Fin j ↦ waterfallRolloutFrom hm pref Y ⟨(i : ℕ), lt_trans i.isLt hj⟩)) := by
  unfold waterfallRolloutFrom
  exact rolloutPrefix_step Y (n - m) m (by omega) pref j hjm (by omega)

/-- Equivalence of waterfall table lookup and sequential MeLoCoToN reuse (`main.tex:444`):
if `Y` is a valid waterfall decision table, then `a := waterfallRollout Y` maximizes the
exact conditioned marginal `condMarginalWeight` at every step `m < n`. -/
theorem waterfallRollout_maximizes_condMarginalWeight {n d k : ℕ} [NeZero d] (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (τ : ℝ)
    {Y : (i : Fin n) → WindowState k d → Fin d} (hY : IsWaterfallTable hk Qhat τ Y) :
    let a := waterfallRollout Y
    ∀ (m : ℕ) (hm : m < n) (j : Fin d),
      condMarginalWeight (kNeighborTqudoCost k Qhat) τ hm
        (fun i : Fin m ↦ a ⟨(i : ℕ), lt_trans i.isLt hm⟩) j ≤
      condMarginalWeight (kNeighborTqudoCost k Qhat) τ hm
        (fun i : Fin m ↦ a ⟨(i : ℕ), lt_trans i.isLt hm⟩) (a ⟨m, hm⟩) := by
  intro a m hm j
  let pref : Fin m → Fin d := fun i ↦ a ⟨(i : ℕ), lt_trans i.isLt hm⟩
  rw [condMarginalWeight_le_iff_reuseScore_le hk Qhat τ hm pref (prefixWindow (k := k) pref)
    (windowMatches_prefixWindow pref)]
  have hstep : a ⟨m, hm⟩ = Y ⟨m, hm⟩ (prefixWindow (k := k) pref) :=
    waterfallRolloutFrom_apply (Nat.zero_le n) Fin.elim0 Y (Nat.zero_le m) hm
  rw [hstep]
  exact hY ⟨m, hm⟩ (prefixWindow (k := k) pref) j

/-- Global optimality of waterfall extraction in the large-`τ` limit (`main.tex:444`):
there exists `τ₀` such that for all `τ ≥ τ₀` and every valid waterfall table `Y`,
`waterfallRollout Y` is a global minimizer of `kNeighborTqudoCost k Qhat`. -/
theorem waterfallRollout_optimal_of_large_tau {n d k : ℕ} [NeZero d] (hk : 1 ≤ k)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) :
    ∃ τ₀ : ℝ, ∀ τ ≥ τ₀, ∀ Y : (i : Fin n) → WindowState k d → Fin d,
      IsWaterfallTable hk Qhat τ Y →
      IsGlobalMin (kNeighborTqudoCost k Qhat) (waterfallRollout Y) := by
  obtain ⟨τ₀, hτ₀⟩ := sequential_extraction_optimal (kNeighborTqudoCost k Qhat)
  exact ⟨τ₀, fun τ hτ Y hY ↦
    hτ₀ τ hτ (waterfallRollout Y) (waterfallRollout_maximizes_condMarginalWeight hk Qhat τ hY)⟩

/-! ### Waterfall Constant-Table Fixing and Cascade Theorems (`main.tex:446, 457`) -/

/-- Constant-table property (`main.tex:446`): if `Y_m` is constant with value `X_m`, then
variable `m` is determined as `X_m` independently of all preceding variables `x_0, ..., x_{m-1}`. -/
theorem waterfall_constant_table_fixes_var {n d k m : ℕ} [NeZero d] (hm : m < n)
    (Y : (i : Fin n) → WindowState k d → Fin d) (Xm : Fin d)
    (hconst : ∀ u : WindowState k d, Y ⟨m, hm⟩ u = Xm)
    (pref : Fin m → Fin d) :
    waterfallRolloutFrom (le_of_lt hm) pref Y ⟨m, hm⟩ = Xm := by
  rw [waterfallRolloutFrom_apply (le_of_lt hm) pref Y le_rfl hm]
  exact hconst _

/-- Reduced-slice constancy condition (`main.tex:457`): `Y_{m+r}` (`0 ≤ r < k`) is constant
with value `X r` across all windows whose last `r` slots equal `(X 0, ..., X (r - 1))`. -/
def ReducedSliceConstant {n d k : ℕ} (m : ℕ) (hmk : m + k ≤ n)
    (Y : (i : Fin n) → WindowState k d → Fin d) (X : Fin k → Fin d) : Prop :=
  ∀ (r : Fin k) (u : WindowState k d),
    (∀ j : Fin r.val, u ⟨k - r.val + j.val, by omega⟩ = X ⟨j.val, by omega⟩) →
    Y ⟨m + r.val, by omega⟩ u = X r

/-- Characterization of `ReducedSliceConstant`. -/
theorem reducedSliceConstant_iff {n d k : ℕ} {m : ℕ} {hmk : m + k ≤ n}
    {Y : (i : Fin n) → WindowState k d → Fin d} {X : Fin k → Fin d} :
    ReducedSliceConstant m hmk Y X ↔
      ∀ (r : Fin k) (u : WindowState k d),
        (∀ j : Fin r.val, u ⟨k - r.val + j.val, by omega⟩ = X ⟨j.val, by omega⟩) →
        Y ⟨m + r.val, by omega⟩ u = X r := by rfl

/-- Full constancy of `Y_m, ..., Y_{m+k-1}` implies `ReducedSliceConstant` (`main.tex:457`). -/
theorem reducedSliceConstant_of_all_const {n d k : ℕ} (m : ℕ) (hmk : m + k ≤ n)
    (Y : (i : Fin n) → WindowState k d → Fin d) (X : Fin k → Fin d)
    (hconst : ∀ (r : Fin k) (u : WindowState k d), Y ⟨m + r.val, by omega⟩ u = X r) :
    ReducedSliceConstant m hmk Y X :=
  fun r u _ ↦ hconst r u

/-- General $k$-neighbors Waterfall Cascade Theorem (`main.tex:457`):
under `ReducedSliceConstant m hmk Y X`, every variable `l ≥ m` is uniquely determined
independently of the preceding variables `x_0, ..., x_{m-1}`, with `x_{m+r} = X r` for
`0 ≤ r < k` and identical suffix rollouts for any two prefixes `pref₁, pref₂`. -/
theorem waterfall_cascade_k_neighbors {n d k m : ℕ} [NeZero d] (hmk : m + k ≤ n)
    (Y : (i : Fin n) → WindowState k d → Fin d) (X : Fin k → Fin d)
    (hslice : ReducedSliceConstant m hmk Y X) (pref₁ pref₂ : Fin m → Fin d) :
    (∀ r : Fin k,
      waterfallRolloutFrom (by omega) pref₁ Y ⟨m + r.val, by omega⟩ = X r) ∧
    (∀ l : Fin n, m ≤ (l : ℕ) →
      waterfallRolloutFrom (by omega) pref₁ Y l =
        waterfallRolloutFrom (by omega) pref₂ Y l) := by
  have hblock : ∀ (pref : Fin m → Fin d) (r : ℕ) (hr : r < k),
      waterfallRolloutFrom (by omega) pref Y ⟨m + r, by omega⟩ = X ⟨r, hr⟩ := by
    intro pref r
    induction r using Nat.strong_induction_on with
    | ind r ih =>
      intro hr
      rw [waterfallRolloutFrom_apply (by omega) pref Y (by omega) (by omega)]
      refine hslice ⟨r, hr⟩ _ fun j ↦ ?_
      have hjlt : j.val < r := j.isLt
      have hge : k ≤ (m + r) + (k - r + j.val) := by omega
      rw [prefixWindow_apply_of_le (s := ⟨k - r + j.val, by omega⟩) _ hge]
      have hidx : (⟨(m + r) + (k - r + j.val) - k, by omega⟩ : Fin n) =
          ⟨m + j.val, by omega⟩ := by
        apply Fin.ext
        change (m + r) + (k - r + j.val) - k = m + j.val
        omega
      rw [hidx]
      exact ih j.val j.isLt (by omega)
  refine ⟨fun r ↦ hblock pref₁ r.val r.isLt, ?_⟩
  have hind : ∀ (offset : ℕ) (h : m + offset < n),
      waterfallRolloutFrom (by omega) pref₁ Y ⟨m + offset, h⟩ =
        waterfallRolloutFrom (by omega) pref₂ Y ⟨m + offset, h⟩ := by
    intro offset
    induction offset using Nat.strong_induction_on with
    | ind offset ih =>
      intro h
      by_cases hlt : offset < k
      · rw [hblock pref₁ offset hlt, hblock pref₂ offset hlt]
      · rw [waterfallRolloutFrom_apply (by omega) pref₁ Y (by omega) h,
          waterfallRolloutFrom_apply (by omega) pref₂ Y (by omega) h]
        congr 1
        funext s
        have hge : k ≤ (m + offset) + (s : ℕ) := by omega
        rw [prefixWindow_apply_of_le _ hge, prefixWindow_apply_of_le _ hge]
        have hsub : m + offset + (s : ℕ) - k = m + (offset + (s : ℕ) - k) := by omega
        have hoff : offset + (s : ℕ) - k < offset := by omega
        have hfin : (⟨m + offset + (s : ℕ) - k, by omega⟩ : Fin n) =
            ⟨m + (offset + (s : ℕ) - k), by omega⟩ := Fin.ext hsub
        rw [hfin]
        exact ih (offset + (s : ℕ) - k) hoff (by omega)
  intro l hlm
  have hlEq : (⟨m + ((l : ℕ) - m), by omega⟩ : Fin n) = l := by
    apply Fin.ext; change m + ((l : ℕ) - m) = (l : ℕ); omega
  rw [← hlEq]
  exact hind ((l : ℕ) - m) (by omega)

/-- 1-neighbor Waterfall Cascade Theorem (`main.tex:446`): when `k = 1`, if a single table
`Y_m` is constant with value `X_m`, then every subsequent variable `x_l` (`l ≥ m`) is
determined unambiguously independently of `(x_0, ..., x_{m-1})`. -/
theorem waterfall_cascade_one_neighbor {n d m : ℕ} [NeZero d] (hm : m < n)
    (Y : (i : Fin n) → WindowState 1 d → Fin d) (Xm : Fin d)
    (hconst : ∀ u : WindowState 1 d, Y ⟨m, hm⟩ u = Xm)
    (pref₁ pref₂ : Fin m → Fin d) :
    waterfallRolloutFrom (le_of_lt hm) pref₁ Y ⟨m, hm⟩ = Xm ∧
    ∀ l : Fin n, m ≤ (l : ℕ) →
      waterfallRolloutFrom (le_of_lt hm) pref₁ Y l =
        waterfallRolloutFrom (le_of_lt hm) pref₂ Y l := by
  have hslice : ReducedSliceConstant (k := 1) m hm Y (fun _ ↦ Xm) := by
    intro r u _
    have hr0 : r = 0 := Fin.ext (by omega)
    subst hr0
    exact hconst u
  obtain ⟨hblk, hall⟩ := waterfall_cascade_k_neighbors hm Y (fun _ ↦ Xm) hslice pref₁ pref₂
  exact ⟨hblk 0, hall⟩

/-! ### Exact Constrained Component Count for Reduced-Slice Cascade (`main.tex:457`) -/

/-- Exact number of window configurations constrained in slice `r` (`0 ≤ r < k`) is
`d^{k - r}`, decreasing by a factor of `d` at each step (`main.tex:457`). -/
theorem card_reducedSlice {d k : ℕ} (X : Fin k → Fin d) (r : Fin k) :
    (Finset.univ.filter (fun u : WindowState k d ↦
      ∀ j : Fin r.val, u ⟨k - r.val + j.val, by omega⟩ = X ⟨j.val, by omega⟩)).card =
      d ^ (k - r.val) := by
  let S := Finset.univ.filter (fun u : WindowState k d ↦
    ∀ j : Fin r.val, u ⟨k - r.val + j.val, by omega⟩ = X ⟨j.val, by omega⟩)
  let ext : (Fin (k - r.val) → Fin d) → WindowState k d :=
    fun v s ↦ if hs : (s : ℕ) < k - r.val then v ⟨(s : ℕ), hs⟩
      else X ⟨(s : ℕ) - (k - r.val), by omega⟩
  have hS : S = Finset.univ.image ext := by
    ext u
    rw [Finset.mem_filter, Finset.mem_image]
    simp only [Finset.mem_univ, true_and]
    constructor
    · intro hu
      refine ⟨fun s ↦ u ⟨(s : ℕ), by omega⟩, ?_⟩
      funext s
      dsimp only [ext]
      by_cases hs : (s : ℕ) < k - r.val
      · simp [hs]
      · simp only [hs, ↓reduceDIte]
        have hj := hu ⟨(s : ℕ) - (k - r.val), by omega⟩
        have hidx : (⟨k - r.val + ((s : ℕ) - (k - r.val)), by omega⟩ : Fin k) = s := by
          apply Fin.ext; change k - r.val + ((s : ℕ) - (k - r.val)) = (s : ℕ); omega
        rw [hidx] at hj
        exact hj.symm
    · rintro ⟨v, rfl⟩ j
      have hnot : ¬(k - r.val + j.val < k - r.val) := by omega
      simp only [ext, hnot, ↓reduceDIte]
      congr 1; apply Fin.ext; change k - r.val + j.val - (k - r.val) = j.val; omega
  have hinj : Function.Injective ext := by
    intro v₁ v₂ hEq
    funext s
    have hs := congrFun hEq ⟨(s : ℕ), by omega⟩
    have hlt : (s : ℕ) < k - r.val := s.isLt
    simpa [ext, hlt] using hs
  change S.card = d ^ (k - r.val)
  rw [hS, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_pi]
  simp

/-- Total number of constrained components across all `k` slices (`∑_{r=0}^{k-1} d^{k-r}`)
remains `Θ(d^k)` (`d^k ≤ ∑ d^{k-r} ≤ 2 d^k` for `d ≥ 2`, `k ≥ 1`, `main.tex:457`). -/
theorem sum_card_reducedSlice_bounds {d k : ℕ} (hd : 2 ≤ d) (hk : 1 ≤ k) :
    d ^ k ≤ ∑ r : Fin k, d ^ (k - r.val) ∧
    ∑ r : Fin k, d ^ (k - r.val) ≤ 2 * d ^ k := by
  have hlower : d ^ k ≤ ∑ r : Fin k, d ^ (k - r.val) := by
    have hmem : (⟨0, hk⟩ : Fin k) ∈ Finset.univ := Finset.mem_univ _
    have hle := Finset.single_le_sum (f := fun r : Fin k ↦ d ^ (k - r.val))
      (fun _ _ ↦ Nat.zero_le _) hmem
    simpa using hle
  have hupper : ∑ r : Fin k, d ^ (k - r.val) ≤ 2 * d ^ k := by
    have hbij : ∑ r : Fin k, d ^ (k - r.val) = ∑ s ∈ Finset.range k, d ^ (s + 1) := by
      refine Finset.sum_bij (fun r _ ↦ k - 1 - r.val) ?_ ?_ ?_ ?_
      · intro r _; simp only [Finset.mem_range]; omega
      · intro r₁ _ r₂ _ hEq; exact Fin.ext (by omega)
      · intro s hs
        simp only [Finset.mem_range] at hs
        refine ⟨⟨k - 1 - s, by omega⟩, Finset.mem_univ _, ?_⟩
        change k - 1 - (k - 1 - s) = s
        omega
      · intro r _; congr 1; omega
    rw [hbij]
    have hmul : ∑ s ∈ Finset.range k, d ^ (s + 1) = d * ∑ s ∈ Finset.range k, d ^ s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [pow_succ']
    rw [hmul]
    have hgeo := sum_pow_range_le hd hk
    calc
      d * ∑ s ∈ Finset.range k, d ^ s
          ≤ d * (2 * d ^ (k - 1)) := Nat.mul_le_mul_left d hgeo
      _ = 2 * (d * d ^ (k - 1)) := by ring
      _ = 2 * d ^ ((k - 1) + 1) := by rw [pow_succ']
      _ = 2 * d ^ k := by congr 2; omega
  exact ⟨hlower, hupper⟩

/-! ### Waterfall Problem-Size Reduction (`main.tex:446, 563`) -/

/-- Reduced `m`-variable $k$-neighbors T-QUDO cost tensor obtained after fixing suffix
variables `(x_m, ..., x_{n-1}) = suf`: boundary couplings to `suf` are absorbed into the
diagonal slice `(i, i)` (`main.tex:446, 563`). -/
def reducedPrefixQhat {n d m : ℕ} (k : ℕ) (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ)
    (hm : m ≤ n) (suf : Fin (n - m) → Fin d) :
    Fin m → Fin m → Fin d → Fin d → ℝ :=
  fun i j a b ↦
    if i = j then
      Qhat ⟨(i : ℕ), lt_of_lt_of_le i.isLt hm⟩ ⟨(i : ℕ), lt_of_lt_of_le i.isLt hm⟩ a b +
        ∑ r ∈ Finset.univ.filter (fun r : Fin (n - m) ↦ m + (r : ℕ) ≤ (i : ℕ) + k),
          Qhat ⟨(i : ℕ), lt_of_lt_of_le i.isLt hm⟩ ⟨m + (r : ℕ), by omega⟩ a (suf r)
    else
      Qhat ⟨(i : ℕ), lt_of_lt_of_le i.isLt hm⟩ ⟨(j : ℕ), lt_of_lt_of_le j.isLt hm⟩ a b

/-- Constant suffix cost depending only on the cascaded suffix `suf` (`i ≥ m`). -/
def fixedSuffixCost {n d m : ℕ} (k : ℕ) (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ)
    (hm : m ≤ n) (suf : Fin (n - m) → Fin d) : ℝ :=
  ∑ r : Fin (n - m),
    ∑ s ∈ Finset.univ.filter (fun s : Fin (n - m) ↦ r ≤ s ∧ (s : ℕ) ≤ (r : ℕ) + k),
      Qhat ⟨m + (r : ℕ), by omega⟩ ⟨m + (s : ℕ), by omega⟩ (suf r) (suf s)

/-- Exact problem-size reduction (`main.tex:446, 563`): once variables `m, ..., n - 1` are
fixed to `suf` by the waterfall cascade, the full `n`-variable cost equals an `m`-variable
$k$-neighbors T-QUDO cost plus the prefix-independent constant `fixedSuffixCost`. -/
theorem waterfall_subproblem_reduction {n d m : ℕ} (k : ℕ)
    (Qhat : Fin n → Fin n → Fin d → Fin d → ℝ) (hm : m ≤ n)
    (pref : Fin m → Fin d) (suf : Fin (n - m) → Fin d) :
    kNeighborTqudoCost k Qhat (joinConfig hm pref suf) =
      kNeighborTqudoCost k (reducedPrefixQhat k Qhat hm suf) pref +
        fixedSuffixCost k Qhat hm suf := by
  classical
  rw [kNeighborTqudoCost_eq_sum, kNeighborTqudoCost_eq_sum]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin n ↦ (i : ℕ) < m)]
  congr 1
  · refine Finset.sum_bij (fun i hi ↦ ⟨(i : ℕ), (Finset.mem_filter.mp hi).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ _ i₂ _ hEq
      have hv := congrArg Fin.val hEq
      exact Fin.ext hv
    · intro i _; exact ⟨⟨(i : ℕ), lt_of_lt_of_le i.isLt hm⟩, by simp [i.isLt], by simp⟩
    · intro i hi
      have him : (i : ℕ) < m := (Finset.mem_filter.mp hi).2
      let i' : Fin m := ⟨(i : ℕ), him⟩
      rw [← Finset.sum_filter_add_sum_filter_not
        (Finset.univ.filter (fun j : Fin n ↦ i ≤ j ∧ (j : ℕ) ≤ (i : ℕ) + k))
        (fun j : Fin n ↦ (j : ℕ) < m)]
      have hred :
          ∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i' ≤ j ∧ (j : ℕ) ≤ (i' : ℕ) + k),
            reducedPrefixQhat k Qhat hm suf i' j (pref i') (pref j) =
          (∑ j ∈ Finset.univ.filter (fun j : Fin m ↦ i' ≤ j ∧ (j : ℕ) ≤ (i' : ℕ) + k),
            Qhat ⟨(i' : ℕ), lt_of_lt_of_le i'.isLt hm⟩ ⟨(j : ℕ), lt_of_lt_of_le j.isLt hm⟩
              (pref i') (pref j)) +
          ∑ r ∈ Finset.univ.filter (fun r : Fin (n - m) ↦ m + (r : ℕ) ≤ (i' : ℕ) + k),
            Qhat ⟨(i' : ℕ), lt_of_lt_of_le i'.isLt hm⟩ ⟨m + (r : ℕ), by omega⟩
              (pref i') (suf r) := by
        unfold reducedPrefixQhat
        have hsplit : ∀ j : Fin m,
            (if i' = j then
                Qhat ⟨(i' : ℕ), lt_of_lt_of_le i'.isLt hm⟩ ⟨(i' : ℕ), lt_of_lt_of_le i'.isLt hm⟩
                  (pref i') (pref j) +
                ∑ r ∈ Finset.univ.filter (fun r : Fin (n - m) ↦ m + (r : ℕ) ≤ (i' : ℕ) + k),
                  Qhat ⟨(i' : ℕ), lt_of_lt_of_le i'.isLt hm⟩ ⟨m + (r : ℕ), by omega⟩
                    (pref i') (suf r)
             else
                Qhat ⟨(i' : ℕ), lt_of_lt_of_le i'.isLt hm⟩ ⟨(j : ℕ), lt_of_lt_of_le j.isLt hm⟩
                  (pref i') (pref j)) =
            Qhat ⟨(i' : ℕ), lt_of_lt_of_le i'.isLt hm⟩ ⟨(j : ℕ), lt_of_lt_of_le j.isLt hm⟩
              (pref i') (pref j) +
            (if i' = j then
                ∑ r ∈ Finset.univ.filter (fun r : Fin (n - m) ↦ m + (r : ℕ) ≤ (i' : ℕ) + k),
                  Qhat ⟨(i' : ℕ), lt_of_lt_of_le i'.isLt hm⟩ ⟨m + (r : ℕ), by omega⟩
                    (pref i') (suf r)
             else 0) := by
          intro j
          by_cases hij : i' = j
          · subst hij; simp
          · simp [hij]
        simp_rw [hsplit, Finset.sum_add_distrib]
        congr 1
        rw [Finset.sum_ite_eq]
        have hmem : i' ∈ Finset.univ.filter (fun j : Fin m ↦ i' ≤ j ∧ (j : ℕ) ≤ (i' : ℕ) + k) := by
          simp
        simp [hmem]
      rw [hred]
      congr 1
      · refine Finset.sum_bij (fun j hj ↦ ⟨(j : ℕ), (Finset.mem_filter.mp hj).2⟩) ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          exact ⟨hj.1.1, hj.1.2⟩
        · intro j₁ _ j₂ _ hEq
          have hv := congrArg Fin.val hEq
          exact Fin.ext hv
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          refine ⟨⟨(j : ℕ), lt_of_lt_of_le j.isLt hm⟩, ?_, by simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨⟨hj.1, hj.2⟩, j.isLt⟩
        · intro j hj
          have hjm : (j : ℕ) < m := (Finset.mem_filter.mp hj).2
          rw [joinConfig_of_lt hm pref suf him, joinConfig_of_lt hm pref suf hjm]
      · refine Finset.sum_bij
            (fun j hj ↦
              ⟨(j : ℕ) - m, by have := j.isLt; have := (Finset.mem_filter.mp hj).2; omega⟩)
            ?_ ?_ ?_ ?_
        · intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
          change m + ((j : ℕ) - m) ≤ (i : ℕ) + k
          have := hj.1.2
          have := hj.2
          omega
        · intro j₁ hj₁ j₂ hj₂ hEq
          have h1 : ¬((j₁ : ℕ) < m) := (Finset.mem_filter.mp hj₁).2
          have h2 : ¬((j₂ : ℕ) < m) := (Finset.mem_filter.mp hj₂).2
          have hv := congrArg Fin.val hEq
          change (j₁ : ℕ) - m = (j₂ : ℕ) - m at hv
          exact Fin.ext (by omega)
        · intro r hr
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
          refine ⟨⟨m + (r : ℕ), by omega⟩, ?_, by apply Fin.ext; simp⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨⟨?_, hr⟩, by omega⟩
          change (i : ℕ) ≤ m + (r : ℕ); omega
        · intro j hj
          have hnot : ¬((j : ℕ) < m) := (Finset.mem_filter.mp hj).2
          have hjge : m ≤ (j : ℕ) := not_lt.mp hnot
          have hjEq : (⟨m + ((j : ℕ) - m), by omega⟩ : Fin n) = j := by
            apply Fin.ext; change m + ((j : ℕ) - m) = (j : ℕ); omega
          rw [joinConfig_of_lt hm pref suf him, joinConfig_of_ge hm pref suf hjge]
          simp only [i', hjEq]
  · unfold fixedSuffixCost
    refine Finset.sum_bij
        (fun i hi ↦ ⟨(i : ℕ) - m, by have := i.isLt; have := (Finset.mem_filter.mp hi).2; omega⟩)
        (fun _ _ ↦ Finset.mem_univ _) ?_ ?_ ?_
    · intro i₁ hi₁ i₂ hi₂ hEq
      have h1 : ¬((i₁ : ℕ) < m) := (Finset.mem_filter.mp hi₁).2
      have h2 : ¬((i₂ : ℕ) < m) := (Finset.mem_filter.mp hi₂).2
      have hv := congrArg Fin.val hEq
      change (i₁ : ℕ) - m = (i₂ : ℕ) - m at hv
      exact Fin.ext (by omega)
    · intro r _
      refine ⟨⟨m + (r : ℕ), by omega⟩, by simp, by apply Fin.ext; simp⟩
    · intro i hi
      have hinot : ¬((i : ℕ) < m) := (Finset.mem_filter.mp hi).2
      have hige : m ≤ (i : ℕ) := not_lt.mp hinot
      have hiEq : (⟨m + ((i : ℕ) - m), by omega⟩ : Fin n) = i := by
        apply Fin.ext; change m + ((i : ℕ) - m) = (i : ℕ); omega
      refine Finset.sum_bij
          (fun j hj ↦ ⟨(j : ℕ) - m, by
            have := j.isLt; have := (Finset.mem_filter.mp hj).2.1; omega⟩)
          ?_ ?_ ?_ ?_
      · intro j hj
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        have hij : (i : ℕ) ≤ (j : ℕ) := hj.1
        have hjk : (j : ℕ) ≤ (i : ℕ) + k := hj.2
        refine ⟨?_, ?_⟩
        · change (i : ℕ) - m ≤ (j : ℕ) - m; omega
        · omega
      · intro j₁ hj₁ j₂ hj₂ hEq
        have h1 : (i : ℕ) ≤ (j₁ : ℕ) := (Finset.mem_filter.mp hj₁).2.1
        have h2 : (i : ℕ) ≤ (j₂ : ℕ) := (Finset.mem_filter.mp hj₂).2.1
        have hv := congrArg Fin.val hEq
        change (j₁ : ℕ) - m = (j₂ : ℕ) - m at hv
        exact Fin.ext (by omega)
      · intro s hs
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs
        have hrs : (i : ℕ) - m ≤ (s : ℕ) := hs.1
        have hsk : (s : ℕ) ≤ (i : ℕ) - m + k := hs.2
        refine ⟨⟨m + (s : ℕ), by omega⟩, ?_, by apply Fin.ext; simp⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        refine ⟨?_, ?_⟩
        · change (i : ℕ) ≤ m + (s : ℕ); omega
        · omega
      · intro j hj
        have hij : (i : ℕ) ≤ (j : ℕ) := (Finset.mem_filter.mp hj).2.1
        have hjge : m ≤ (j : ℕ) := le_trans hige hij
        have hjEq : (⟨m + ((j : ℕ) - m), by omega⟩ : Fin n) = j := by
          apply Fin.ext; change m + ((j : ℕ) - m) = (j : ℕ); omega
        rw [joinConfig_of_ge hm pref suf hige, joinConfig_of_ge hm pref suf hjge]
        simp only [hiEq, hjEq]

/-! ### Cascade Probability Decay (`main.tex:457`) -/

/-- Cascade activation probability under independent uniform-table events (`main.tex:457`):
if `k` mutually independent events `E_0, ..., E_{k-1}` each occur with probability `p`,
their joint intersection occurs with probability `p ^ k`. -/
theorem waterfall_cascade_prob_decay {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {k : ℕ} {E : Fin k → Set Ω} {p : ENNReal}
    (hindep : iIndepSet E μ) (hprob : ∀ r : Fin k, μ (E r) = p) :
    μ (⋂ r : Fin k, E r) = p ^ k := by
  have h := (iIndepSet_iff E μ).mp hindep Finset.univ
    (f := E) (fun r _ ↦ MeasurableSpace.measurableSet_generateFrom rfl)
  simp only [Finset.mem_univ, Set.iInter_true] at h
  rw [h]
  simp [hprob]

/-! ### Base-`d` Window Encoding and Discrepancy Witness (`main.tex:451`) -/

/-- Base-`d` integer encoding of a `k`-variable window `u : WindowState k d`:
`∑_{j=0}^{k-1} d^j u_j < d^k` (`main.tex:444, 451`). -/
def windowIndex {k d : ℕ} (u : WindowState k d) : ℕ :=
  ∑ j : Fin k, d ^ (j : ℕ) * (u j : ℕ)

/-- Every `k`-variable window encodes strictly below `T = d^k`. -/
theorem windowIndex_lt {k d : ℕ} (hd : 1 ≤ d) (u : WindowState k d) :
    windowIndex u < d ^ k := by
  unfold windowIndex
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hprev := ih (fun j : Fin k ↦ u j.castSucc)
    have hlast : (u (Fin.last k) : ℕ) ≤ d - 1 := by
      have := (u (Fin.last k)).isLt; omega
    have hstep :
        d ^ k * (u (Fin.last k) : ℕ) ≤ d ^ k * (d - 1) :=
      Nat.mul_le_mul_left (d ^ k) hlast
    have hsub : d ^ k + d ^ k * (d - 1) = d ^ (k + 1) := by
      rw [pow_succ]
      have h1 : 1 + (d - 1) = d := by omega
      calc
        d ^ k + d ^ k * (d - 1) = d ^ k * (1 + (d - 1)) := by ring
        _ = d ^ k * d := by rw [h1]
    simp only [Fin.val_castSucc, Fin.val_last]
    omega

/-- Discrepancy witness for `main.tex:451`: summing `j = 0, ..., k` (`k + 1` terms instead of
`k` terms) produces indices `≥ d^k`, exceeding the `T = d^k` window count of `main.tex:444`. -/
theorem waterfall_pseudocode_index_overflow {k d : ℕ} (hd : 2 ≤ d) :
    ∃ a : Fin (k + 1) → Fin d,
      d ^ k ≤ ∑ j : Fin (k + 1), d ^ (j : ℕ) * (a j : ℕ) := by
  refine ⟨fun j ↦ if j = Fin.last k then ⟨1, by omega⟩ else ⟨0, by omega⟩, ?_⟩
  rw [Finset.sum_eq_single (Fin.last k)]
  · simp
  · intro j _ hj; simp [hj]
  · intro h; exact absurd (Finset.mem_univ _) h

/-! ### Joint Non-Vacuity Witness for Waterfall Cascade -/

/-- Concrete non-degenerate 3-variable, `k = 1`, `d = 2` QUDO witness where a genuine
`IsWaterfallTable` triggers a constant table `Y 1` (and hence `waterfall_cascade_one_neighbor`). -/
theorem waterfall_cascade_nonvacuity :
    ∃ (Q : Matrix (Fin 3) (Fin 3) ℝ) (D : Fin 3 → ℝ) (τ : ℝ)
      (Y : (i : Fin 3) → WindowState 1 2 → Fin 2) (X1 : Fin 2),
      Q.IsSymm ∧ Q 0 1 ≠ 0 ∧ Q 1 2 ≠ 0 ∧ 0 < τ ∧
      IsWaterfallTable (k := 1) le_rfl (qudoToTqudo Q D) τ Y ∧
      (∀ u : WindowState 1 2, Y 1 u = X1) := by
  let Q : Matrix (Fin 3) (Fin 3) ℝ :=
    Matrix.of fun i j ↦
      if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (1 : ℝ)
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then (1 : ℝ) else 0
  let D : Fin 3 → ℝ := ![0, -10, 0]
  have hQsymm : Q.IsSymm := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Q]
  obtain ⟨Y₀, hY₀⟩ := exists_isWaterfallTable (n := 3) (d := 2) (k := 1) le_rfl (qudoToTqudo Q D) 1
  have hstrict : ∀ u : WindowState 1 2,
      reuseScore (k := 1) le_rfl (qudoToTqudo Q D) 1 (m := 1) (by omega) u 0 <
        reuseScore (k := 1) le_rfl (qudoToTqudo Q D) 1 (m := 1) (by omega) u 1 := by
    intro u
    rw [reuseScore_eq, reuseScore_eq]
    have hsw : ∀ a : Fin 2, shiftWindow u a (0 : Fin 1) = a :=
      fun a ↦ shiftWindow_last (k := 1) le_rfl u a
    simp only [suffixVec_step (k := 1) le_rfl (qudoToTqudo Q D) 1 (l := 2) (by omega),
      transferMatrix_mulVec, suffixVec_end, mul_one, rowStepWeight_eq, Fin.prod_univ_one,
      Fin.sum_univ_two, phiDiagTqudo_eq, phiCrossTqudo_eq, Fin.val_zero, Nat.add_zero,
      le_refl, show (1 : ℕ) ≤ 2 by decide, ↓reduceDIte, hsw]
    have hdiag10 : qudoToTqudo (d := 2) Q D 1 1 0 0 = 0 := by
      rw [qudoToTqudo_diag]; simp [Q, D]
    have hdiag11 : qudoToTqudo (d := 2) Q D 1 1 1 1 = -10 := by
      rw [qudoToTqudo_diag]; simp [Q, D]
    have hdiag20 : qudoToTqudo (d := 2) Q D 2 2 0 0 = 0 := by
      rw [qudoToTqudo_diag]; simp [Q, D]
    have hdiag21 : qudoToTqudo (d := 2) Q D 2 2 1 1 = 0 := by
      rw [qudoToTqudo_diag]; simp [Q, D]
    have h01 : ∀ a b : Fin 2, qudoToTqudo Q D 0 1 a b = ((a : ℕ) : ℝ) * ((b : ℕ) : ℝ) := by
      intro a b; rw [qudoToTqudo_offDiag Q D (by decide)]; simp [Q]
    have h12 : ∀ a b : Fin 2, qudoToTqudo Q D 1 2 a b = ((a : ℕ) : ℝ) * ((b : ℕ) : ℝ) := by
      intro a b; rw [qudoToTqudo_offDiag Q D (by decide)]; simp [Q]
    have hfin0 : (⟨1 - 1, by omega⟩ : Fin 3) = 0 := rfl
    have hfin1 : (⟨2 - 1, by omega⟩ : Fin 3) = 1 := rfl
    have hfin3 : (⟨2, by omega⟩ : Fin 3) = 2 := rfl
    simp only [hfin0, hfin1, hfin3, hdiag10, hdiag11, hdiag20, hdiag21,
      h01, h12, Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, mul_zero,
      mul_one, one_mul, neg_mul, Real.exp_zero, neg_neg]
    have hpos1 : (0 : ℝ) < Real.exp 9 := Real.exp_pos _
    have hpos2 : (0 : ℝ) < Real.exp (-1) := Real.exp_pos _
    have h10' : Real.exp 10 * Real.exp (-1) = Real.exp 9 := by rw [← Real.exp_add]; norm_num
    have hu0 : u 0 = 0 ∨ u 0 = 1 := by
      generalize u 0 = a; fin_cases a <;> simp
    rcases hu0 with h0 | h1
    · rw [h0]
      simp only [Fin.val_zero, Nat.cast_zero, neg_zero, Real.exp_zero]
      have hgt10 : (2 : ℝ) < Real.exp 10 := by
        have := Real.add_one_lt_exp (show (10 : ℝ) ≠ 0 by norm_num)
        linarith
      nlinarith
    · rw [h1]
      simp only [Fin.val_one, Nat.cast_one, h10']
      have hgt9 : (2 : ℝ) < Real.exp 9 := by
        have := Real.add_one_lt_exp (show (9 : ℝ) ≠ 0 by norm_num)
        linarith
      nlinarith
  have hY1 : ∀ u : WindowState 1 2, Y₀ 1 u = 1 := by
    intro u
    by_contra hne
    have h0 : Y₀ 1 u = 0 := by
      generalize Y₀ 1 u = a at hne ⊢; fin_cases a
      · rfl
      · exact absurd rfl hne
    have hle := hY₀ 1 u 1
    rw [h0] at hle
    exact not_lt.mpr hle (hstrict u)
  exact ⟨Q, D, 1, Y₀, 1, hQsymm, by simp [Q], by simp [Q], by norm_num, hY₀, hY1⟩

end Papers.arxiv_2603_28065

end
