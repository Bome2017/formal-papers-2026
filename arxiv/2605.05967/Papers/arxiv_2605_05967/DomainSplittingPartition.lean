module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Maran, Csaba Szepesvári, "Sharper
   Guarantees for Misspecified Kernelized Bandit Optimization", arXiv:2605.05967 (v1),
   https://arxiv.org/abs/2605.05967. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Card
public import Papers.arxiv_2605_05967.Defs
public import Papers.arxiv_2605_05967.OnlineConfidence
public import Papers.arxiv_2605_05967.OnlineSupermartingale

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Tactic.FinCases

/-!
# Dyadic Partition Tree and Region Counting for Domain-Splitting Bandits

Formalizes the dyadic subcube hierarchy on `unitCube m`, the adaptive domain-splitting process
for `\label{alg:pigpucb}`, the region-count lemma `\label{lem:totalreg}`
(`visitedRegions.card ≤ 9^m n^{m/(m+b)}`), the single-branch depth counterexample to the paper's
claim `L = ⌈log_2(n)/(b+m)⌉` on `main.tex:1162`, and the sharp depth bound
`level ≤ 1 + Real.logb 2 n / b`. Verified against standard Lean axioms.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_05967

open Finset MeasureTheory

/-! ### 1. Dyadic Subcube Partition Tree on `unitCube m` -/

section DyadicTree

/-- A dyadic subcube of `unitCube m = [-1, 1]^m` at dyadic level `level` with cell coordinates
`coord j < 2 ^ level`. At `level = 0`, it represents the root `unitCube m`; at `level ≥ 1`, it
represents `∏ j, [-1 + 2 * c_j / 2^ℓ, -1 + 2 * (c_j + 1) / 2^ℓ]`, of side length `2 * scale A`. -/
@[ext]
structure DyadicSubcube (m : ℕ) where
  /-- Dyadic refinement depth (`0` is the root `unitCube m`). -/
  level : ℕ
  /-- Integer coordinate along each axis `j : Fin m`. -/
  coord : Fin m → ℕ
  /-- Coordinate bound `coord j < 2 ^ level`. -/
  coord_lt : ∀ j, coord j < 2 ^ level

instance instDecidableEqDyadicSubcube (m : ℕ) : DecidableEq (DyadicSubcube m) := fun A B ↦
  if hL : A.level = B.level then
    if hC : A.coord = B.coord then isTrue (DyadicSubcube.ext hL hC)
    else isFalse (fun h ↦ hC (congrArg DyadicSubcube.coord h))
  else isFalse (fun h ↦ hL (congrArg DyadicSubcube.level h))

/-- Dyadic scale parameter `2 ^ (-level : ℤ)` (`1` at root, `rho / 2` for `level ≥ 1` where `rho`
is the subcube side length `2 * scale A`). -/
def DyadicSubcube.scale {m : ℕ} (A : DyadicSubcube m) : ℝ := (2 : ℝ) ^ (-(A.level : ℤ))
/-- Definitional equality for `DyadicSubcube.scale`. -/
lemma DyadicSubcube.scale_def {m : ℕ} (A : DyadicSubcube m) :
    A.scale = (2 : ℝ) ^ (-(A.level : ℤ)) := by unfold DyadicSubcube.scale; rfl
/-- Application lemma for `DyadicSubcube.scale`. -/
@[simp, grind =] lemma DyadicSubcube.scale_apply {m : ℕ} (A : DyadicSubcube m) :
    A.scale = (2 : ℝ) ^ (-(A.level : ℤ)) := by unfold DyadicSubcube.scale; rfl

/-- Strict positivity of `DyadicSubcube.scale`. -/
theorem DyadicSubcube.scale_pos {m : ℕ} (A : DyadicSubcube m) : 0 < A.scale := by
  rw [scale_def]; positivity
/-- Upper bound `A.scale ≤ 1`. -/
theorem DyadicSubcube.scale_le_one {m : ℕ} (A : DyadicSubcube m) : A.scale ≤ 1 := by
  rw [scale_def, zpow_neg, inv_le_one₀ (by positivity)]
  exact one_le_zpow₀ one_le_two (Nat.cast_nonneg _)
/-- At level `≥ 1`, `2 * A.scale ≤ 1`. -/
theorem DyadicSubcube.two_mul_scale_le_one {m : ℕ} {A : DyadicSubcube m} (h : 1 ≤ A.level) :
    2 * A.scale ≤ 1 := by
  rw [scale_def, zpow_neg, mul_inv_le_iff₀ (by positivity), one_mul]
  simpa using zpow_le_zpow_right₀ (by norm_num : (1 : ℝ) ≤ 2)
    (by exact_mod_cast h : (1 : ℤ) ≤ A.level)

/-- Root dyadic subcube representing `unitCube m`. -/
def DyadicSubcube.root (m : ℕ) : DyadicSubcube m where
  level := 0
  coord := fun _ ↦ 0
  coord_lt := fun _ ↦ by norm_num

/-- Level of the root dyadic subcube is `0`. -/
@[simp, grind =] lemma DyadicSubcube.root_level (m : ℕ) : (DyadicSubcube.root m).level = 0 := by
  unfold DyadicSubcube.root; rfl
/-- Coordinates of the root dyadic subcube vanish. -/
@[simp, grind =] lemma DyadicSubcube.root_coord (m : ℕ) (j : Fin m) :
    (DyadicSubcube.root m).coord j = 0 := by unfold DyadicSubcube.root; rfl
/-- Scale of the root dyadic subcube is `1`. -/
@[grind =] lemma DyadicSubcube.root_scale (m : ℕ) : (DyadicSubcube.root m).scale = 1 := by
  simp

/-- Lower endpoint of the `j`-th coordinate interval of a dyadic subcube `A` in `[-1, 1]^m`. -/
def DyadicSubcube.lower {m : ℕ} (A : DyadicSubcube m) (j : Fin m) : ℝ :=
  -1 + 2 * (A.coord j : ℝ) * A.scale
/-- Definitional equality for `DyadicSubcube.lower`. -/
lemma DyadicSubcube.lower_def {m : ℕ} (A : DyadicSubcube m) (j : Fin m) :
    A.lower j = -1 + 2 * (A.coord j : ℝ) * A.scale := by unfold DyadicSubcube.lower; rfl

/-- Closed subset of `unitCube m` corresponding to a dyadic subcube `A`. -/
def DyadicSubcube.toSet {m : ℕ} (A : DyadicSubcube m) : Set (unitCube m) :=
  {x : unitCube m | ∀ j : Fin m, x.1 j ∈ Set.Icc (A.lower j) (A.lower j + 2 * A.scale)}
/-- Definitional equality for `DyadicSubcube.toSet`. -/
lemma DyadicSubcube.toSet_def {m : ℕ} (A : DyadicSubcube m) :
    A.toSet = {x : unitCube m |
      ∀ j : Fin m, x.1 j ∈ Set.Icc (A.lower j) (A.lower j + 2 * A.scale)} := by
  unfold DyadicSubcube.toSet; rfl
/-- Membership characterization for `DyadicSubcube.toSet`. -/
@[simp, grind =] lemma DyadicSubcube.mem_toSet_iff {m : ℕ} (A : DyadicSubcube m) (x : unitCube m) :
    x ∈ A.toSet ↔ ∀ j : Fin m, x.1 j ∈ Set.Icc (A.lower j) (A.lower j + 2 * A.scale) := by
  rw [toSet_def]; rfl

/-- Every coordinate interval `[A.lower j, A.lower j + 2 * A.scale]` lies inside `[-1, 1]`. -/
theorem DyadicSubcube.Icc_subset_unit {m : ℕ} (A : DyadicSubcube m) (j : Fin m) :
    Set.Icc (A.lower j) (A.lower j + 2 * A.scale) ⊆ Set.Icc (-1 : ℝ) 1 := by
  intro t ht
  have hs := A.scale_pos
  have hc1 : (A.coord j + 1 : ℝ) ≤ (2 : ℝ) ^ (A.level : ℤ) := by
    exact_mod_cast Nat.succ_le_of_lt (A.coord_lt j)
  have h2p : (2 : ℝ) ^ (A.level : ℤ) * A.scale = 1 := by
    rw [scale_def, zpow_neg, mul_inv_cancel₀ (by positivity)]
  have hc_mul : ((A.coord j : ℝ) + 1) * A.scale ≤ 1 := by
    calc ((A.coord j : ℝ) + 1) * A.scale
        ≤ (2 : ℝ) ^ (A.level : ℤ) * A.scale := mul_le_mul_of_nonneg_right hc1 hs.le
      _ = 1 := h2p
  have hlo : -1 ≤ A.lower j := by
    rw [lower_def]; nlinarith [show (0 : ℝ) ≤ A.coord j from Nat.cast_nonneg _]
  have hhi : A.lower j + 2 * A.scale ≤ 1 := by rw [lower_def]; linarith
  exact ⟨hlo.trans ht.1, ht.2.trans hhi⟩

/-- The root dyadic subcube covers the entire hypercube `unitCube m`. -/
@[simp, grind =] theorem DyadicSubcube.toSet_root (m : ℕ) :
    (DyadicSubcube.root m).toSet = Set.univ := by
  ext x; simp only [mem_toSet_iff, lower_def, root_coord, root_scale, Nat.cast_zero, mul_zero,
    add_zero, mul_one, Set.mem_univ, iff_true]
  intro j; have hx := x.2 j; simp only [Set.mem_Icc] at hx ⊢; constructor <;> linarith

/-- Every dyadic subcube of level `≥ 1` is an axis-aligned closed subcube (`IsSubcube`) of side
length `2 * A.scale`. -/
theorem DyadicSubcube.isSubcube_toSet_of_pos {m : ℕ} (A : DyadicSubcube m) (h : 1 ≤ A.level) :
    IsSubcube A.toSet (2 * A.scale) := by
  rw [isSubcube_iff]
  exact ⟨⟨by have := A.scale_pos; linarith, A.two_mul_scale_le_one h⟩, A.lower,
    A.Icc_subset_unit, A.toSet_def⟩

/-- Every dyadic subcube `A` is nonempty. -/
theorem DyadicSubcube.toSet_nonempty {m : ℕ} (A : DyadicSubcube m) : A.toSet.Nonempty := by
  by_cases h : 1 ≤ A.level
  · exact (A.isSubcube_toSet_of_pos h).nonempty
  · have hl : A.level = 0 := Nat.eq_zero_of_not_pos (by omega)
    have hA : A = DyadicSubcube.root m := by
      ext j
      · exact hl
      · have h0 : A.coord j < 1 := by simpa [hl] using A.coord_lt j
        simp [Nat.lt_one_iff.mp h0]
    rw [hA, toSet_root]; exact ⟨⟨0, fun _ ↦ ⟨by norm_num, by norm_num⟩⟩, Set.mem_univ _⟩

/-- Every dyadic subcube `A.toSet` is Borel measurable. -/
theorem DyadicSubcube.measurableSet_toSet {m : ℕ} (A : DyadicSubcube m) :
    MeasurableSet A.toSet := by
  by_cases h : 1 ≤ A.level
  · exact (A.isSubcube_toSet_of_pos h).measurableSet
  · have hl : A.level = 0 := Nat.eq_zero_of_not_pos (by omega)
    have hA : A = DyadicSubcube.root m := by
      ext j
      · exact hl
      · have h0 : A.coord j < 1 := by simpa [hl] using A.coord_lt j
        simp [Nat.lt_one_iff.mp h0]
    rw [hA, toSet_root]; exact MeasurableSet.univ

/-- Child of a dyadic subcube `A` indexed by a bit vector `b : Fin m → Bool`. -/
def DyadicSubcube.child {m : ℕ} (A : DyadicSubcube m) (b : Fin m → Bool) : DyadicSubcube m where
  level := A.level + 1
  coord := fun j ↦ 2 * A.coord j + if b j then 1 else 0
  coord_lt := fun j ↦ by
    have hc := A.coord_lt j
    rw [pow_succ']
    split_ifs <;> omega

/-- Level of a child subcube is `A.level + 1`. -/
@[simp, grind =] lemma DyadicSubcube.child_level {m : ℕ} (A : DyadicSubcube m)
    (b : Fin m → Bool) : (A.child b).level = A.level + 1 := by unfold DyadicSubcube.child; rfl
/-- Coordinate of a child subcube. -/
@[simp, grind =] lemma DyadicSubcube.child_coord {m : ℕ} (A : DyadicSubcube m)
    (b : Fin m → Bool) (j : Fin m) :
    (A.child b).coord j = 2 * A.coord j + if b j then 1 else 0 := by
  unfold DyadicSubcube.child; rfl
/-- Scale of a child subcube is `A.scale / 2`. -/
@[grind =] lemma DyadicSubcube.child_scale {m : ℕ} (A : DyadicSubcube m)
    (b : Fin m → Bool) : (A.child b).scale = A.scale / 2 := by
  rw [scale_def, child_level, scale_def, Nat.cast_add, Nat.cast_one, neg_add,
    zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), zpow_neg_one, div_eq_mul_inv]

/-- Injectivity of `A.child` in the bit vector `b : Fin m → Bool`. -/
theorem DyadicSubcube.child_injective {m : ℕ} (A : DyadicSubcube m) :
    Function.Injective A.child := by
  intro b₁ b₂ h; funext j
  have hc := congrArg (fun C ↦ C.coord j) h
  rw [child_coord, child_coord] at hc
  cases hb₁ : b₁ j <;> cases hb₂ : b₂ j <;> simp [hb₁, hb₂] at hc ⊢

/-- Finite set of all `2^m` children of a dyadic subcube `A`. -/
def DyadicSubcube.children {m : ℕ} (A : DyadicSubcube m) : Finset (DyadicSubcube m) :=
  (Finset.univ : Finset (Fin m → Bool)).map ⟨A.child, A.child_injective⟩
/-- Membership characterization for `DyadicSubcube.children`. -/
@[simp, grind =] lemma DyadicSubcube.mem_children_iff {m : ℕ} {A C : DyadicSubcube m} :
    C ∈ A.children ↔ ∃ b : Fin m → Bool, A.child b = C := by
  simp [children]
/-- Every dyadic subcube has exact cardinality `2^m` children. -/
theorem DyadicSubcube.card_children {m : ℕ} (A : DyadicSubcube m) : A.children.card = 2 ^ m := by
  rw [children, Finset.card_map, Finset.card_univ, Fintype.card_pi]
  simp

/-- Each child of `A` is a subset of `A.toSet`. -/
theorem DyadicSubcube.child_toSet_subset {m : ℕ} (A : DyadicSubcube m) (b : Fin m → Bool) :
    (A.child b).toSet ⊆ A.toSet := by
  intro x hx j
  have hxj := (mem_toSet_iff _ _).mp hx j
  rw [lower_def, child_coord, child_scale] at hxj
  have hs := A.scale_pos
  have hsplit : 2 * ((2 * A.coord j + if b j then 1 else 0 : ℕ) : ℝ) * (A.scale / 2) =
      2 * (A.coord j : ℝ) * A.scale + (if b j then 1 else 0 : ℝ) * A.scale := by
    push_cast; split_ifs <;> ring
  rw [hsplit] at hxj
  rw [lower_def]; simp only [Set.mem_Icc] at hxj ⊢
  split_ifs at hxj with hb
  · exact ⟨by linarith, by linarith⟩
  · exact ⟨by linarith, by linarith⟩

/-- Union of the `2^m` children of `A` equals `A.toSet`. -/
theorem DyadicSubcube.biUnion_children_toSet {m : ℕ} (A : DyadicSubcube m) :
    (⋃ C ∈ A.children, C.toSet) = A.toSet := by
  apply Set.Subset.antisymm
  · intro x hx
    simp only [Set.mem_iUnion, mem_children_iff, exists_prop] at hx
    rcases hx with ⟨C, ⟨b, rfl⟩, hxc⟩
    exact A.child_toSet_subset b hxc
  · intro x hx
    let b : Fin m → Bool := fun j ↦ decide (A.lower j + A.scale ≤ x.1 j)
    refine Set.mem_iUnion.mpr ⟨A.child b, Set.mem_iUnion.mpr ⟨mem_children_iff.mpr ⟨b, rfl⟩, ?_⟩⟩
    intro j
    have hxj := (mem_toSet_iff _ _).mp hx j
    rw [lower_def, child_coord, child_scale]
    have hsplit : 2 * ((2 * A.coord j + if b j then 1 else 0 : ℕ) : ℝ) * (A.scale / 2) =
        2 * (A.coord j : ℝ) * A.scale + (if b j then 1 else 0 : ℝ) * A.scale := by
      push_cast; split_ifs <;> ring
    rw [hsplit]
    rw [lower_def] at hxj
    simp only [Set.mem_Icc] at hxj ⊢
    by_cases hmid : A.lower j + A.scale ≤ x.1 j
    · have hbt : b j = true := decide_eq_true hmid
      rw [hbt]; simp only [↓reduceIte, one_mul]
      rw [lower_def] at hmid
      exact ⟨by linarith, by linarith⟩
    · have hbf : b j = false := decide_eq_false hmid
      rw [hbf]; simp only [Bool.false_eq_true, ↓reduceIte, zero_mul, add_zero]
      rw [lower_def] at hmid
      exact ⟨by linarith, by linarith⟩

/-- Finite set of all dyadic subcubes of `unitCube m` at exact level `L`. -/
private def dyadicLevel (m : ℕ) : ℕ → Finset (DyadicSubcube m)
  | 0 => {DyadicSubcube.root m}
  | L + 1 => (dyadicLevel m L).biUnion DyadicSubcube.children

private lemma mem_dyadicLevel {m L : ℕ} {A : DyadicSubcube m} :
    A ∈ dyadicLevel m L ↔ A.level = L := by
  induction L generalizing A with
  | zero =>
    constructor
    · intro h
      have : A = DyadicSubcube.root m := by simpa [dyadicLevel] using h
      simp [this]
    · intro h
      have hr : A = DyadicSubcube.root m := by
        ext j
        · exact h
        · have := A.coord_lt j; rw [h] at this; simp [Nat.lt_one_iff.mp this]
      simp [dyadicLevel, hr]
  | succ L ih =>
    constructor
    · intro h
      rcases Finset.mem_biUnion.mp h with ⟨P, hP, hC⟩
      rcases DyadicSubcube.mem_children_iff.mp hC with ⟨b, rfl⟩
      simpa using congrArg Nat.succ (ih.mp hP)
    · intro h
      let P : DyadicSubcube m :=
        { level := L
          coord := fun j ↦ A.coord j / 2
          coord_lt := fun j ↦ by
            have := A.coord_lt j; rw [h, pow_succ'] at this; omega }
      let b : Fin m → Bool := fun j ↦ decide (A.coord j % 2 = 1)
      have hPb : P.child b = A := by
        ext j
        · exact h.symm
        · dsimp only [DyadicSubcube.child, P, b]
          by_cases hodd : A.coord j % 2 = 1
          · simp [decide_eq_true hodd]; omega
          · simp [decide_eq_false hodd]; omega
      exact Finset.mem_biUnion.mpr ⟨P, ih.mpr rfl, DyadicSubcube.mem_children_iff.mpr ⟨b, hPb⟩⟩

private lemma card_dyadicLevel_le (m L : ℕ) : (dyadicLevel m L).card ≤ 2 ^ (m * L) := by
  induction L with
  | zero => simp [dyadicLevel]
  | succ L ih =>
    refine (Finset.card_biUnion_le).trans ?_
    calc ∑ A ∈ dyadicLevel m L, A.children.card
        = (dyadicLevel m L).card * 2 ^ m := by
          simp [DyadicSubcube.card_children]
      _ ≤ 2 ^ (m * L) * 2 ^ m := Nat.mul_le_mul_right _ ih
      _ = 2 ^ (m * (L + 1)) := by rw [← pow_add, mul_add, mul_one]

/-- Finite set of all dyadic subcubes of `unitCube m` with `level ≤ L`. -/
def dyadicSubcubesUpTo (m L : ℕ) : Finset (DyadicSubcube m) :=
  (Finset.range (L + 1)).biUnion (dyadicLevel m)

/-- Exact level membership in `dyadicSubcubesUpTo m L`. -/
theorem mem_dyadicSubcubesUpTo {m L : ℕ} {A : DyadicSubcube m} :
    A ∈ dyadicSubcubesUpTo m L ↔ A.level ≤ L := by
  simp only [dyadicSubcubesUpTo, Finset.mem_biUnion, Finset.mem_range, Nat.lt_succ_iff,
    mem_dyadicLevel]
  exact ⟨fun ⟨ℓ, hℓ, hEq⟩ ↦ hEq ▸ hℓ, fun h ↦ ⟨A.level, h, rfl⟩⟩

/-- Cardinality bound `(dyadicSubcubesUpTo m L).card ≤ 2 ^ (m * (L + 1))` for `1 ≤ m`. -/
theorem card_dyadicSubcubesUpTo_le {m : ℕ} (hm : 1 ≤ m) (L : ℕ) :
    (dyadicSubcubesUpTo m L).card ≤ 2 ^ (m * (L + 1)) := by
  have h1 : (dyadicSubcubesUpTo m L).card ≤ ∑ ℓ ∈ Finset.range (L + 1), 2 ^ (m * ℓ) := by
    refine (Finset.card_biUnion_le).trans ?_
    exact Finset.sum_le_sum fun ℓ _ ↦ card_dyadicLevel_le m ℓ
  have h2 : ∀ K : ℕ, ∑ ℓ ∈ Finset.range (K + 1), 2 ^ (m * ℓ) ≤ 2 ^ (m * (K + 1)) := by
    intro K
    induction K with
    | zero =>
      simp only [zero_add, Finset.range_one, Finset.sum_singleton, mul_zero, pow_zero, mul_one]
      exact Nat.one_le_pow m 2 (by norm_num)
    | succ K ihK =>
      rw [Finset.sum_range_succ]
      have hge : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := (pow_one 2).symm
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
      calc ∑ ℓ ∈ Finset.range (K + 1), 2 ^ (m * ℓ) + 2 ^ (m * (K + 1))
          ≤ 2 ^ (m * (K + 1)) + 2 ^ (m * (K + 1)) := Nat.add_le_add_right ihK _
        _ = 2 * 2 ^ (m * (K + 1)) := by ring
        _ ≤ 2 ^ m * 2 ^ (m * (K + 1)) := Nat.mul_le_mul_right _ hge
        _ = 2 ^ (m * (K + 1 + 1)) := by rw [← pow_add]; ring_nf
  exact h1.trans (h2 L)

/-- Any partition `part : Finset (DyadicSubcube m)` covering `unitCube m` preserves coverage
when splitting a leaf `A₀` into its `2^m` children. -/
theorem cover_sdiff_insert_children {m : ℕ} (part : Finset (DyadicSubcube m))
    (hcover : ∀ x : unitCube m, ∃ A ∈ part, x ∈ A.toSet) (A₀ : DyadicSubcube m) :
    ∀ x : unitCube m, ∃ A ∈ (part.erase A₀) ∪ A₀.children, x ∈ A.toSet := by
  intro x
  obtain ⟨A, hA, hxA⟩ := hcover x
  by_cases hEq : A = A₀
  · subst hEq
    have hmem : x ∈ ⋃ C ∈ A.children, C.toSet := by rw [A.biUnion_children_toSet]; exact hxA
    rcases Set.mem_iUnion.mp hmem with ⟨C, hC⟩
    rcases Set.mem_iUnion.mp hC with ⟨hCc, hxC⟩
    exact ⟨C, Finset.mem_union_right _ hCc, hxC⟩
  · exact ⟨A, Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hEq, hA⟩), hxA⟩

/-- Ancestor relation on `DyadicSubcube m`: `A` is an ancestor of `B`. -/
def DyadicSubcube.isAncestor {m : ℕ} (A B : DyadicSubcube m) : Prop :=
  A.level ≤ B.level ∧ ∀ j : Fin m, B.coord j / 2 ^ (B.level - A.level) = A.coord j

lemma DyadicSubcube.isAncestor_def {m : ℕ} (A B : DyadicSubcube m) :
    A.isAncestor B ↔
      A.level ≤ B.level ∧ ∀ j : Fin m, B.coord j / 2 ^ (B.level - A.level) = A.coord j := by
  unfold DyadicSubcube.isAncestor; rfl

theorem DyadicSubcube.isAncestor_refl {m : ℕ} (A : DyadicSubcube m) : A.isAncestor A := by
  rw [isAncestor_def]; refine ⟨le_rfl, fun j ↦ by simp⟩

theorem DyadicSubcube.isAncestor_child {m : ℕ} (A : DyadicSubcube m) (b : Fin m → Bool) :
    A.isAncestor (A.child b) := by
  rw [isAncestor_def, child_level]
  refine ⟨Nat.le_succ A.level, fun j ↦ ?_⟩
  rw [Nat.add_sub_cancel_left, pow_one, child_coord]
  cases hb : b j <;> simp; omega

theorem DyadicSubcube.isAncestor_trans {m : ℕ} {A B C : DyadicSubcube m}
    (hAB : A.isAncestor B) (hBC : B.isAncestor C) : A.isAncestor C := by
  rw [isAncestor_def] at hAB hBC ⊢
  refine ⟨hAB.1.trans hBC.1, fun j ↦ ?_⟩
  have heq : C.level - A.level = (C.level - B.level) + (B.level - A.level) := by omega
  rw [heq, pow_add, ← Nat.div_div_eq_div_mul, hBC.2 j, hAB.2 j]

/-- Common descendants force ancestry comparability. -/
theorem DyadicSubcube.ancestor_comparable {m : ℕ} {A B C : DyadicSubcube m}
    (hAC : A.isAncestor C) (hBC : B.isAncestor C) : A.isAncestor B ∨ B.isAncestor A := by
  rw [isAncestor_def] at hAC hBC
  by_cases hAB : A.level ≤ B.level
  · left; rw [isAncestor_def]; refine ⟨hAB, fun j ↦ ?_⟩
    have h1 : C.level - A.level = (C.level - B.level) + (B.level - A.level) := by omega
    rw [← hBC.2 j, Nat.div_div_eq_div_mul, ← pow_add, ← h1, hAC.2 j]
  · right; rw [isAncestor_def]; refine ⟨Nat.le_of_not_le hAB, fun j ↦ ?_⟩
    have h1 : C.level - B.level = (C.level - A.level) + (A.level - B.level) := by omega
    rw [← hAC.2 j, Nat.div_div_eq_div_mul, ← pow_add, ← h1, hBC.2 j]

/-- An ancestor of `B` of the same level equals `B`. -/
theorem DyadicSubcube.eq_of_isAncestor_of_le {m : ℕ} {A B : DyadicSubcube m}
    (hAB : A.isAncestor B) (hBA : B.level ≤ A.level) : A = B := by
  rw [isAncestor_def] at hAB
  have hL : A.level = B.level := le_antisymm hAB.1 hBA
  ext j
  · exact hL
  · have := hAB.2 j; rw [hL, Nat.sub_self, pow_zero, Nat.div_one] at this; exact this.symm

/-- A dyadic partition of `unitCube m` is a finite set of pairwise incomparable dyadic subcubes
whose closed sets cover `unitCube m`. -/
structure DyadicPartition (m : ℕ) where
  /-- Active leaf regions of the dyadic partition tree. -/
  regions : Finset (DyadicSubcube m)
  /-- Coverage of `unitCube m`. -/
  cover : ∀ x : unitCube m, ∃ A ∈ regions, x ∈ A.toSet
  /-- Pairwise incomparability in the dyadic tree. -/
  antichain : ∀ A ∈ regions, ∀ B ∈ regions, A.isAncestor B → A = B

/-- Initial dyadic partition `{DyadicSubcube.root m}`. -/
def DyadicPartition.init (m : ℕ) : DyadicPartition m where
  regions := {DyadicSubcube.root m}
  cover := fun x ↦ ⟨DyadicSubcube.root m, Finset.mem_singleton_self _, by simp⟩
  antichain := fun A hA B hB _ ↦ by
    rw [Finset.mem_singleton.mp hA, Finset.mem_singleton.mp hB]

/-- Splitting a region `A₀ ∈ P.regions` produces a valid `DyadicPartition m`. -/
def DyadicPartition.split {m : ℕ} (P : DyadicPartition m) (A₀ : DyadicSubcube m)
    (hA₀ : A₀ ∈ P.regions) : DyadicPartition m where
  regions := (P.regions.erase A₀) ∪ A₀.children
  cover := cover_sdiff_insert_children P.regions P.cover A₀
  antichain := fun A hA B hB hAB ↦ by
    rcases Finset.mem_union.mp hA with hAe | hAc <;> rcases Finset.mem_union.mp hB with hBe | hBc
    · exact P.antichain A (Finset.mem_of_mem_erase hAe) B (Finset.mem_of_mem_erase hBe) hAB
    · rcases DyadicSubcube.mem_children_iff.mp hBc with ⟨b, rfl⟩
      have hAB0 : A.isAncestor A₀ ∨ A₀.isAncestor A :=
        DyadicSubcube.ancestor_comparable hAB (A₀.isAncestor_child b)
      rcases hAB0 with hAA0 | hA0A
      · have hEq : A = A₀ := P.antichain A (Finset.mem_of_mem_erase hAe) A₀ hA₀ hAA0
        exact absurd hEq (Finset.ne_of_mem_erase hAe)
      · have hEq : A₀ = A := P.antichain A₀ hA₀ A (Finset.mem_of_mem_erase hAe) hA0A
        exact absurd hEq.symm (Finset.ne_of_mem_erase hAe)
    · rcases DyadicSubcube.mem_children_iff.mp hAc with ⟨b, rfl⟩
      have hA0B := DyadicSubcube.isAncestor_trans (A₀.isAncestor_child b) hAB
      have hEq := P.antichain A₀ hA₀ B (Finset.mem_of_mem_erase hBe) hA0B
      subst hEq
      have hle : A₀.level + 1 ≤ A₀.level := by simpa using hAB.1
      omega
    · rcases DyadicSubcube.mem_children_iff.mp hAc with ⟨b₁, rfl⟩
      rcases DyadicSubcube.mem_children_iff.mp hBc with ⟨b₂, rfl⟩
      exact DyadicSubcube.eq_of_isAncestor_of_le hAB (by simp)

end DyadicTree

/-! ### 2. Algorithm 1 Trace, Splitting Budget, Region Count, and Depth -/

section AlgorithmAndTotalRegions

/-- Maximum dyadic level reachable in `n` steps with splitting threshold parameter `b > 0`:
`1 + Nat.ceil (Real.logb 2 n / b)`. -/
def maxReachableLevel (n : ℕ) (b : ℝ) : ℕ :=
  1 + Nat.ceil (Real.logb 2 n / b)
/-- Definitional equality for `maxReachableLevel`. -/
lemma maxReachableLevel_def (n : ℕ) (b : ℝ) :
    maxReachableLevel n b = 1 + Nat.ceil (Real.logb 2 n / b) := by
  unfold maxReachableLevel; rfl
/-- Explicit finite candidate pool cardinality for union-bound confidence width
`\eqref{eq:betachoice}`: `(dyadicSubcubesUpTo m (maxReachableLevel n b)).card`. -/
def candCount (n m : ℕ) (b : ℝ) : ℕ :=
  (dyadicSubcubesUpTo m (maxReachableLevel n b)).card
/-- Definitional equality for `candCount`. -/
lemma candCount_def (n m : ℕ) (b : ℝ) :
    candCount n m b = (dyadicSubcubesUpTo m (maxReachableLevel n b)).card := by
  unfold candCount; rfl
/-- Strict positivity of `candCount n m b` (the root subcube is always included). -/
theorem candCount_pos (n m : ℕ) (b : ℝ) : 0 < candCount n m b := by
  rw [candCount, Finset.card_pos]
  exact ⟨DyadicSubcube.root m, mem_dyadicSubcubesUpTo.mpr (Nat.zero_le _)⟩

/-- Explicit upper bound `candCount n m b ≤ 2 ^ (3 * m) * (n : ℝ) ^ (m / b)` for `1 ≤ n`,
`1 ≤ m`, and `0 < b`. -/
theorem candCount_le_rpow {n m : ℕ} (hn : 1 ≤ n) (hm : 1 ≤ m) {b : ℝ} (hb : 0 < b) :
    (candCount n m b : ℝ) ≤ (2 : ℝ) ^ (3 * m) * (n : ℝ) ^ ((m : ℝ) / b) := by
  have h1 : (candCount n m b : ℝ) ≤ (2 : ℝ) ^ (m * (maxReachableLevel n b + 1)) := by
    exact_mod_cast card_dyadicSubcubesUpTo_le hm (maxReachableLevel n b)
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hlog_nn : 0 ≤ Real.logb 2 n / b :=
    div_nonneg (Real.logb_nonneg (by norm_num) hn1) hb.le
  have hL : (maxReachableLevel n b + 1 : ℝ) ≤ 3 + Real.logb 2 n / b := by
    rw [maxReachableLevel]; push_cast
    linarith [Nat.ceil_lt_add_one hlog_nn]
  have hr2 : (2 : ℝ) ^ (m * (maxReachableLevel n b + 1)) =
      (2 : ℝ) ^ ((m * (maxReachableLevel n b + 1) : ℕ) : ℝ) := by
    rw [Real.rpow_natCast]
  have hpow_le : ((2 : ℝ) ^ (m * (maxReachableLevel n b + 1))) ≤
      (2 : ℝ) ^ ((m : ℝ) * (3 + Real.logb 2 n / b)) := by
    rw [hr2]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    exact mul_le_mul_of_nonneg_left hL (Nat.cast_nonneg m)
  have hrw : (2 : ℝ) ^ ((m : ℝ) * (3 + Real.logb 2 n / b)) =
      (2 : ℝ) ^ (3 * m) * (n : ℝ) ^ ((m : ℝ) / b) := by
    have h2n : (2 : ℝ) ^ Real.logb 2 n = (n : ℝ) := Real.rpow_logb (by norm_num) (by norm_num) hnp
    rw [mul_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have h3 : (2 : ℝ) ^ ((m : ℝ) * 3) = (2 : ℝ) ^ (3 * m) := by
      rw [show (m : ℝ) * 3 = ((3 * m : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    have hexp : (m : ℝ) * (Real.logb 2 n / b) = Real.logb 2 n * ((m : ℝ) / b) := by ring
    rw [h3, hexp, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), h2n]
  exact h1.trans (hpow_le.trans_eq hrw)

/-- Confidence radius `\beta_t^A(N)` (`\eqref{eq:betachoice}`) using the sound union bound
over all `candCount n m b` reachable dyadic subcubes. -/
def regionBeta {m : ℕ} (k : unitCube m → unitCube m → ℝ) (n : ℕ) (b lam R B eps delta : ℝ)
    (A : DyadicSubcube m) (N : ℕ) : ℝ :=
  (R / Real.sqrt lam) * Real.sqrt (2 * (Real.log ((candCount n m b : ℝ) / delta) +
    maxInfoGain k A.toSet lam N)) + B + eps * Real.sqrt ((N : ℝ) / lam)

lemma regionBeta_def {m : ℕ} (k : unitCube m → unitCube m → ℝ) (n : ℕ) (b lam R B eps delta : ℝ)
    (A : DyadicSubcube m) (N : ℕ) :
    regionBeta k n b lam R B eps delta A N =
      (R / Real.sqrt lam) * Real.sqrt (2 * (Real.log ((candCount n m b : ℝ) / delta) +
        maxInfoGain k A.toSet lam N)) + B + eps * Real.sqrt ((N : ℝ) / lam) := by
  unfold regionBeta; rfl

/-- Boolean mask indicating whether round `s` chose region `A` at outcome `ω`. -/
def regionMask {Ω : Type*} {m : ℕ} (selReg : ℕ → Ω → DyadicSubcube m)
    (A : DyadicSubcube m) (s : ℕ) (ω : Ω) : Bool :=
  decide (selReg s ω = A)

@[simp, grind =] lemma regionMask_eq_true_iff {Ω : Type*} {m : ℕ}
    (selReg : ℕ → Ω → DyadicSubcube m) (A : DyadicSubcube m) (s : ℕ) (ω : Ω) :
    regionMask selReg A s ω = true ↔ selReg s ω = A := by
  unfold regionMask; simp

@[simp, grind =] lemma regionMask_eq_false_iff {Ω : Type*} {m : ℕ}
    (selReg : ℕ → Ω → DyadicSubcube m) (A : DyadicSubcube m) (s : ℕ) (ω : Ω) :
    regionMask selReg A s ω = false ↔ selReg s ω ≠ A := by
  unfold regionMask; simp

/-- Local pull count `N_t^A(ω) = #{s < t | selReg s ω = A}` before round `t`. -/
def localCount {Ω : Type*} {m : ℕ} (selReg : ℕ → Ω → DyadicSubcube m)
    (A : DyadicSubcube m) (t : ℕ) (ω : Ω) : ℕ :=
  activeCount (regionMask selReg A) t ω

lemma localCount_def {Ω : Type*} {m : ℕ} (selReg : ℕ → Ω → DyadicSubcube m)
    (A : DyadicSubcube m) (t : ℕ) (ω : Ω) :
    localCount selReg A t ω = activeCount (regionMask selReg A) t ω := by
  unfold localCount; rfl

@[simp, grind =] lemma localCount_zero {Ω : Type*} {m : ℕ}
    (selReg : ℕ → Ω → DyadicSubcube m) (A : DyadicSubcube m) (ω : Ω) :
    localCount selReg A 0 ω = 0 := by
  rw [localCount_def, activeCount_zero]

@[simp, grind =] lemma localCount_succ {Ω : Type*} {m : ℕ}
    (selReg : ℕ → Ω → DyadicSubcube m) (A : DyadicSubcube m) (t : ℕ) (ω : Ω) :
    localCount selReg A (t + 1) ω =
      if selReg t ω = A then localCount selReg A t ω + 1 else localCount selReg A t ω := by
  rw [localCount_def, localCount_def, activeCount_succ]
  by_cases h : selReg t ω = A <;> simp [regionMask, h]

lemma localCount_mono {Ω : Type*} {m : ℕ} (selReg : ℕ → Ω → DyadicSubcube m)
    (A : DyadicSubcube m) {t₁ t₂ : ℕ} (h : t₁ ≤ t₂) (ω : Ω) :
    localCount selReg A t₁ ω ≤ localCount selReg A t₂ ω :=
  activeCount_mono (regionMask selReg A) h ω

lemma localCount_le {Ω : Type*} {m : ℕ} (selReg : ℕ → Ω → DyadicSubcube m)
    (A : DyadicSubcube m) (t : ℕ) (ω : Ω) :
    localCount selReg A t ω ≤ t :=
  activeCount_le (regionMask selReg A) t ω

/-- Local count equals cardinality of `{s ∈ Finset.range t | selReg s ω = A}`. -/
lemma localCount_eq_card_filter {Ω : Type*} {m : ℕ} (selReg : ℕ → Ω → DyadicSubcube m)
    (A : DyadicSubcube m) (t : ℕ) (ω : Ω) :
    localCount selReg A t ω = (Finset.filter (fun s ↦ selReg s ω = A) (Finset.range t)).card := by
  induction t with
  | zero => simp
  | succ t ih =>
    rw [localCount_succ, Finset.range_add_one, Finset.filter_insert]
    by_cases h : selReg t ω = A
    · simp only [h, ↓reduceIte, Finset.card_insert_of_notMem
        (by simp : t ∉ Finset.filter (fun s ↦ selReg s ω = A) (Finset.range t)), ih]
    · simp [h, ih]

/-- Specification structure for an execution trace of Algorithm 1 over
horizon `n`, parameters `(b, lam, R, B, eps, delta)`, kernel `k`, and filtration `ℱ`. -/
structure PiMisspecGPUCBTrace {Ω : Type*} {mΩ : MeasurableSpace Ω} (ℱ : Filtration ℕ mΩ)
    {m : ℕ} (k : unitCube m → unitCube m → ℝ) (n : ℕ) (b lam R B eps delta : ℝ) where
  /-- Active dyadic partition `A_t` at step `t`. -/
  activePart : ℕ → Ω → Finset (DyadicSubcube m)
  /-- Selected active region `A_t ∈ activePart t ω` at step `t`. -/
  selReg : ℕ → Ω → DyadicSubcube m
  /-- Selected query point `x_t ∈ (selReg t ω).toSet` at step `t`. -/
  selPt : ℕ → Ω → unitCube m
  /-- Observed reward `y_t` at step `t`. -/
  obs : ℕ → Ω → ℝ
  /-- Sub-Gaussian observation noise `η_t = y_t - f(x_t)`. -/
  noise : ℕ → Ω → ℝ
  /-- Each `activePart t` covers `unitCube m`. -/
  part_cover : ∀ t ω (x : unitCube m), ∃ A ∈ activePart t ω, x ∈ A.toSet
  /-- Initial partition at `t = 0` is `{DyadicSubcube.root m}`. -/
  part_init : ∀ ω, activePart 0 ω = {DyadicSubcube.root m}
  /-- Splitting transition rule from step `t` to `t + 1`. -/
  part_step : ∀ t ω, activePart (t + 1) ω =
    if (selReg t ω).scale ^ (-b) ≤ ((localCount selReg (selReg t ω) t ω + 1 : ℕ) : ℝ)
    then ((activePart t ω).erase (selReg t ω)) ∪ (selReg t ω).children
    else activePart t ω
  /-- Selected region belongs to the active partition at step `t`. -/
  selReg_mem : ∀ t ω, selReg t ω ∈ activePart t ω
  /-- Selected query point lies inside the selected region. -/
  selPt_mem : ∀ t ω, selPt t ω ∈ (selReg t ω).toSet
  /-- Joint UCB maximization across all active regions `A ∈ activePart t ω` and `x ∈ A.toSet`. -/
  ucb_opt : ∀ t < n, ∀ ω, ∀ A ∈ activePart t ω, ∀ x ∈ A.toSet,
    unnormKRR k (activeQueries selPt (regionMask selReg A) t ω)
      (activeObs obs (regionMask selReg A) t ω) lam x +
      regionBeta k n b lam R B eps delta A (localCount selReg A t ω) *
        unnormPosteriorStd k (activeQueries selPt (regionMask selReg A) t ω) lam x ≤
    unnormKRR k (activeQueries selPt (regionMask selReg (selReg t ω)) t ω)
      (activeObs obs (regionMask selReg (selReg t ω)) t ω) lam (selPt t ω) +
      regionBeta k n b lam R B eps delta (selReg t ω) (localCount selReg (selReg t ω) t ω) *
        unnormPosteriorStd k (activeQueries selPt (regionMask selReg (selReg t ω)) t ω) lam
          (selPt t ω)
  /-- `ℱ t`-measurability of `selReg t`. -/
  measurable_selReg : ∀ t, Measurable[ℱ t] (fun ω ↦ (selReg t ω).level) ∧
    ∀ j : Fin m, Measurable[ℱ t] (fun ω ↦ (selReg t ω).coord j)
  /-- `ℱ t`-measurability of `selPt t`. -/
  measurable_selPt : ∀ t, Measurable[ℱ t] (selPt t)
  /-- `ℱ (t + 1)`-measurability of `noise t`. -/
  measurable_noise : ∀ t, Measurable[ℱ (t + 1)] (noise t)

/-- Set of regions that split during rounds `0 ≤ t < n` (`\Bs_n` in `lem:totalreg`). -/
def splitSet {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ} {b lam R B eps delta : ℝ}
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (ω : Ω) :
    Finset (DyadicSubcube m) :=
  (Finset.range n).image (fun t ↦ tr.selReg t ω) |>.filter fun A ↦
    ∃ t ∈ Finset.range n, tr.selReg t ω = A ∧
      A.scale ^ (-b) ≤ ((localCount tr.selReg A t ω + 1 : ℕ) : ℝ)

/-- Total visited regions `\widetilde \As_n = \bigcup_{t < n} \As_t`. -/
def visitedRegions {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ} {b lam R B eps delta : ℝ}
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (ω : Ω) :
    Finset (DyadicSubcube m) :=
  (Finset.range n).biUnion (fun t ↦ tr.activePart t ω)
/-- Definitional equality for `visitedRegions`. -/
lemma visitedRegions_def {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ} {b lam R B eps delta : ℝ}
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (ω : Ω) :
    visitedRegions tr ω = (Finset.range n).biUnion (fun t ↦ tr.activePart t ω) := by
  unfold visitedRegions; rfl
/-- Membership characterization for `visitedRegions`. -/
@[simp, grind =] lemma mem_visitedRegions_iff {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ}
    {b lam R B eps delta : ℝ} (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta)
    (ω : Ω) {A : DyadicSubcube m} :
    A ∈ visitedRegions tr ω ↔ ∃ t < n, A ∈ tr.activePart t ω := by
  simp [visitedRegions_def]

lemma root_mem_splitSet {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ} (hn : 1 ≤ n) {b lam R B eps delta : ℝ}
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (ω : Ω) :
    DyadicSubcube.root m ∈ splitSet tr ω := by
  have hmem0 := tr.selReg_mem 0 ω
  rw [tr.part_init ω, Finset.mem_singleton] at hmem0
  rw [splitSet, Finset.mem_filter]
  refine ⟨Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, hmem0⟩, 0, Finset.mem_range.mpr hn,
    hmem0, ?_⟩
  rw [DyadicSubcube.root_scale, Real.one_rpow, localCount_zero]
  norm_num

lemma visitedRegions_subset {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ} {b lam R B eps delta : ℝ}
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (ω : Ω) :
    visitedRegions tr ω ⊆
      {DyadicSubcube.root m} ∪ (splitSet tr ω).biUnion DyadicSubcube.children := by
  intro A hA
  rcases Finset.mem_biUnion.mp hA with ⟨t, ht, hAt⟩
  rw [Finset.mem_range] at ht
  have hsub : ∀ s < n, ∀ C ∈ tr.activePart s ω,
      C ∈ {DyadicSubcube.root m} ∪ (splitSet tr ω).biUnion DyadicSubcube.children := by
    intro s hs
    induction s with
    | zero =>
      intro C hC
      rw [tr.part_init ω, Finset.mem_singleton] at hC
      subst hC; exact Finset.mem_union_left _ (Finset.mem_singleton_self _)
    | succ s ih =>
      intro C hC
      rw [tr.part_step s ω] at hC
      split_ifs at hC with hsp
      · rcases Finset.mem_union.mp hC with hCe | hCc
        · exact ih (Nat.lt_of_succ_lt hs) C (Finset.mem_of_mem_erase hCe)
        · refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨tr.selReg s ω, ?_, hCc⟩)
          rw [splitSet, Finset.mem_filter]
          exact ⟨Finset.mem_image.mpr ⟨s, Finset.mem_range.mpr (Nat.lt_of_succ_lt hs), rfl⟩,
            s, Finset.mem_range.mpr (Nat.lt_of_succ_lt hs), rfl, hsp⟩
      · exact ih (Nat.lt_of_succ_lt hs) C hC
  exact hsub t ht A hAt

lemma card_visitedRegions_le_splitSet {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ} (hn : 1 ≤ n) {b lam R B eps delta : ℝ}
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (ω : Ω) :
    (visitedRegions tr ω).card ≤ (2 ^ m + 1) * (splitSet tr ω).card := by
  have h1 := Finset.card_le_card (visitedRegions_subset tr ω)
  have h2 : ({DyadicSubcube.root m} ∪ (splitSet tr ω).biUnion DyadicSubcube.children).card ≤
      1 + (splitSet tr ω).card * 2 ^ m := by
    refine (Finset.card_union_le _ _).trans ?_
    rw [Finset.card_singleton]
    refine Nat.add_le_add_left ((Finset.card_biUnion_le).trans ?_) 1
    exact ((Finset.sum_le_sum fun A _ ↦ (DyadicSubcube.card_children A).le).trans_eq (by
      simp)).trans_eq rfl
  have hpos : 1 ≤ (splitSet tr ω).card := Finset.card_pos.mpr ⟨_, root_mem_splitSet hn tr ω⟩
  calc (visitedRegions tr ω).card
      ≤ 1 + (splitSet tr ω).card * 2 ^ m := h1.trans h2
    _ ≤ (splitSet tr ω).card + (splitSet tr ω).card * 2 ^ m := Nat.add_le_add_right hpos _
    _ = (2 ^ m + 1) * (splitSet tr ω).card := by ring

private lemma activePart_antichain {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ} {b lam R B eps delta : ℝ}
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (ω : Ω) :
    ∀ t, ∀ A ∈ tr.activePart t ω, ∀ B ∈ tr.activePart t ω, A.isAncestor B → A = B := by
  intro t; induction t with
  | zero =>
    intro A hA B hB _
    rw [tr.part_init ω, Finset.mem_singleton] at hA hB; rw [hA, hB]
  | succ t ih =>
    let P : DyadicPartition m :=
      { regions := tr.activePart t ω, cover := tr.part_cover t ω, antichain := ih }
    have hsplit : tr.activePart (t + 1) ω =
        if (tr.selReg t ω).scale ^ (-b) ≤
            ((localCount tr.selReg (tr.selReg t ω) t ω + 1 : ℕ) : ℝ)
        then (P.split (tr.selReg t ω) (tr.selReg_mem t ω)).regions
        else P.regions := tr.part_step t ω
    rw [hsplit]; split_ifs
    · exact (P.split (tr.selReg t ω) (tr.selReg_mem t ω)).antichain
    · exact P.antichain

/-- Once `selReg t ω` triggers the splitting rule, no active region at any later step `s ≥ t + 1`
equals `selReg t ω` or is an ancestor of `selReg t ω`. -/
theorem not_ancestor_after_split {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ} {b lam R B eps delta : ℝ}
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (ω : Ω) {t : ℕ}
    (hsp : (tr.selReg t ω).scale ^ (-b) ≤
      ((localCount tr.selReg (tr.selReg t ω) t ω + 1 : ℕ) : ℝ)) :
    ∀ s ≥ t + 1, ∀ C ∈ tr.activePart s ω,
      C ≠ tr.selReg t ω ∧ ¬ C.isAncestor (tr.selReg t ω) := by
  intro s hs; induction s, hs using Nat.le_induction with
  | base =>
    intro C hC
    rw [tr.part_step t ω, ite_eq_left_iff.mpr fun h ↦ absurd hsp h] at hC
    rcases Finset.mem_union.mp hC with hCe | hCc
    · refine ⟨Finset.ne_of_mem_erase hCe, fun hCA ↦ ?_⟩
      exact Finset.ne_of_mem_erase hCe (activePart_antichain tr ω t C
        (Finset.mem_of_mem_erase hCe) (tr.selReg t ω) (tr.selReg_mem t ω) hCA)
    · rcases DyadicSubcube.mem_children_iff.mp hCc with ⟨b', rfl⟩
      refine ⟨fun hEq ↦ by have := congrArg DyadicSubcube.level hEq; simp at this,
        fun hCA ↦ by have := hCA.1; simp at this⟩
  | succ s hs ih =>
    intro C hC; rw [tr.part_step s ω] at hC; split_ifs at hC
    · rcases Finset.mem_union.mp hC with hCe | hCc
      · exact ih C (Finset.mem_of_mem_erase hCe)
      · rcases DyadicSubcube.mem_children_iff.mp hCc with ⟨b', rfl⟩
        have ihs := ih (tr.selReg s ω) (tr.selReg_mem s ω)
        refine ⟨fun hEq ↦ ihs.2 (hEq ▸ (tr.selReg s ω).isAncestor_child b'), fun hCA ↦ ?_⟩
        exact ihs.2 (DyadicSubcube.isAncestor_trans ((tr.selReg s ω).isAncestor_child b') hCA)
    · exact ih C hC

/-- Every split region in `splitSet` consumes at least `A.scale ^ (-b)` disjoint rounds, so
`∑ A ∈ splitSet tr ω, A.scale ^ (-b) ≤ n`. -/
theorem split_budget_sum_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ} {b lam R B eps delta : ℝ}
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (ω : Ω) :
    ∑ A ∈ splitSet tr ω, A.scale ^ (-b) ≤ (n : ℝ) := by
  have hex : ∀ A ∈ splitSet tr ω, ∃ t < n, tr.selReg t ω = A ∧
      A.scale ^ (-b) ≤ ((localCount tr.selReg A t ω + 1 : ℕ) : ℝ) := by
    intro A hA; rw [splitSet, Finset.mem_filter] at hA
    rcases hA.2 with ⟨t, ht, hEq, hsp⟩; exact ⟨t, Finset.mem_range.mp ht, hEq, hsp⟩
  choose tSplit htSplit_lt htSplit_eq htSplit_sp using hex
  let S : DyadicSubcube m → Finset ℕ := fun A ↦
    if hA : A ∈ splitSet tr ω then
      insert (tSplit A hA) (Finset.filter (fun s ↦ tr.selReg s ω = A) (Finset.range (tSplit A hA)))
    else ∅
  have hS_sub : ∀ A ∈ splitSet tr ω, S A ⊆ Finset.range n := by
    intro A hA s hs; dsimp only [S] at hs; split_ifs at hs
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hs
    rcases hs with rfl | ⟨hs, _⟩
    · exact Finset.mem_range.mpr (htSplit_lt A hA)
    · exact Finset.mem_range.mpr (hs.trans (htSplit_lt A hA))
  have hS_val : ∀ A ∈ splitSet tr ω, ∀ s ∈ S A, tr.selReg s ω = A := by
    intro A hA s hs; dsimp only [S] at hs; split_ifs at hs
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hs
    rcases hs with rfl | ⟨_, hEq⟩
    · exact htSplit_eq A hA
    · exact hEq
  have hS_disj : (splitSet tr ω : Set (DyadicSubcube m)).PairwiseDisjoint S := by
    intro A hA B hB hAB; change Disjoint (S A) (S B); rw [Finset.disjoint_left]
    intro s hsA hsB; exact hAB ((hS_val A hA s hsA).symm.trans (hS_val B hB s hsB))
  have hS_card : ∀ A ∈ splitSet tr ω, A.scale ^ (-b) ≤ ((S A).card : ℝ) := by
    intro A hA; dsimp only [S]; split_ifs
    rw [Finset.card_insert_of_notMem (by simp), ← localCount_eq_card_filter]; exact htSplit_sp A hA
  calc ∑ A ∈ splitSet tr ω, A.scale ^ (-b)
      ≤ ∑ A ∈ splitSet tr ω, ((S A).card : ℝ) := Finset.sum_le_sum hS_card
    _ = (((splitSet tr ω).biUnion S).card : ℝ) := by
        norm_cast; rw [Finset.card_biUnion hS_disj]
    _ ≤ ((Finset.range n).card : ℝ) := by
        norm_cast; exact Finset.card_le_card (Finset.biUnion_subset.mpr hS_sub)
    _ = (n : ℝ) := by simp

private lemma splitSet_level_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ} (hn : 1 ≤ n) {b lam R B eps delta : ℝ}
    (hb : 0 < b) (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (ω : Ω)
    {A : DyadicSubcube m} (hA : A ∈ splitSet tr ω) :
    (A.level : ℝ) ≤ Real.logb 2 n / b := by
  have hterm : A.scale ^ (-b) ≤ (n : ℝ) := by
    have hnn : ∀ C ∈ splitSet tr ω, 0 ≤ C.scale ^ (-b) := fun C _ ↦
      Real.rpow_nonneg C.scale_pos.le (-b)
    exact (Finset.single_le_sum hnn hA).trans (split_budget_sum_le tr ω)
  have hpow : (2 : ℝ) ^ ((A.level : ℝ) * b) ≤ (n : ℝ) := by
    have heq : (2 : ℝ) ^ ((A.level : ℝ) * b) = A.scale ^ (-b) := by
      rw [DyadicSubcube.scale_def, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1; push_cast; ring
    exact heq ▸ hterm
  have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlog : (A.level : ℝ) * b ≤ Real.logb 2 n :=
    (Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) hnp).mpr hpow
  exact (le_div_iff₀ hb).mpr hlog

/-- Every region in `visitedRegions tr ω` has dyadic level at most `1 + Real.logb 2 n / b`
(and at most `maxReachableLevel n b`, hence belongs to
`dyadicSubcubesUpTo m (maxReachableLevel n b)`). Note: this is the sharp depth bound, replacing
the false claim `L = ⌈log_2(n) / (b + m)⌉` on `main.tex:1162`. -/
theorem visitedRegions_level_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ} (hn : 1 ≤ n) {b lam R B eps delta : ℝ}
    (hb : 0 < b) (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (ω : Ω)
    {A : DyadicSubcube m} (hA : A ∈ visitedRegions tr ω) :
    (A.level : ℝ) ≤ 1 + Real.logb 2 n / b := by
  have hsub := visitedRegions_subset tr ω hA
  rcases Finset.mem_union.mp hsub with hr | hc
  · rw [Finset.mem_singleton.mp hr, DyadicSubcube.root_level, Nat.cast_zero]
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [div_nonneg (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hn1) hb.le]
  · rcases Finset.mem_biUnion.mp hc with ⟨P, hPs, hPc⟩
    rcases DyadicSubcube.mem_children_iff.mp hPc with ⟨b', rfl⟩
    rw [DyadicSubcube.child_level, Nat.cast_add, Nat.cast_one]
    linarith [splitSet_level_le hn hb tr ω hPs]

theorem visitedRegions_mem_dyadicSubcubesUpTo {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {b lam R B eps delta : ℝ} (hb : 0 < b)
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (ω : Ω)
    {A : DyadicSubcube m} (hA : A ∈ visitedRegions tr ω) :
    A ∈ dyadicSubcubesUpTo m (maxReachableLevel n b) := by
  rw [mem_dyadicSubcubesUpTo, maxReachableLevel]
  have hlev := visitedRegions_level_le hn hb tr ω hA
  rcases eq_or_ne A.level 0 with h0 | hpos
  · omega
  · have hsub : ((A.level - 1 : ℕ) : ℝ) ≤ Real.logb 2 n / b := by
      rw [Nat.cast_sub (Nat.one_le_iff_ne_zero.mpr hpos), Nat.cast_one]; linarith
    have hlt : ((A.level - 1 : ℕ) : ℝ) < ((Nat.ceil (Real.logb 2 n / b) + 1 : ℕ) : ℝ) := by
      push_cast; exact lt_of_le_of_lt (hsub.trans (Nat.le_ceil _)) (by linarith)
    have hc : A.level - 1 < Nat.ceil (Real.logb 2 n / b) + 1 := by exact_mod_cast hlt
    omega

/-- Sharp cardinality bound `(dyadicSubcubesUpTo m L).card ≤ 2 * 2 ^ (m * L)` for `1 ≤ m`. -/
theorem card_dyadicSubcubesUpTo_le_two_mul {m : ℕ} (hm : 1 ≤ m) (L : ℕ) :
    (dyadicSubcubesUpTo m L).card ≤ 2 * 2 ^ (m * L) := by
  have h1 : (dyadicSubcubesUpTo m L).card ≤ ∑ ℓ ∈ Finset.range (L + 1), 2 ^ (m * ℓ) :=
    (Finset.card_biUnion_le).trans (Finset.sum_le_sum fun ℓ _ ↦ card_dyadicLevel_le m ℓ)
  have h2 : ∀ K : ℕ, ∑ ℓ ∈ Finset.range (K + 1), 2 ^ (m * ℓ) ≤ 2 * 2 ^ (m * K) := by
    intro K; induction K with | zero => simp | succ K ihK =>
      rw [Finset.sum_range_succ]
      have hge : 2 ≤ 2 ^ m :=
        (pow_one 2).symm.trans_le (Nat.pow_le_pow_right (by norm_num) hm)
      have hmul : 2 * 2 ^ (m * K) ≤ 2 ^ (m * (K + 1)) :=
        (Nat.mul_le_mul_right _ hge).trans_eq (by rw [← pow_add]; ring_nf)
      linarith
  exact h1.trans (h2 L)

/-- **Region-split bound (`\label{lem:totalreg}`, first step)**:
`(splitSet tr ω).card ≤ 3 * (n : ℝ) ^ (m / (m + b))` whenever `1 ≤ m`, `1 ≤ n`, `0 < b`. -/
theorem card_splitSet_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {m : ℕ} (hm : 1 ≤ m) {k : unitCube m → unitCube m → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {b lam R B eps delta : ℝ} (hb : 0 < b)
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (ω : Ω) :
    ((splitSet tr ω).card : ℝ) ≤ 3 * (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + b)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hmb : (0 : ℝ) < (m : ℝ) + b := by positivity
  have hdiv_nn : 0 ≤ Real.logb 2 n / ((m : ℝ) + b) :=
    div_nonneg (Real.logb_nonneg (by norm_num) hn1) hmb.le
  set L : ℕ := Nat.floor (Real.logb 2 n / ((m : ℝ) + b))
  have hL_le : (L : ℝ) ≤ Real.logb 2 n / ((m : ℝ) + b) := Nat.floor_le hdiv_nn
  have hL_gt : Real.logb 2 n / ((m : ℝ) + b) < (L : ℝ) + 1 := Nat.lt_floor_add_one _
  let low := (splitSet tr ω).filter (fun A ↦ A.level ≤ L)
  let high := (splitSet tr ω).filter (fun A ↦ L + 1 ≤ A.level)
  have hcard_split : (splitSet tr ω).card ≤ low.card + high.card := by
    rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega)]
    exact Finset.card_le_card fun A hA ↦ by
      by_cases hle : A.level ≤ L
      · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hA, hle⟩)
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hA, by omega⟩)
  have hlow_sub : low ⊆ dyadicSubcubesUpTo m L := fun A hA ↦
    mem_dyadicSubcubesUpTo.mpr (Finset.mem_filter.mp hA).2
  have hlow_card : (low.card : ℝ) ≤ 2 * (2 : ℝ) ^ (m * L) := by
    exact_mod_cast (Finset.card_le_card hlow_sub).trans (card_dyadicSubcubesUpTo_le_two_mul hm L)
  have hlow_rpow : (2 : ℝ) * (2 : ℝ) ^ (m * L) ≤ 2 * (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + b)) := by
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    have hpow : (2 : ℝ) ^ (m * L) = (2 : ℝ) ^ ((m * L : ℕ) : ℝ) :=
      (Real.rpow_natCast 2 _).symm
    rw [hpow]
    have h2n : (2 : ℝ) ^ Real.logb 2 n = (n : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hn_pos
    have hexp : ((m * L : ℕ) : ℝ) ≤ Real.logb 2 n * ((m : ℝ) / ((m : ℝ) + b)) := by
      push_cast; calc (m : ℝ) * (L : ℝ) ≤ (m : ℝ) * (Real.logb 2 n / ((m : ℝ) + b)) :=
        mul_le_mul_of_nonneg_left hL_le (Nat.cast_nonneg m)
        _ = Real.logb 2 n * ((m : ℝ) / ((m : ℝ) + b)) := by ring
    exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp).trans_eq
      (by rw [Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), h2n])
  have h2bL : (n : ℝ) ^ (b / ((m : ℝ) + b)) ≤ (2 : ℝ) ^ (((L + 1 : ℕ) : ℝ) * b) := by
    have h2n : (2 : ℝ) ^ Real.logb 2 n = (n : ℝ) :=
      Real.rpow_logb (by norm_num) (by norm_num) hn_pos
    rw [← h2n, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    push_cast
    calc Real.logb 2 n * (b / ((m : ℝ) + b)) = (Real.logb 2 n / ((m : ℝ) + b)) * b := by ring
      _ ≤ ((L : ℝ) + 1) * b := mul_le_mul_of_nonneg_right hL_gt.le hb.le
  have hhigh_card : (high.card : ℝ) * (2 : ℝ) ^ (((L + 1 : ℕ) : ℝ) * b) ≤ (n : ℝ) := by
    have hsum1 : ∑ _A ∈ high, (2 : ℝ) ^ (((L + 1 : ℕ) : ℝ) * b) ≤
        ∑ A ∈ high, A.scale ^ (-b) := by
      refine Finset.sum_le_sum fun A hA ↦ ?_
      have hLA : ((L + 1 : ℕ) : ℝ) ≤ A.level := by exact_mod_cast (Finset.mem_filter.mp hA).2
      rw [DyadicSubcube.scale_def, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have hneg : -((A.level : ℤ) : ℝ) * -b = (A.level : ℝ) * b := by
        rw [Int.cast_natCast, neg_mul_neg]
      rw [Int.cast_neg, hneg]
      exact mul_le_mul_of_nonneg_right hLA hb.le
    have hsum2 : ∑ A ∈ high, A.scale ^ (-b) ≤ ∑ A ∈ splitSet tr ω, A.scale ^ (-b) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun A _ _ ↦
        Real.rpow_nonneg A.scale_pos.le (-b)
    calc (high.card : ℝ) * (2 : ℝ) ^ (((L + 1 : ℕ) : ℝ) * b)
        = ∑ _A ∈ high, (2 : ℝ) ^ (((L + 1 : ℕ) : ℝ) * b) := by simp
      _ ≤ (n : ℝ) := hsum1.trans (hsum2.trans (split_budget_sum_le tr ω))
  have hhigh_rpow : (high.card : ℝ) ≤ (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + b)) := by
    have hpos_pow : 0 < (n : ℝ) ^ (b / ((m : ℝ) + b)) := Real.rpow_pos_of_pos hn_pos _
    have hmul : (high.card : ℝ) * (n : ℝ) ^ (b / ((m : ℝ) + b)) ≤ (n : ℝ) :=
      (mul_le_mul_of_nonneg_left h2bL (Nat.cast_nonneg _)).trans hhigh_card
    have hdiv : (high.card : ℝ) ≤ (n : ℝ) / (n : ℝ) ^ (b / ((m : ℝ) + b)) :=
      (le_div_iff₀ hpos_pow).mpr hmul
    refine hdiv.trans_eq ?_
    nth_rw 1 [← Real.rpow_one (n : ℝ)]
    rw [← Real.rpow_sub hn_pos]; congr 1; field_simp [hmb.ne']; ring
  have hcast : ((splitSet tr ω).card : ℝ) ≤ (low.card : ℝ) + (high.card : ℝ) := by
    exact_mod_cast hcard_split
  linarith [hlow_card, hlow_rpow, hhigh_rpow]

/-- **Lemma C.2 (`\label{lem:totalreg}`, Total Visited Regions Bound)**:
Under `1 ≤ m`, `1 ≤ n`, `0 < b`, the total number of distinct regions visited across all
`n` steps satisfies `(visitedRegions tr ω).card ≤ 9 ^ m * (n : ℝ) ^ (m / (m + b))`. -/
theorem card_visitedRegions_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {ℱ : Filtration ℕ mΩ}
    {m : ℕ} (hm : 1 ≤ m) {k : unitCube m → unitCube m → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {b lam R B eps delta : ℝ} (hb : 0 < b)
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (ω : Ω) :
    ((visitedRegions tr ω).card : ℝ) ≤ (9 : ℝ) ^ m * (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + b)) := by
  have h1 : ((visitedRegions tr ω).card : ℝ) ≤ ((2 ^ m + 1 : ℕ) : ℝ) * (splitSet tr ω).card := by
    exact_mod_cast card_visitedRegions_le_splitSet hn tr ω
  have h2 := card_splitSet_le hm hn hb tr ω
  have hpow_nn : 0 ≤ (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + b)) :=
    Real.rpow_nonneg (Nat.cast_nonneg n) _
  have h23_all : ∀ j : ℕ, 1 ≤ j → 2 ^ j + 1 ≤ 3 ^ j := by
    intro j hj; induction j with | zero => omega | succ j ih =>
      rcases eq_or_lt_of_le hj with h1 | hgt
      · have : j = 0 := by omega
        subst this; norm_num
      · have ih' := ih (by omega)
        calc 2 ^ (j + 1) + 1 = 2 * 2 ^ j + 1 := by rw [pow_succ']
          _ ≤ 2 * (2 ^ j + 1) := by omega
          _ ≤ 3 * 3 ^ j := Nat.mul_le_mul (by norm_num) ih'
          _ = 3 ^ (j + 1) := by rw [pow_succ']
  have h9 : ((2 ^ m + 1 : ℕ) : ℝ) * 3 ≤ (9 : ℝ) ^ m := by
    have h3m : 3 ≤ 3 ^ m := (pow_one 3).symm.trans_le (Nat.pow_le_pow_right (by norm_num) hm)
    have hnat : (2 ^ m + 1) * 3 ≤ 9 ^ m := by
      calc (2 ^ m + 1) * 3 ≤ 3 ^ m * 3 ^ m := Nat.mul_le_mul (h23_all m hm) h3m
        _ = (3 * 3) ^ m := (Nat.mul_pow 3 3 m).symm
        _ = 9 ^ m := by norm_num
    exact_mod_cast hnat
  calc ((visitedRegions tr ω).card : ℝ)
      ≤ ((2 ^ m + 1 : ℕ) : ℝ) * (splitSet tr ω).card := h1
    _ ≤ ((2 ^ m + 1 : ℕ) : ℝ) * (3 * (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + b))) :=
        mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    _ = (((2 ^ m + 1 : ℕ) : ℝ) * 3) * (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + b)) := by ring
    _ ≤ (9 : ℝ) ^ m * (n : ℝ) ^ ((m : ℝ) / ((m : ℝ) + b)) :=
        mul_le_mul_of_nonneg_right h9 hpow_nn

/-- Total number of queries executed inside region `A` during rounds `0 ≤ t < n` (`\halt(A)`). -/
def localTotalCount {Ω : Type*} {m : ℕ} (selReg : ℕ → Ω → DyadicSubcube m)
    (A : DyadicSubcube m) (n : ℕ) (ω : Ω) : ℕ :=
  localCount selReg A n ω

lemma localTotalCount_def {Ω : Type*} {m : ℕ} (selReg : ℕ → Ω → DyadicSubcube m)
    (A : DyadicSubcube m) (n : ℕ) (ω : Ω) :
    localTotalCount selReg A n ω = localCount selReg A n ω := by
  unfold localTotalCount; rfl

/-- Halting budget bound for Algorithm 1: every region `A` satisfies
`localTotalCount tr.selReg A n ω ≤ 2 * A.scale ^ (-b)`. -/
theorem localTotalCount_le_two_mul_scale {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ}
    {b lam R B eps delta : ℝ} (hb : 0 ≤ b)
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (ω : Ω) (A : DyadicSubcube m) :
    (localTotalCount tr.selReg A n ω : ℝ) ≤ 2 * A.scale ^ (-b) := by
  have hone_le : (1 : ℝ) ≤ A.scale ^ (-b) := by
    rw [DyadicSubcube.scale_def, ← Real.rpow_intCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    exact Real.one_le_rpow (by norm_num)
      (by push_cast; nlinarith [show (0 : ℝ) ≤ A.level from Nat.cast_nonneg _])
  suffices hadd : (localTotalCount tr.selReg A n ω : ℝ) ≤ A.scale ^ (-b) + 1 by linarith
  rw [localTotalCount_def, localCount_eq_card_filter]
  set S := Finset.filter (fun s ↦ tr.selReg s ω = A) (Finset.range n)
  by_cases hne : S.Nonempty
  · let tMax := S.max' hne
    have htMax_eq : tr.selReg tMax ω = A := (Finset.mem_filter.mp (Finset.max'_mem S hne)).2
    have hS_sub : S ⊆
        insert tMax (Finset.filter (fun s ↦ tr.selReg s ω = A) (Finset.range tMax)) := by
      intro s hs; rcases eq_or_lt_of_le (Finset.le_max' S s hs) with heq | hlt
      · exact heq ▸ Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (Finset.mem_filter.mp hs).2⟩)
    have hcard : (S.card : ℝ) ≤ (localCount tr.selReg A tMax ω : ℝ) + 1 := by
      rw [localCount_eq_card_filter]
      exact_mod_cast (Finset.card_le_card hS_sub).trans (Finset.card_insert_le _ _)
    have hprev_lt : (localCount tr.selReg A tMax ω : ℝ) ≤ A.scale ^ (-b) := by
      by_cases h0 : localCount tr.selReg A tMax ω = 0
      · rw [h0, Nat.cast_zero]; positivity
      · have hne0 : (Finset.filter (fun s ↦ tr.selReg s ω = A) (Finset.range tMax)).Nonempty := by
          rw [← Finset.card_pos, ← localCount_eq_card_filter]; omega
        let tPrev := (Finset.filter (fun s ↦ tr.selReg s ω = A) (Finset.range tMax)).max' hne0
        have htPrev_mem := Finset.max'_mem _ hne0
        have htPrev_lt : tPrev < tMax := Finset.mem_range.mp (Finset.mem_filter.mp htPrev_mem).1
        have htPrev_eq : tr.selReg tPrev ω = A := (Finset.mem_filter.mp htPrev_mem).2
        have hno_split : ¬ (A.scale ^ (-b) ≤
            ((localCount tr.selReg A tPrev ω + 1 : ℕ) : ℝ)) := by
          intro hsp
          have hsp' : (tr.selReg tPrev ω).scale ^ (-b) ≤
              ((localCount tr.selReg (tr.selReg tPrev ω) tPrev ω + 1 : ℕ) : ℝ) := by
            simpa [htPrev_eq] using hsp
          exact (not_ancestor_after_split tr ω hsp' tMax (by omega)
            (tr.selReg tMax ω) (tr.selReg_mem tMax ω)).1 (htMax_eq.trans htPrev_eq.symm)
        have hsub_prev : Finset.filter (fun s ↦ tr.selReg s ω = A) (Finset.range tMax) ⊆
            insert tPrev (Finset.filter (fun s ↦ tr.selReg s ω = A) (Finset.range tPrev)) := by
          intro s hs; rcases eq_or_lt_of_le (Finset.le_max' _ s hs) with heq | hlt
          · exact heq ▸ Finset.mem_insert_self _ _
          · exact Finset.mem_insert_of_mem
              (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, (Finset.mem_filter.mp hs).2⟩)
        have hlc : localCount tr.selReg A tMax ω ≤ localCount tr.selReg A tPrev ω + 1 := by
          rw [localCount_eq_card_filter, localCount_eq_card_filter]
          exact (Finset.card_le_card hsub_prev).trans (Finset.card_insert_le _ _)
        have hlt_b : ((localCount tr.selReg A tPrev ω + 1 : ℕ) : ℝ) < A.scale ^ (-b) :=
          lt_of_not_ge hno_split
        have hlc_r : (localCount tr.selReg A tMax ω : ℝ) ≤
            ((localCount tr.selReg A tPrev ω + 1 : ℕ) : ℝ) := by exact_mod_cast hlc
        linarith
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.card_empty, Nat.cast_zero]; linarith

/-- Exact total query partition sum across `visitedRegions tr ω`. -/
theorem sum_visitedRegions_localTotalCount_eq {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ}
    {b lam R B eps delta : ℝ}
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (ω : Ω) :
    ∑ A ∈ visitedRegions tr ω, localTotalCount tr.selReg A n ω = n := by
  have hmem : ∀ t ∈ Finset.range n, tr.selReg t ω ∈ visitedRegions tr ω := fun t ht ↦
    Finset.mem_biUnion.mpr ⟨t, ht, tr.selReg_mem t ω⟩
  simp_rw [localTotalCount_def, localCount_eq_card_filter]
  have hpart := Finset.sum_card_fiberwise_eq_card_filter (Finset.range n)
    (visitedRegions tr ω) (fun t ↦ tr.selReg t ω)
  have hfilt :
      (Finset.filter (fun t ↦ tr.selReg t ω ∈ visitedRegions tr ω) (Finset.range n)).card = n := by
    rw [Finset.filter_true_of_mem hmem, Finset.card_range]
  linarith [hpart, hfilt]

theorem sum_visitedRegions_localTotalCount_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℕ mΩ} {m : ℕ} {k : unitCube m → unitCube m → ℝ} {n : ℕ} (hn : 1 ≤ n)
    {b lam R B eps delta : ℝ} (hb : 0 < b)
    (tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta) (ω : Ω) :
    (∑ A ∈ visitedRegions tr ω, (localTotalCount tr.selReg A n ω : ℝ)) ≤
      (n : ℝ) * (3 + Real.logb 2 n / b) := by
  have heq : (∑ A ∈ visitedRegions tr ω, (localTotalCount tr.selReg A n ω : ℝ)) = (n : ℝ) := by
    exact_mod_cast sum_visitedRegions_localTotalCount_eq tr ω
  rw [heq]
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hpos : 3 ≤ 3 + Real.logb 2 n / b := by
    linarith [div_nonneg (Real.logb_nonneg (by norm_num : (1 : ℝ) < 2) hn1) hb.le]
  nlinarith

private lemma posSemidef_constOne {N : ℕ} (zs : Fin N → unitCube 1) :
    Matrix.PosSemidef (kernelGramMatrix (fun _ _ : unitCube 1 ↦ (1 : ℝ)) zs) := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (by ext; simp) fun z ↦ ?_
  have hq : star z ⬝ᵥ (Matrix.mulVec (kernelGramMatrix (fun _ _ : unitCube 1 ↦ (1 : ℝ)) zs) z) =
      (∑ i : Fin N, z i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, kernelGramMatrix_apply, star_trivial, one_mul,
      ← Finset.sum_mul, sq]
  rw [hq]; exact sq_nonneg _

private lemma constOne_unnormKRR_and_std {N : ℕ} (zs : Fin N → unitCube 1) (c : ℝ)
    (x : unitCube 1) :
    unnormKRR (fun _ _ : unitCube 1 ↦ (1 : ℝ)) zs (fun _ ↦ c) 1 x =
      (N : ℝ) * c / ((N : ℝ) + 1) ∧
    unnormPosteriorStd (fun _ _ : unitCube 1 ↦ (1 : ℝ)) zs 1 x =
      1 / Real.sqrt ((N : ℝ) + 1) := by
  let k : unitCube 1 → unitCube 1 → ℝ := fun _ _ ↦ 1
  let M : Matrix (Fin N) (Fin N) ℝ :=
    kernelGramMatrix k zs + (1 : ℝ) • (1 : Matrix (Fin N) (Fin N) ℝ)
  have hden : (N : ℝ) + 1 ≠ 0 := by positivity
  have hmul : ∀ v0 : ℝ,
      Matrix.mulVec M (fun _ : Fin N ↦ v0 / ((N : ℝ) + 1)) = fun _ ↦ v0 := by
    intro v0; ext i
    simp only [M, Matrix.mulVec, dotProduct, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
      kernelGramMatrix_apply, smul_eq_mul, k, add_mul, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_mul, ite_mul, zero_mul,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    field_simp [hden]
  have hunit : IsUnit M := isUnit_kernelGramMatrix_add_smul k zs (posSemidef_constOne zs) one_pos
  have hinv : ∀ v0 : ℝ, Matrix.mulVec M⁻¹ (fun _ : Fin N ↦ v0) = fun _ ↦ v0 / ((N : ℝ) + 1) := by
    intro v0; conv_lhs => rw [← hmul v0]
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hunit),
      Matrix.one_mulVec]
  constructor
  · rw [unnormKRR_apply]
    change kernelEvalVec k zs x ⬝ᵥ (Matrix.mulVec M⁻¹ fun _ ↦ c) = _
    rw [hinv c]; simp [dotProduct, kernelEvalVec_apply, k]; ring
  · have hvar : unnormPosteriorVar k zs 1 x = 1 / ((N : ℝ) + 1) := by
      rw [unnormPosteriorVar_apply]
      change k x x - kernelEvalVec k zs x ⬝ᵥ (Matrix.mulVec M⁻¹ fun _ ↦ 1) = _
      rw [hinv 1]; simp only [k, dotProduct, kernelEvalVec_apply, one_mul, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [hden]; ring
    rw [unnormPosteriorStd_def, hvar, Real.sqrt_div zero_le_one, Real.sqrt_one]

private def ceChooseReg (r0 r1 r2 : DyadicSubcube 1) (xNeg : unitCube 1)
    (t : ℕ) (P : DyadicPartition 1) : DyadicSubcube 1 :=
  if t = 0 ∧ r0 ∈ P.regions then r0
  else if t = 1 ∧ r1 ∈ P.regions then r1
  else if t = 2 ∧ r1 ∈ P.regions then r1
  else if t = 3 ∧ r2 ∈ P.regions then r2
  else Classical.choose (P.cover xNeg)
private lemma ceChooseReg_mem (r0 r1 r2 : DyadicSubcube 1) (xNeg : unitCube 1)
    (t : ℕ) (P : DyadicPartition 1) : ceChooseReg r0 r1 r2 xNeg t P ∈ P.regions := by
  unfold ceChooseReg; split_ifs with h0 h1 h2 h3
  · exact h0.2
  · exact h1.2
  · exact h2.2
  · exact h3.2
  · exact (Classical.choose_spec (P.cover xNeg)).1
private lemma ceChooseReg_xNeg_mem (r0 r1 r2 : DyadicSubcube 1) (xNeg : unitCube 1)
    (hr0 : xNeg ∈ r0.toSet) (hr1 : xNeg ∈ r1.toSet) (hr2 : xNeg ∈ r2.toSet)
    (t : ℕ) (P : DyadicPartition 1) : xNeg ∈ (ceChooseReg r0 r1 r2 xNeg t P).toSet := by
  unfold ceChooseReg; split_ifs
  · exact hr0
  · exact hr1
  · exact hr1
  · exact hr2
  · exact (Classical.choose_spec (P.cover xNeg)).2
private def ceStepFn (r0 r1 r2 : DyadicSubcube 1) (xNeg : unitCube 1) (t : ℕ)
    (st : List (DyadicSubcube 1) × DyadicPartition 1) :
    List (DyadicSubcube 1) × DyadicPartition 1 :=
  let A := ceChooseReg r0 r1 r2 xNeg t st.2
  let P' :=
    if A.scale ^ (-1 : ℝ) ≤ ((st.1.count A + 1 : ℕ) : ℝ)
    then st.2.split A (ceChooseReg_mem r0 r1 r2 xNeg t st.2)
    else st.2
  (st.1 ++ [A], P')
private def ceStepState (r0 r1 r2 : DyadicSubcube 1) (xNeg : unitCube 1) (t : ℕ) :
    List (DyadicSubcube 1) × DyadicPartition 1 :=
  Nat.rec ([], DyadicPartition.init 1) (ceStepFn r0 r1 r2 xNeg) t
private lemma ceStepState_zero (r0 r1 r2 : DyadicSubcube 1) (xNeg : unitCube 1) :
    ceStepState r0 r1 r2 xNeg 0 = ([], DyadicPartition.init 1) := rfl
private lemma ceStepState_succ (r0 r1 r2 : DyadicSubcube 1) (xNeg : unitCube 1) (t : ℕ) :
    ceStepState r0 r1 r2 xNeg (t + 1) =
      let st := ceStepState r0 r1 r2 xNeg t
      let A := ceChooseReg r0 r1 r2 xNeg t st.2
      (st.1 ++ [A], if A.scale ^ (-1 : ℝ) ≤ ((st.1.count A + 1 : ℕ) : ℝ)
        then st.2.split A (ceChooseReg_mem r0 r1 r2 xNeg t st.2) else st.2) := rfl
private lemma ceStepState_regions_succ (r0 r1 r2 : DyadicSubcube 1) (xNeg : unitCube 1)
    (t : ℕ) :
    (ceStepState r0 r1 r2 xNeg (t + 1)).2.regions =
      if (ceChooseReg r0 r1 r2 xNeg t (ceStepState r0 r1 r2 xNeg t).2).scale ^ (-1 : ℝ) ≤
          (((ceStepState r0 r1 r2 xNeg t).1.count
            (ceChooseReg r0 r1 r2 xNeg t (ceStepState r0 r1 r2 xNeg t).2) + 1 : ℕ) : ℝ)
      then ((ceStepState r0 r1 r2 xNeg t).2.regions.erase
          (ceChooseReg r0 r1 r2 xNeg t (ceStepState r0 r1 r2 xNeg t).2)) ∪
        (ceChooseReg r0 r1 r2 xNeg t (ceStepState r0 r1 r2 xNeg t).2).children
      else (ceStepState r0 r1 r2 xNeg t).2.regions := by
  rw [ceStepState_succ]
  dsimp only
  split_ifs <;> rfl
private lemma ceStepState_count_eq (r0 r1 r2 : DyadicSubcube 1) (xNeg : unitCube 1)
    (A : DyadicSubcube 1) (t : ℕ) :
    localCount (fun s _ ↦ ceChooseReg r0 r1 r2 xNeg s (ceStepState r0 r1 r2 xNeg s).2) A t () =
      (ceStepState r0 r1 r2 xNeg t).1.count A := by
  induction t with
  | zero => rw [localCount_zero, ceStepState_zero]; rfl
  | succ t ih =>
    rw [localCount_succ, ih, ceStepState_succ, List.count_append, List.count_singleton]
    split_ifs <;> simp_all

/-- **Single-branch depth counterexample (`main.tex:1162`)**:
For `m = 1, b = 1, n = 4`, the paper's claimed maximum depth `L = ⌈log_2(n) / (b + m)⌉` equals `1`,
yet repeatedly querying a single branch `(x₀ = -1)` creates a valid trace of Algorithm 1 whose
active partition at `t = 3 < 4` contains a region of level `2 > 1` (contradicting
`"no region deeper than L can be created"` on `main.tex:1162`). -/
theorem exists_visitedRegion_level_gt_paper_L :
    let m : ℕ := 1
    let n : ℕ := 4
    let b : ℝ := 1
    let lam : ℝ := 1
    let R : ℝ := 1
    let B : ℝ := 1000
    let eps : ℝ := 0
    let delta : ℝ := 1 / 2
    let k : unitCube 1 → unitCube 1 → ℝ := fun _ _ ↦ 1
    let mUnit : MeasurableSpace Unit := (⊤ : MeasurableSpace Unit)
    let ℱ : Filtration ℕ mUnit := ⟨fun _ ↦ mUnit, monotone_const, fun _ ↦ le_rfl⟩
    ∃ tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta,
      Nat.ceil (Real.logb 2 n / (b + m)) = 1 ∧
        ∃ A ∈ visitedRegions tr (), A.level = 2 ∧
          Nat.ceil (Real.logb 2 n / (b + m)) < A.level := by
  intro m n b lam R B eps delta k mUnit ℱ
  let r0 : DyadicSubcube 1 := DyadicSubcube.root 1
  let bFalse : Fin 1 → Bool := fun _ ↦ false
  let r1 : DyadicSubcube 1 := r0.child bFalse
  let r2 : DyadicSubcube 1 := r1.child bFalse
  let xNeg : unitCube 1 := ⟨(EuclideanSpace.equiv (Fin 1) ℝ).symm (fun _ ↦ -1),
    fun j ↦ by simp⟩
  have hxNeg_mem : ∀ A : DyadicSubcube 1, (∀ j, A.coord j = 0) → xNeg ∈ A.toSet := by
    intro A hA j
    rw [DyadicSubcube.lower_def, hA j, Nat.cast_zero, mul_zero, zero_mul, add_zero]
    have hxj : xNeg.1 j = -1 := by simp [xNeg]
    rw [hxj]; exact ⟨le_rfl, by have := A.scale_pos; linarith⟩
  have hr0x : xNeg ∈ r0.toSet := hxNeg_mem r0 fun _ ↦ rfl
  have hr1x : xNeg ∈ r1.toSet := hxNeg_mem r1 fun j ↦ by simp [r1, r0, bFalse]
  have hr2x : xNeg ∈ r2.toSet := hxNeg_mem r2 fun j ↦ by simp [r2, r1, r0, bFalse]
  let st := ceStepState r0 r1 r2 xNeg
  let selReg : ℕ → Unit → DyadicSubcube 1 := fun t _ ↦ ceChooseReg r0 r1 r2 xNeg t (st t).2
  let activePart : ℕ → Unit → Finset (DyadicSubcube 1) := fun t _ ↦ (st t).2.regions
  let selPt : ℕ → Unit → unitCube 1 := fun _ _ ↦ xNeg
  let obs : ℕ → Unit → ℝ := fun _ _ ↦ 1000
  let noise : ℕ → Unit → ℝ := fun _ _ ↦ 0
  have hst0_reg : (st 0).2.regions = {r0} := rfl
  have hst0_list : (st 0).1 = [] := rfl
  have hr0_in0 : r0 ∈ (st 0).2.regions := by rw [hst0_reg]; exact Finset.mem_singleton_self _
  have hsr0 : selReg 0 () = r0 := by simp [selReg, ceChooseReg, hr0_in0]
  have hcnt0 : (st 0).1.count r0 = 0 := by simp [hst0_list]
  have hst1_list : (st 1).1 = [r0] := by
    have hfst : (st 1).1 = (st 0).1 ++ [ceChooseReg r0 r1 r2 xNeg 0 (st 0).2] := by
      dsimp only [st]; rw [ceStepState_succ]
    rw [hfst, hst0_list]; exact congrArg ([] ++ [·]) hsr0
  have hst1_reg :
      (st 1).2.regions = (({r0} : Finset (DyadicSubcube 1)).erase r0) ∪ r0.children := by
    have hsp : r0.scale ^ (-1 : ℝ) ≤ (((st 0).1.count r0 + 1 : ℕ) : ℝ) := by
      rw [DyadicSubcube.root_scale, Real.one_rpow, hcnt0]; norm_num
    have hce0 : ceChooseReg r0 r1 r2 xNeg 0 (ceStepState r0 r1 r2 xNeg 0).2 = r0 := hsr0
    have h1 := ceStepState_regions_succ r0 r1 r2 xNeg 0
    simp_rw [hce0] at h1
    change (st 1).2.regions =
        if r0.scale ^ (-1 : ℝ) ≤ (((st 0).1.count r0 + 1 : ℕ) : ℝ)
        then ((st 0).2.regions.erase r0) ∪ r0.children
        else (st 0).2.regions at h1
    rw [h1, ite_eq_left_iff.mpr fun h ↦ absurd hsp h, hst0_reg]
  have hr1_in1 : r1 ∈ (st 1).2.regions := by
    rw [hst1_reg]
    exact Finset.mem_union_right _ (DyadicSubcube.mem_children_iff.mpr ⟨bFalse, rfl⟩)
  have hr1_ne_r0 : r1 ≠ r0 := fun h ↦ by
    have := congrArg DyadicSubcube.level h; simp [r1, r0] at this
  have hsr1 : selReg 1 () = r1 := by simp [selReg, ceChooseReg, hr1_in1]
  have hcnt1 : (st 1).1.count r1 = 0 := by rw [hst1_list]; simp [hr1_ne_r0.symm]
  have hsc1 : r1.scale = 1 / 2 := by simp [r1, r0]
  have hst2_list : (st 2).1 = [r0, r1] := by
    have hfst : (st 2).1 = (st 1).1 ++ [ceChooseReg r0 r1 r2 xNeg 1 (st 1).2] := by
      dsimp only [st]; rw [ceStepState_succ]
    rw [hfst, hst1_list]; exact congrArg ([r0] ++ [·]) hsr1
  have hst2_reg : (st 2).2.regions = (st 1).2.regions := by
    have hce1 : ceChooseReg r0 r1 r2 xNeg 1 (ceStepState r0 r1 r2 xNeg 1).2 = r1 := hsr1
    have hsp : ¬ (r1.scale ^ (-1 : ℝ) ≤ (((st 1).1.count r1 + 1 : ℕ) : ℝ)) := by
      rw [hsc1, hcnt1]; norm_num
    have h2 := ceStepState_regions_succ r0 r1 r2 xNeg 1
    simp_rw [hce1] at h2
    change (st 2).2.regions =
        if r1.scale ^ (-1 : ℝ) ≤ (((st 1).1.count r1 + 1 : ℕ) : ℝ)
        then ((st 1).2.regions.erase r1) ∪ r1.children
        else (st 1).2.regions at h2
    rw [h2, ite_eq_right_iff.mpr fun h ↦ absurd h hsp]
  have hr1_in2 : r1 ∈ (st 2).2.regions := hst2_reg ▸ hr1_in1
  have hsr2 : selReg 2 () = r1 := by simp [selReg, ceChooseReg, hr1_in2]
  have hcnt2 : (st 2).1.count r1 = 1 := by rw [hst2_list]; simp [hr1_ne_r0.symm]
  have hst3_reg : (st 3).2.regions = ((st 2).2.regions.erase r1) ∪ r1.children := by
    have hce2 : ceChooseReg r0 r1 r2 xNeg 2 (ceStepState r0 r1 r2 xNeg 2).2 = r1 := hsr2
    have hsp : r1.scale ^ (-1 : ℝ) ≤ (((st 2).1.count r1 + 1 : ℕ) : ℝ) := by
      rw [hsc1, hcnt2]; norm_num
    have h3 := ceStepState_regions_succ r0 r1 r2 xNeg 2
    simp_rw [hce2] at h3
    change (st 3).2.regions =
        if r1.scale ^ (-1 : ℝ) ≤ (((st 2).1.count r1 + 1 : ℕ) : ℝ)
        then ((st 2).2.regions.erase r1) ∪ r1.children
        else (st 2).2.regions at h3
    rw [h3, ite_eq_left_iff.mpr fun h ↦ absurd hsp h]
  have hr2_in3 : r2 ∈ (st 3).2.regions := by
    rw [hst3_reg]
    exact Finset.mem_union_right _ (DyadicSubcube.mem_children_iff.mpr ⟨bFalse, rfl⟩)
  have hlc_eq : ∀ A t, localCount selReg A t () = (st t).1.count A :=
    ceStepState_count_eq r0 r1 r2 xNeg
  have hzero_beta : ∀ A₁ A₂,
      regionBeta k n b lam R B eps delta A₁ 0 = regionBeta k n b lam R B eps delta A₂ 0 := by
    intro A₁ A₂; simp [regionBeta_def]
  have hucb : ∀ t < n, ∀ ω, ∀ A ∈ activePart t ω, ∀ x ∈ A.toSet,
      unnormKRR k (activeQueries selPt (regionMask selReg A) t ω)
        (activeObs obs (regionMask selReg A) t ω) lam x +
        regionBeta k n b lam R B eps delta A (localCount selReg A t ω) *
          unnormPosteriorStd k (activeQueries selPt (regionMask selReg A) t ω) lam x ≤
      unnormKRR k (activeQueries selPt (regionMask selReg (selReg t ω)) t ω)
        (activeObs obs (regionMask selReg (selReg t ω)) t ω) lam (selPt t ω) +
        regionBeta k n b lam R B eps delta (selReg t ω) (localCount selReg (selReg t ω) t ω) *
          unnormPosteriorStd k (activeQueries selPt (regionMask selReg (selReg t ω)) t ω) lam
            (selPt t ω) := by
    intro t ht ω A hA x _
    have hω : ω = () := rfl
    subst hω
    have hobs : ∀ R0 s, activeObs obs (regionMask selReg R0) s () = fun _ ↦ 1000 := by
      intro R0 s; ext i; simp [obs]
    have hconst_ucb : ∀ R0 s y,
        unnormKRR k (activeQueries selPt (regionMask selReg R0) s ())
          (activeObs obs (regionMask selReg R0) s ()) lam y +
          regionBeta k n b lam R B eps delta R0 (localCount selReg R0 s ()) *
            unnormPosteriorStd k (activeQueries selPt (regionMask selReg R0) s ()) lam y =
        ((localCount selReg R0 s () : ℝ) * 1000 / ((localCount selReg R0 s () : ℝ) + 1)) +
          regionBeta k n b lam R B eps delta R0 (localCount selReg R0 s ()) *
            (1 / Real.sqrt ((localCount selReg R0 s () : ℝ) + 1)) := by
      intro R0 s y; rw [hobs]
      obtain ⟨hk1, hs1⟩ := constOne_unnormKRR_and_std
        (activeQueries selPt (regionMask selReg R0) s ()) 1000 y
      change unnormKRR k _ _ 1 y + _ * unnormPosteriorStd k _ 1 y = _
      rw [hk1, hs1]; rfl
    rw [hconst_ucb A t x, hconst_ucb (selReg t ()) t (selPt t ())]
    rcases (by omega : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3) with rfl | rfl | rfl | rfl
    · have hA0 : A = r0 := Finset.mem_singleton.mp (by simpa [activePart, hst0_reg] using hA)
      rw [hA0, hsr0]
    · have hA1_lev : A.level = 1 := by
        have hAm : A ∈ (st 1).2.regions := hA
        rw [hst1_reg, Finset.erase_singleton, Finset.empty_union, DyadicSubcube.mem_children_iff]
          at hAm
        rcases hAm with ⟨b', rfl⟩; simp [r0]
      have hA_ne0 : A ≠ r0 := fun h ↦ by
        have := congrArg DyadicSubcube.level h; rw [hA1_lev] at this; simp [r0] at this
      have hcntA : localCount selReg A 1 () = 0 := by
        rw [hlc_eq, hst1_list]; simp [hA_ne0.symm]
      have hcntS : localCount selReg (selReg 1 ()) 1 () = 0 := by rw [hsr1, hlc_eq, hcnt1]
      rw [hcntA, hcntS, hzero_beta A (selReg 1 ())]
    · by_cases hAr1 : A = r1
      · rw [hAr1, hsr2]
      · have hA1_lev : A.level = 1 := by
          have hAm : A ∈ (st 2).2.regions := hA
          rw [hst2_reg, hst1_reg, Finset.erase_singleton, Finset.empty_union,
            DyadicSubcube.mem_children_iff] at hAm
          rcases hAm with ⟨b', rfl⟩; simp [r0]
        have hA_ne0 : A ≠ r0 := fun h ↦ by
          have := congrArg DyadicSubcube.level h; rw [hA1_lev] at this; simp [r0] at this
        have hcntA : localCount selReg A 2 () = 0 := by
          rw [hlc_eq, hst2_list]; simp [hA_ne0.symm, Ne.symm hAr1]
        have hcntS : localCount selReg (selReg 2 ()) 2 () = 1 := by rw [hsr2, hlc_eq, hcnt2]
        rw [hcntA, hcntS]
        have hcand : (candCount n m b : ℝ) ≤ 32 := by
          have hcr := candCount_le_rpow (n := n) (m := m) (by decide) (by decide)
            (show (0 : ℝ) < b from zero_lt_one)
          have h32 : (2 : ℝ) ^ (3 * m) * (n : ℝ) ^ ((m : ℝ) / b) = 32 := by
            dsimp [n, m, b]; norm_num
          exact hcr.trans_eq h32
        have hcand_pos : (0 : ℝ) < candCount n m b := Nat.cast_pos.mpr (candCount_pos n m b)
        have hlog_le : Real.log ((candCount n m b : ℝ) / delta) ≤ 63 := by
          have hdiv : (candCount n m b : ℝ) / delta ≤ 64 := by dsimp [delta]; linarith
          exact (Real.log_le_log (by positivity) hdiv).trans
            ((Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num))
        have hsqrt_le : Real.sqrt (2 * (Real.log ((candCount n m b : ℝ) / delta) +
            maxInfoGain k A.toSet lam 0)) ≤ 12 := by
          rw [maxInfoGain_zero, add_zero]
          exact Real.sqrt_le_iff.mpr ⟨by norm_num, by linarith⟩
        have hlhs : ((0 : ℕ) : ℝ) * 1000 / (((0 : ℕ) : ℝ) + 1) +
            regionBeta k n b lam R B eps delta A 0 * (1 / Real.sqrt (((0 : ℕ) : ℝ) + 1)) ≤
            1012 := by
          rw [regionBeta_def]
          simp only [R, lam, B, eps, Nat.cast_zero, zero_mul, zero_add, add_zero,
            Real.sqrt_one, div_one, one_mul, Real.sqrt_zero]
          linarith
        have hbetaS : 1000 ≤ regionBeta k n b lam R B eps delta (selReg 2 ()) 1 := by
          rw [regionBeta_def]; dsimp [R, lam, B, eps]
          have h1 : 0 ≤ (1 / Real.sqrt 1) * Real.sqrt (2 * (Real.log ((candCount n m b : ℝ) /
              delta) + maxInfoGain k (selReg 2 ()).toSet 1 1)) :=
            mul_nonneg (by positivity) (Real.sqrt_nonneg _)
          have h2 : (0 : ℝ) ≤ 0 * Real.sqrt (1 / 1) := by positivity
          linarith
        have hsq2 : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
        have hrhs : 1166 ≤ ((1 : ℕ) : ℝ) * 1000 / (((1 : ℕ) : ℝ) + 1) +
            regionBeta k n b lam R B eps delta (selReg 2 ()) 1 *
              (1 / Real.sqrt (((1 : ℕ) : ℝ) + 1)) := by
          have hdiv : 2 / 3 < 1 / Real.sqrt (((1 : ℕ) : ℝ) + 1) := by
            rw [Nat.cast_one, one_add_one_eq_two, lt_div_iff₀ (Real.sqrt_pos.mpr zero_lt_two)]
            nlinarith
          have hmul : 1000 * (2 / 3 : ℝ) ≤ regionBeta k n b lam R B eps delta (selReg 2 ()) 1 *
              (1 / Real.sqrt (((1 : ℕ) : ℝ) + 1)) :=
            mul_le_mul hbetaS hdiv.le (by positivity) (by linarith)
          norm_num at hmul ⊢; linarith
        linarith
    · have hne01 : ∀ C ∈ (st 3).2.regions, C ≠ r0 ∧ C ≠ r1 := by
        intro C hC; constructor
        · intro h; subst h
          rw [hst3_reg, hst2_reg, hst1_reg, Finset.erase_singleton, Finset.empty_union] at hC
          rcases Finset.mem_union.mp hC with hAe | hAc
          · rcases DyadicSubcube.mem_children_iff.mp (Finset.mem_of_mem_erase hAe) with ⟨b', hb'⟩
            have := congrArg DyadicSubcube.level hb'; simp [r0] at this
          · rcases DyadicSubcube.mem_children_iff.mp hAc with ⟨b', hb'⟩
            have := congrArg DyadicSubcube.level hb'; simp [r1, r0] at this
        · intro h; subst h; rw [hst3_reg] at hC
          rcases Finset.mem_union.mp hC with hAe | hAc
          · exact Finset.ne_of_mem_erase hAe rfl
          · rcases DyadicSubcube.mem_children_iff.mp hAc with ⟨b', hb'⟩
            have := congrArg DyadicSubcube.level hb'; simp at this
      have hst3_list : (st 3).1 = [r0, r1, r1] := by
        have hfst : (st 3).1 = (st 2).1 ++ [ceChooseReg r0 r1 r2 xNeg 2 (st 2).2] := by
          dsimp only [st]; rw [ceStepState_succ]
        rw [hfst, hst2_list]; exact congrArg ([r0, r1] ++ [·]) hsr2
      obtain ⟨hA0, hA1⟩ := hne01 A hA
      obtain ⟨hS0, hS1⟩ := hne01 (selReg 3 ()) (ceChooseReg_mem r0 r1 r2 xNeg 3 (st 3).2)
      have hcntA : localCount selReg A 3 () = 0 := by
        rw [hlc_eq, hst3_list]; simp [hA0.symm, hA1.symm]
      have hcntS : localCount selReg (selReg 3 ()) 3 () = 0 := by
        rw [hlc_eq, hst3_list]; simp [hS0.symm, hS1.symm]
      rw [hcntA, hcntS, hzero_beta A (selReg 3 ())]
  let tr : PiMisspecGPUCBTrace ℱ k n b lam R B eps delta :=
    { activePart := activePart
      selReg := selReg
      selPt := selPt
      obs := obs
      noise := noise
      part_cover := fun t _ ↦ (st t).2.cover
      part_init := fun _ ↦ hst0_reg
      part_step := fun t ω ↦ by
        have hω : ω = () := rfl
        subst hω
        have hlc' : localCount selReg (selReg t ()) t () = (st t).1.count (selReg t ()) :=
          hlc_eq (selReg t ()) t
        rw [hlc']
        have hb1 : (-b : ℝ) = -1 := by norm_num [b]
        rw [hb1]
        exact ceStepState_regions_succ r0 r1 r2 xNeg t
      selReg_mem := fun t _ ↦ ceChooseReg_mem r0 r1 r2 xNeg t (st t).2
      selPt_mem := fun t _ ↦ ceChooseReg_xNeg_mem r0 r1 r2 xNeg hr0x hr1x hr2x t (st t).2
      ucb_opt := hucb
      measurable_selReg := fun t ↦
        ⟨(measurable_const : Measurable fun _ : Unit ↦ (selReg t ()).level),
          fun j ↦ (measurable_const : Measurable fun _ : Unit ↦ (selReg t ()).coord j)⟩
      measurable_selPt := fun _ ↦ measurable_const
      measurable_noise := fun _ ↦ measurable_const }
  have hlog : Real.logb 2 (n : ℝ) / (b + (m : ℝ)) = 1 := by
    have h4 : (n : ℝ) = (2 : ℝ) ^ (2 : ℝ) := by norm_num [n]
    have h2 : b + (m : ℝ) = 2 := by norm_num [b, m]
    rw [h4, Real.logb_rpow (by norm_num) (by norm_num), h2]; norm_num
  have hceil : Nat.ceil (Real.logb 2 (n : ℝ) / (b + (m : ℝ))) = 1 := by rw [hlog]; norm_num
  refine ⟨tr, hceil, r2, ?_, ?_, ?_⟩
  · exact Finset.mem_biUnion.mpr ⟨3, Finset.mem_range.mpr (by decide), hr2_in3⟩
  · simp [r2, r1, r0]
  · rw [hceil]; simp [r2, r1, r0]

end AlgorithmAndTotalRegions

end Papers.arxiv_2605_05967

end

