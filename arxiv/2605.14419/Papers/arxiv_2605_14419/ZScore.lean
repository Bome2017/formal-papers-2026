module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hriday Jain, Ketan Sabale, Aditya Shastri,
   Hiren Kumar Thakkar, Ashutosh Londhe, "zSort: Stable Distribution Sort using Z-Score
   Partitioning", arXiv:2605.14419, https://arxiv.org/abs/2605.14419. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.List.Perm.Basic

import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Algebra.Order.BigOperators.Group.List
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Z-Score Statistics and Partition Mapping for zSort

Formalization of the empirical statistics, z-score standardization, nonnegative shift, clipped
bucket index, and midpoint mean estimator of Section 3 of `arXiv:2605.14419`
(`main.tex`, lines 112–242).

## Main definitions

* `zMean`, `zMin`, `zMax`, `zVar`, `zStd`: empirical statistics of a keyed list `l : List α`.
* `zScore`, `zMinAbs`, `zMap`, `zBucket`, `zBucketInt`: z-score transformation, nonnegative shift,
  and clipped cluster index (`main.tex:122–142`, Algorithm 1 lines 170–193).
* `zMapLiteral`: literal Equation (1) expression using the raw signed minimum z-score
  (`main.tex:130–132`).
* `meanEst`: inverse midpoint estimator for recursive calls (`main.tex:219, 235–242`).

## Main results

* `zMean_zScore_eq_zero`, `zVar_zScore_eq_one`, `zStd_zScore_eq_one`: centering and unit variance
  of standardized z-scores (`main.tex:124–125`).
* `zMin_eq_zMean_iff_all_eq`, `zMin_eq_zMean_iff_zStd_eq_zero`: equivalence of the `min == mean`
  early-termination guard with constant inputs (`main.tex:153–154, 179–181`).
* `zMap_eq_sub_zMin_div_zStd_mul`, `zMap_nonneg_of_mem`, `zBucket_mono`, `lt_of_zBucket_lt`:
  algebraic simplification, nonnegativity, and order preservation of the bucket mapping.
* `zStd_le_half_range`, `one_le_zBucket_zMax`: Popoviciu variance bound guaranteeing that every
  non-constant array splits across at least two distinct buckets when `2 ≤ k` and `1 / 2 ≤ scale`.
* `zMap_meanEst`, `meanEst_eq_midpoint`: exact inverse and midpoint identities (`main.tex:235–242`).
* `zMapLiteral_neg_counterexample`: counterexample showing literal `+ z_min` in Equation (1) yields
  negative indices outside `{0, ..., k - 1}` when `z_min` is taken signed.
-/

public section

namespace Papers.arxiv_2605_14419

section Definitions

variable {α : Type*}

/-- Empirical arithmetic mean of the keys of `l`, defaulting to `0` on `[]`
(Algorithm 1, `main.tex:160–170`). -/
noncomputable def zMean (key : α → ℝ) (l : List α) : ℝ :=
  (l.map key).sum / (l.length : ℝ)

/-- Minimum key value of `l`, computed left-to-right as in Algorithm 1 (`main.tex:160–168`),
defaulting to `0` on `[]`. -/
def zMin (key : α → ℝ) : List α → ℝ
  | [] => 0
  | a :: l => l.foldl (fun m b => min m (key b)) (key a)

/-- Maximum key value of `l`, defaulting to `0` on `[]`. -/
def zMax (key : α → ℝ) : List α → ℝ
  | [] => 0
  | a :: l => l.foldl (fun m b => max m (key b)) (key a)

/-- Population variance `(1 / n) ∑ (s_i - μ)^2` of the keys of `l`, defaulting to `0` on `[]`
(Algorithm 1, `main.tex:183–189`). -/
noncomputable def zVar (key : α → ℝ) (l : List α) : ℝ :=
  (l.map fun a => (key a - zMean key l) ^ 2).sum / (l.length : ℝ)

/-- Population standard deviation `σ = √(var)` of the keys of `l`
(Algorithm 1, `main.tex:189`). -/
noncomputable def zStd (key : α → ℝ) (l : List α) : ℝ :=
  Real.sqrt (zVar key l)

/-- Z-score standardization `z(x) = (x - μ) / σ` (`main.tex:122`). -/
noncomputable def zScore (key : α → ℝ) (l : List α) (x : ℝ) : ℝ :=
  (x - zMean key l) / zStd key l

/-- Absolute minimum z-score shift `Zmin = |(min - μ) / σ|` (`main.tex:126, 190`). -/
noncomputable def zMinAbs (key : α → ℝ) (l : List α) : ℝ :=
  |(zMin key l - zMean key l) / zStd key l|

/-- Shifted and scaled mapping function `h(x) = ((x - μ) / σ + |(min - μ) / σ|) * scale`
(`main.tex:126–136, 190`). -/
noncomputable def zMap (key : α → ℝ) (l : List α) (scale x : ℝ) : ℝ :=
  (zScore key l x + zMinAbs key l) * scale

/-- Literal Equation (1) formula `((x - μ) / σ + z_min) * scale` with signed minimum z-score
`z_min = (min - μ) / σ` (`main.tex:130–132`). -/
noncomputable def zMapLiteral (key : α → ℝ) (l : List α) (scale x : ℝ) : ℝ :=
  (zScore key l x + zScore key l (zMin key l)) * scale

/-- Integer-valued clipped cluster index `min ⌊h(x)⌋ (k - 1)` (`main.tex:140`). -/
noncomputable def zBucketInt (key : α → ℝ) (l : List α) (k : ℕ) (scale x : ℝ) : ℤ :=
  min ⌊zMap key l scale x⌋ ((k : ℤ) - 1)

/-- Natural-number clipped cluster index `min ⌊h(x)⌋₊ (k - 1)` (`main.tex:140`). -/
noncomputable def zBucket (key : α → ℝ) (l : List α) (k : ℕ) (scale x : ℝ) : ℕ :=
  min ⌊zMap key l scale x⌋₊ (k - 1)

/-- Inverse midpoint cluster mean estimator `meanEst` (Algorithm 1, `main.tex:219, 235–242`). -/
noncomputable def meanEst (μ σ zmin scale : ℝ) (j : ℕ) : ℝ :=
  (((j : ℝ) + 1 / 2) / scale - zmin) * σ + μ

end Definitions

section Extrema

variable {α : Type*}

private lemma foldl_min_le_init (key : α → ℝ) (l : List α) (m : ℝ) :
    l.foldl (fun acc b => min acc (key b)) m ≤ m := by
  induction l generalizing m with
  | nil => exact le_rfl
  | cons x xs ih =>
    simpa only [List.foldl_cons] using (ih (min m (key x))).trans (min_le_left m (key x))

private lemma foldl_min_le_mem (key : α → ℝ) (l : List α) (m : ℝ) {a : α} (ha : a ∈ l) :
    l.foldl (fun acc b => min acc (key b)) m ≤ key a := by
  induction l generalizing m with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact (foldl_min_le_init key xs _).trans (min_le_right m (key a))
    · exact ih (min m (key x)) hxs

private lemma le_foldl_min (key : α → ℝ) (l : List α) (m c : ℝ)
    (hm : c ≤ m) (hl : ∀ a ∈ l, c ≤ key a) :
    c ≤ l.foldl (fun acc b => min acc (key b)) m := by
  induction l generalizing m with
  | nil => exact hm
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (min m (key x)) (le_min hm (hl x List.mem_cons_self))
      fun a ha => hl a (List.mem_cons_of_mem x ha)

private lemma foldl_min_eq_init_or_mem (key : α → ℝ) (l : List α) (m : ℝ) :
    l.foldl (fun acc b => min acc (key b)) m = m ∨
      ∃ a ∈ l, key a = l.foldl (fun acc b => min acc (key b)) m := by
  induction l generalizing m with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (min m (key x)) with h | ⟨a, ha, heq⟩
    · rcases min_choice m (key x) with hmin | hmin
      · exact Or.inl (h.trans hmin)
      · exact Or.inr ⟨x, List.mem_cons_self, hmin.symm.trans h.symm⟩
    · exact Or.inr ⟨a, List.mem_cons_of_mem x ha, heq⟩

private lemma init_le_foldl_max (key : α → ℝ) (l : List α) (m : ℝ) :
    m ≤ l.foldl (fun acc b => max acc (key b)) m := by
  induction l generalizing m with
  | nil => exact le_rfl
  | cons x xs ih =>
    simpa only [List.foldl_cons] using (le_max_left m (key x)).trans (ih (max m (key x)))

private lemma mem_le_foldl_max (key : α → ℝ) (l : List α) (m : ℝ) {a : α} (ha : a ∈ l) :
    key a ≤ l.foldl (fun acc b => max acc (key b)) m := by
  induction l generalizing m with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact (le_max_right m (key a)).trans (init_le_foldl_max key xs _)
    · exact ih (max m (key x)) hxs

private lemma foldl_max_le (key : α → ℝ) (l : List α) (m c : ℝ)
    (hm : m ≤ c) (hl : ∀ a ∈ l, key a ≤ c) :
    l.foldl (fun acc b => max acc (key b)) m ≤ c := by
  induction l generalizing m with
  | nil => exact hm
  | cons x xs ih =>
    simp only [List.foldl_cons]
    exact ih (max m (key x)) (max_le hm (hl x List.mem_cons_self))
      fun a ha => hl a (List.mem_cons_of_mem x ha)

private lemma foldl_max_eq_init_or_mem (key : α → ℝ) (l : List α) (m : ℝ) :
    l.foldl (fun acc b => max acc (key b)) m = m ∨
      ∃ a ∈ l, key a = l.foldl (fun acc b => max acc (key b)) m := by
  induction l generalizing m with
  | nil => exact Or.inl rfl
  | cons x xs ih =>
    simp only [List.foldl_cons]
    rcases ih (max m (key x)) with h | ⟨a, ha, heq⟩
    · rcases max_choice m (key x) with hmax | hmax
      · exact Or.inl (h.trans hmax)
      · exact Or.inr ⟨x, List.mem_cons_self, hmax.symm.trans h.symm⟩
    · exact Or.inr ⟨a, List.mem_cons_of_mem x ha, heq⟩

/-- Every element of `l` has key at least `zMin key l`. -/
theorem zMin_le (key : α → ℝ) {l : List α} {a : α} (ha : a ∈ l) :
    zMin key l ≤ key a := by
  cases l with
  | nil => cases ha
  | cons x xs =>
    simp only [zMin]
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact foldl_min_le_init key xs (key a)
    · exact foldl_min_le_mem key xs (key x) hxs

/-- Every nonempty list attains its minimum key `zMin key l`. -/
theorem exists_eq_zMin (key : α → ℝ) {l : List α} (hl : l ≠ []) :
    ∃ a ∈ l, key a = zMin key l := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    simp only [zMin]
    rcases foldl_min_eq_init_or_mem key xs (key x) with h | ⟨a, ha, heq⟩
    · exact ⟨x, List.mem_cons_self, h.symm⟩
    · exact ⟨a, List.mem_cons_of_mem x ha, heq⟩

/-- Characterization of lower bounds on `zMin key l` for nonempty lists. -/
theorem le_zMin_iff (key : α → ℝ) {l : List α} (hl : l ≠ []) (c : ℝ) :
    c ≤ zMin key l ↔ ∀ a ∈ l, c ≤ key a := by
  constructor
  · intro hc a ha
    exact hc.trans (zMin_le key ha)
  · intro hall
    obtain ⟨a, ha, hmin⟩ := exists_eq_zMin key hl
    exact hmin ▸ hall a ha

/-- `zMin` is invariant under list permutations (`main.tex:152`). -/
theorem zMin_perm (key : α → ℝ) {l₁ l₂ : List α} (h : List.Perm l₁ l₂) :
    zMin key l₁ = zMin key l₂ := by
  by_cases h₁ : l₁ = []
  · subst h₁
    have h₂ : l₂ = [] := (List.Perm.nil_eq h).symm
    subst h₂
    rfl
  · have h₂ : l₂ ≠ [] := fun heq => h₁ (List.Perm.nil_eq (heq ▸ h.symm)).symm
    apply le_antisymm
    · exact (le_zMin_iff key h₂ _).mpr fun a ha => zMin_le key (h.mem_iff.mpr ha)
    · exact (le_zMin_iff key h₁ _).mpr fun a ha => zMin_le key (h.mem_iff.mp ha)

/-- Every element of `l` has key at most `zMax key l`. -/
theorem le_zMax (key : α → ℝ) {l : List α} {a : α} (ha : a ∈ l) :
    key a ≤ zMax key l := by
  cases l with
  | nil => cases ha
  | cons x xs =>
    simp only [zMax]
    rcases List.mem_cons.mp ha with rfl | hxs
    · exact init_le_foldl_max key xs (key a)
    · exact mem_le_foldl_max key xs (key x) hxs

/-- Every nonempty list attains its maximum key `zMax key l`. -/
theorem exists_eq_zMax (key : α → ℝ) {l : List α} (hl : l ≠ []) :
    ∃ a ∈ l, key a = zMax key l := by
  cases l with
  | nil => contradiction
  | cons x xs =>
    simp only [zMax]
    rcases foldl_max_eq_init_or_mem key xs (key x) with h | ⟨a, ha, heq⟩
    · exact ⟨x, List.mem_cons_self, h.symm⟩
    · exact ⟨a, List.mem_cons_of_mem x ha, heq⟩

/-- Characterization of upper bounds on `zMax key l` for nonempty lists. -/
theorem zMax_le_iff (key : α → ℝ) {l : List α} (hl : l ≠ []) (c : ℝ) :
    zMax key l ≤ c ↔ ∀ a ∈ l, key a ≤ c := by
  constructor
  · intro hc a ha
    exact (le_zMax key ha).trans hc
  · intro hall
    obtain ⟨a, ha, hmax⟩ := exists_eq_zMax key hl
    exact hmax ▸ hall a ha

/-- `zMax` is invariant under list permutations. -/
theorem zMax_perm (key : α → ℝ) {l₁ l₂ : List α} (h : List.Perm l₁ l₂) :
    zMax key l₁ = zMax key l₂ := by
  by_cases h₁ : l₁ = []
  · subst h₁
    have h₂ : l₂ = [] := (List.Perm.nil_eq h).symm
    subst h₂
    rfl
  · have h₂ : l₂ ≠ [] := fun heq => h₁ (List.Perm.nil_eq (heq ▸ h.symm)).symm
    apply le_antisymm
    · exact (zMax_le_iff key h₁ _).mpr fun a ha => le_zMax key (h.mem_iff.mp ha)
    · exact (zMax_le_iff key h₂ _).mpr fun a ha => le_zMax key (h.mem_iff.mpr ha)

/-- For any nonempty list, `zMin key l ≤ zMax key l`. -/
theorem zMin_le_zMax (key : α → ℝ) {l : List α} (hl : l ≠ []) :
    zMin key l ≤ zMax key l := by
  obtain ⟨a, ha, hmin⟩ := exists_eq_zMin key hl
  exact hmin ▸ le_zMax key ha

end Extrema

section MeanAndVariance

variable {α : Type*}

private lemma sum_map_const (l : List α) (c : ℝ) :
    (l.map fun _ => c).sum = (l.length : ℝ) * c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
    ring

private lemma sum_map_sub (l : List α) (f g : α → ℝ) :
    (l.map fun a => f a - g a).sum = (l.map f).sum - (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma sum_map_div (l : List α) (f : α → ℝ) (c : ℝ) :
    (l.map fun a => f a / c).sum = (l.map f).sum / c := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, ih]
    ring

private lemma sum_map_le_sum_map {l : List α} {f g : α → ℝ} (h : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h x List.mem_cons_self) (ih fun a ha => h a (List.mem_cons_of_mem x ha))

private lemma sum_map_eq_zero_iff_of_nonneg {l : List α} {f : α → ℝ}
    (hf : ∀ a ∈ l, 0 ≤ f a) :
    (l.map f).sum = 0 ↔ ∀ a ∈ l, f a = 0 := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    have hx : 0 ≤ f x := hf x List.mem_cons_self
    have hxs : ∀ a ∈ xs, 0 ≤ f a := fun a ha => hf a (List.mem_cons_of_mem x ha)
    have hsum_nn : 0 ≤ (xs.map f).sum := by
      simpa only [sum_map_const, mul_zero] using sum_map_le_sum_map (f := fun _ => (0 : ℝ)) hxs
    simp only [List.map_cons, List.sum_cons, List.mem_cons, forall_eq_or_imp]
    rw [add_eq_zero_iff_of_nonneg hx hsum_nn, ih hxs]

/-- `zMean` is invariant under list permutations (`main.tex:152`). -/
theorem zMean_perm (key : α → ℝ) {l₁ l₂ : List α} (h : List.Perm l₁ l₂) :
    zMean key l₁ = zMean key l₂ := by
  simp only [zMean, (h.map key).sum_eq, h.length_eq]

/-- Formula for the sum of keys in terms of `zMean`. -/
theorem length_mul_zMean (key : α → ℝ) {l : List α} (hl : l ≠ []) :
    (l.length : ℝ) * zMean key l = (l.map key).sum := by
  have hlen : (l.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (List.length_pos_of_ne_nil hl))
  simp only [zMean]
  field_simp [hlen]

/-- Compute `zMean key l` from the sum of keys on a nonempty list. -/
theorem zMean_eq_of_sum_eq (key : α → ℝ) {l : List α} {s : ℝ} (hsum : (l.map key).sum = s) :
    zMean key l = s / (l.length : ℝ) := by
  simp only [zMean, hsum]

/-- Compute `zVar key l` from the sum of squared deviations. -/
theorem zVar_eq_of_sum_sq_eq (key : α → ℝ) {l : List α} {s : ℝ}
    (hsum : (l.map fun a => (key a - zMean key l) ^ 2).sum = s) :
    zVar key l = s / (l.length : ℝ) := by
  simp only [zVar, hsum]

/-- Compute `zStd key l` when `zVar key l = σ ^ 2` with `0 ≤ σ`. -/
theorem zStd_eq_of_zVar_eq_sq (key : α → ℝ) {l : List α} {σ : ℝ}
    (hσ : 0 ≤ σ) (hvar : zVar key l = σ ^ 2) :
    zStd key l = σ := by
  rw [zStd, hvar, Real.sqrt_sq hσ]

/-- Lower bound `zMin key l ≤ zMean key l` for nonempty lists. -/
theorem zMin_le_zMean (key : α → ℝ) {l : List α} (hl : l ≠ []) :
    zMin key l ≤ zMean key l := by
  have hpos : (0 : ℝ) < (l.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hl)
  rw [zMean, le_div_iff₀ hpos]
  calc
    zMin key l * (l.length : ℝ) = (l.map fun _ => zMin key l).sum := by
      rw [sum_map_const]; ring
    _ ≤ (l.map key).sum := sum_map_le_sum_map fun a ha => zMin_le key ha

/-- Upper bound `zMean key l ≤ zMax key l` for nonempty lists. -/
theorem zMean_le_zMax (key : α → ℝ) {l : List α} (hl : l ≠ []) :
    zMean key l ≤ zMax key l := by
  have hpos : (0 : ℝ) < (l.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hl)
  rw [zMean, div_le_iff₀ hpos]
  calc
    (l.map key).sum ≤ (l.map fun _ => zMax key l).sum :=
      sum_map_le_sum_map fun a ha => le_zMax key ha
    _ = zMax key l * (l.length : ℝ) := by rw [sum_map_const]; ring

/-- Centering property: the empirical mean of centered values `s_i - μ` is `0` (`main.tex:124`). -/
theorem zMean_centered_eq_zero (key : α → ℝ) (l : List α) :
    zMean (fun a => key a - zMean key l) l = 0 := by
  by_cases hl : l = []
  · subst hl; simp [zMean]
  · simp only [zMean, sum_map_sub, sum_map_const]
    have hmul : (l.length : ℝ) * ((l.map key).sum / (l.length : ℝ)) = (l.map key).sum := by
      have hlen : (l.length : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (ne_of_gt (List.length_pos_of_ne_nil hl))
      field_simp [hlen]
    rw [hmul, sub_self, zero_div]

/-- `zVar` is always nonnegative. -/
theorem zVar_nonneg (key : α → ℝ) (l : List α) : 0 ≤ zVar key l := by
  unfold zVar
  apply div_nonneg _ (Nat.cast_nonneg _)
  have hnn : ∀ a ∈ l, (0 : ℝ) ≤ (key a - zMean key l) ^ 2 := fun _ _ => sq_nonneg _
  simpa only [sum_map_const, mul_zero] using sum_map_le_sum_map (f := fun _ => (0 : ℝ)) hnn

/-- `zStd` is always nonnegative. -/
theorem zStd_nonneg (key : α → ℝ) (l : List α) : 0 ≤ zStd key l :=
  Real.sqrt_nonneg _

/-- Squaring `zStd` recovers `zVar`. -/
theorem zStd_sq (key : α → ℝ) (l : List α) : zStd key l ^ 2 = zVar key l :=
  Real.sq_sqrt (zVar_nonneg key l)

/-- `zVar` is invariant under list permutations (`main.tex:152`). -/
theorem zVar_perm (key : α → ℝ) {l₁ l₂ : List α} (h : List.Perm l₁ l₂) :
    zVar key l₁ = zVar key l₂ := by
  simp only [zVar, zMean_perm key h, h.length_eq]
  rw [(h.map fun a => (key a - zMean key l₂) ^ 2).sum_eq]

/-- `zStd` is invariant under list permutations (`main.tex:152`). -/
theorem zStd_perm (key : α → ℝ) {l₁ l₂ : List α} (h : List.Perm l₁ l₂) :
    zStd key l₁ = zStd key l₂ := by
  simp only [zStd, zVar_perm key h]

/-- `zVar key l = 0` iff every element's key equals the empirical mean. -/
theorem zVar_eq_zero_iff (key : α → ℝ) {l : List α} (hl : l ≠ []) :
    zVar key l = 0 ↔ ∀ a ∈ l, key a = zMean key l := by
  have hlen : (l.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (List.length_pos_of_ne_nil hl))
  rw [zVar, div_eq_zero_iff, or_iff_left hlen]
  rw [sum_map_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [sq_eq_zero_iff, sub_eq_zero]

/-- `zStd key l = 0` iff every element's key equals the empirical mean. -/
theorem zStd_eq_zero_iff (key : α → ℝ) {l : List α} (hl : l ≠ []) :
    zStd key l = 0 ↔ ∀ a ∈ l, key a = zMean key l := by
  rw [zStd, Real.sqrt_eq_zero (zVar_nonneg key l), zVar_eq_zero_iff key hl]

/-- Early-termination soundness (Algorithm 1, `main.tex:153–154, 179–181`):
`min == mean` holds if and only if every element equals the mean. -/
theorem zMin_eq_zMean_iff_forall_eq (key : α → ℝ) {l : List α} (hl : l ≠ []) :
    zMin key l = zMean key l ↔ ∀ a ∈ l, key a = zMean key l := by
  constructor
  · intro hmin
    have hdiff_nn : ∀ a ∈ l, 0 ≤ key a - zMin key l :=
      fun a ha => sub_nonneg.mpr (zMin_le key ha)
    have hsum : (l.map fun a => key a - zMin key l).sum = 0 := by
      rw [sum_map_sub, sum_map_const, hmin, length_mul_zMean key hl, sub_self]
    intro a ha
    have h0 := (sum_map_eq_zero_iff_of_nonneg hdiff_nn).mp hsum a ha
    linarith
  · intro hall
    obtain ⟨a, ha, hmin⟩ := exists_eq_zMin key hl
    exact hmin.symm.trans (hall a ha)

/-- `min == mean` holds if and only if all elements of `l` have identical keys
(`main.tex:153–154, 179–181`). -/
theorem zMin_eq_zMean_iff_all_eq (key : α → ℝ) {l : List α} (hl : l ≠ []) :
    zMin key l = zMean key l ↔ ∀ a ∈ l, ∀ b ∈ l, key a = key b := by
  rw [zMin_eq_zMean_iff_forall_eq key hl]
  constructor
  · intro h a ha b hb
    rw [h a ha, h b hb]
  · intro h a ha
    have hsum : (l.map key).sum = (l.length : ℝ) * key a := by
      have heq : l.map key = l.map (fun _ => key a) :=
        List.map_congr_left fun b hb => h b hb a ha
      rw [heq, sum_map_const]
    have hlen : (l.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (List.length_pos_of_ne_nil hl))
    simp only [zMean, hsum]
    field_simp [hlen]

/-- `min == mean` holds if and only if `zStd key l = 0`. -/
theorem zMin_eq_zMean_iff_zStd_eq_zero (key : α → ℝ) {l : List α} (hl : l ≠ []) :
    zMin key l = zMean key l ↔ zStd key l = 0 := by
  rw [zMin_eq_zMean_iff_forall_eq key hl, zStd_eq_zero_iff key hl]

/-- Whenever the early-termination check `min == mean` fails, `zStd key l > 0`
(so division by `σ` in Algorithm 1 line 190 never divides by zero). -/
theorem zStd_pos_of_zMin_ne_zMean (key : α → ℝ) {l : List α} (hl : l ≠ [])
    (hne : zMin key l ≠ zMean key l) :
    0 < zStd key l :=
  lt_of_le_of_ne (zStd_nonneg key l)
    (Ne.symm (mt (zMin_eq_zMean_iff_zStd_eq_zero key hl).mpr hne))

/-- Parallel-axis identity: empirical variance about any point `c` exceeds `zVar` by `(μ - c)^2`. -/
theorem mean_sq_sub_eq_zVar_add_sq (key : α → ℝ) {l : List α} (hl : l ≠ []) (c : ℝ) :
    (l.map fun a => (key a - c) ^ 2).sum / (l.length : ℝ) =
      zVar key l + (zMean key l - c) ^ 2 := by
  have hlen : (l.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (List.length_pos_of_ne_nil hl))
  have hexp : ∀ a : α, (key a - c) ^ 2 =
      (key a - zMean key l) ^ 2 + 2 * (zMean key l - c) * (key a - zMean key l) +
        (zMean key l - c) ^ 2 := fun a => by ring
  have hsum_cent : (l.map fun a => key a - zMean key l).sum = 0 := by
    rw [sum_map_sub, sum_map_const, length_mul_zMean key hl, sub_self]
  have hsum : (l.map fun a => (key a - c) ^ 2).sum =
      (l.map fun a => (key a - zMean key l) ^ 2).sum +
        (l.length : ℝ) * (zMean key l - c) ^ 2 := by
    induction l with
    | nil => contradiction
    | cons x xs ih =>
      -- Direct algebraic decomposition via `List.sum_map_add`.
      clear ih hl hlen
      have h1 : ((x :: xs).map fun a => (key a - c) ^ 2).sum =
          ((x :: xs).map fun a => (key a - zMean key (x :: xs)) ^ 2).sum +
          2 * (zMean key (x :: xs) - c) *
            ((x :: xs).map fun a => key a - zMean key (x :: xs)).sum +
          ((x :: xs).length : ℝ) * (zMean key (x :: xs) - c) ^ 2 := by
        set μ := zMean key (x :: xs)
        clear hsum_cent
        generalize (x :: xs) = m
        induction m with
        | nil => simp
        | cons y ys ihy =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
          linarith [hexp y]
      rw [h1, hsum_cent, mul_zero, add_zero]
  rw [hsum, zVar]
  field_simp [hlen]

/-- Popoviciu variance bound: for any nonempty list, `zVar key l ≤ ((zMax - zMin) / 2)^2`. -/
theorem zVar_le_sq_div_four (key : α → ℝ) {l : List α} (hl : l ≠ []) :
    zVar key l ≤ ((zMax key l - zMin key l) / 2) ^ 2 := by
  set mid := (zMin key l + zMax key l) / 2
  have hlen_pos : (0 : ℝ) < (l.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hl)
  have hpar := mean_sq_sub_eq_zVar_add_sq key hl mid
  have hbound : (l.map fun a => (key a - mid) ^ 2).sum ≤
      (l.map fun _ => ((zMax key l - zMin key l) / 2) ^ 2).sum := by
    apply sum_map_le_sum_map
    intro a ha
    have hlo : zMin key l ≤ key a := zMin_le key ha
    have hhi : key a ≤ zMax key l := le_zMax key ha
    have habs : |key a - mid| ≤ (zMax key l - zMin key l) / 2 := by
      rw [abs_le]
      dsimp only [mid]
      constructor <;> linarith
    have hsq : |key a - mid| ^ 2 ≤ ((zMax key l - zMin key l) / 2) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) habs 2
    simpa only [sq_abs] using hsq
  have hdiv : (l.map fun a => (key a - mid) ^ 2).sum / (l.length : ℝ) ≤
      ((zMax key l - zMin key l) / 2) ^ 2 := by
    rw [div_le_iff₀ hlen_pos]
    calc
      (l.map fun a => (key a - mid) ^ 2).sum
        ≤ (l.map fun _ => ((zMax key l - zMin key l) / 2) ^ 2).sum := hbound
      _ = ((zMax key l - zMin key l) / 2) ^ 2 * (l.length : ℝ) := by
          rw [sum_map_const]; ring
  nlinarith [sq_nonneg (zMean key l - mid)]

/-- Standard deviation upper bound `zStd key l ≤ (zMax - zMin) / 2`. -/
theorem zStd_le_half_range (key : α → ℝ) {l : List α} (hl : l ≠ []) :
    zStd key l ≤ (zMax key l - zMin key l) / 2 := by
  have hrange : 0 ≤ (zMax key l - zMin key l) / 2 := by
    linarith [zMin_le_zMax key hl]
  rw [zStd, ← Real.sqrt_sq hrange]
  exact Real.sqrt_le_sqrt (zVar_le_sq_div_four key hl)

private lemma le_sum_map_of_mem {l : List α} {f : α → ℝ}
    (hf : ∀ c ∈ l, 0 ≤ f c) {a : α} (ha : a ∈ l) :
    f a ≤ (l.map f).sum := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hx : 0 ≤ f x := hf x List.mem_cons_self
    have hxs : ∀ c ∈ xs, 0 ≤ f c := fun c hc => hf c (List.mem_cons_of_mem x hc)
    have hsum : 0 ≤ (xs.map f).sum := by
      simpa only [sum_map_const, mul_zero] using sum_map_le_sum_map (f := fun _ => (0 : ℝ)) hxs
    rcases List.mem_cons.mp ha with rfl | hax
    · linarith
    · linarith [ih hxs hax]

private lemma sum_map_ge_two_distinct {l : List α} {f : α → ℝ}
    (hf : ∀ c ∈ l, 0 ≤ f c) {a b : α} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    f a + f b ≤ (l.map f).sum := by
  induction l with
  | nil => cases ha
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    have hxs_nn : ∀ c ∈ xs, 0 ≤ f c := fun c hc => hf c (List.mem_cons_of_mem x hc)
    rcases List.mem_cons.mp ha with rfl | hax <;> rcases List.mem_cons.mp hb with rfl | hbx
    · exact absurd rfl hab
    · linarith [le_sum_map_of_mem hxs_nn hbx]
    · linarith [le_sum_map_of_mem hxs_nn hax]
    · linarith [hf x List.mem_cons_self, ih hxs_nn hax hbx]

/-- Variance lower bound from the range: for any list with `zMin < zMax`,
`(zMax - zMin)^2 / (2 * l.length) ≤ zVar key l`. -/
theorem range_sq_div_le_zVar (key : α → ℝ) {l : List α} (hlt : zMin key l < zMax key l) :
    (zMax key l - zMin key l) ^ 2 / (2 * (l.length : ℝ)) ≤ zVar key l := by
  have hl : l ≠ [] := by
    rintro rfl
    simp [zMin, zMax] at hlt
  obtain ⟨a, ha, hmin⟩ := exists_eq_zMin key hl
  obtain ⟨b, hb, hmax⟩ := exists_eq_zMax key hl
  have hab : a ≠ b := fun heq => by
    subst heq
    linarith
  have hlen_pos : (0 : ℝ) < (l.length : ℝ) := Nat.cast_pos.mpr (List.length_pos_of_ne_nil hl)
  have htwo := sum_map_ge_two_distinct (l := l) (f := fun c => (key c - zMean key l) ^ 2)
    (fun _ _ => sq_nonneg _) ha hb hab
  have halg : (zMax key l - zMin key l) ^ 2 / 2 ≤
      (key a - zMean key l) ^ 2 + (key b - zMean key l) ^ 2 := by
    rw [hmin, hmax]
    nlinarith [sq_nonneg ((zMin key l + zMax key l) / 2 - zMean key l)]
  have hsum : (zMax key l - zMin key l) ^ 2 / 2 ≤
      (l.map fun c => (key c - zMean key l) ^ 2).sum := halg.trans htwo
  rw [zVar, div_le_div_iff₀ (by positivity) hlen_pos]
  nlinarith

/-- Translation equivariance of `zMean` on nonempty lists. -/
theorem zMean_add_const (key : α → ℝ) {l : List α} (hl : l ≠ []) (c : ℝ) :
    zMean (fun a => key a + c) l = zMean key l + c := by
  have hlen : (l.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (List.length_pos_of_ne_nil hl))
  have hadd : ∀ m : List α,
      (m.map fun a => key a + c).sum = (m.map key).sum + (m.length : ℝ) * c := by
    intro m
    induction m with
    | nil => simp
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih]
      ring
  simp only [zMean, hadd l]
  field_simp [hlen]

/-- Translation invariance of `zVar` on nonempty lists. -/
theorem zVar_add_const (key : α → ℝ) {l : List α} (hl : l ≠ []) (c : ℝ) :
    zVar (fun a => key a + c) l = zVar key l := by
  simp only [zVar, zMean_add_const key hl c]
  have heq : (l.map fun a => (key a + c - (zMean key l + c)) ^ 2) =
      (l.map fun a => (key a - zMean key l) ^ 2) := by
    apply List.map_congr_left
    intro a _
    ring
  rw [heq]

/-- Translation invariance of `zStd` on nonempty lists. -/
theorem zStd_add_const (key : α → ℝ) {l : List α} (hl : l ≠ []) (c : ℝ) :
    zStd (fun a => key a + c) l = zStd key l := by
  simp only [zStd, zVar_add_const key hl c]

/-- Exact mean of the uniform integer grid `[0, 1, ..., m - 1]`. -/
theorem zMean_range_cast {m : ℕ} (hm : 0 < m) :
    zMean (fun i : ℕ => (i : ℝ)) (List.range m) = ((m : ℝ) - 1) / 2 := by
  have hsum : ∀ n : ℕ, ((List.range n).map fun i : ℕ => (i : ℝ)).sum =
      (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_add,
        Nat.cast_one]
      ring
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  simp only [zMean, hsum m, List.length_range]
  field_simp [hm']

/-- Exact variance `(m^2 - 1) / 12` of the uniform integer grid `[0, 1, ..., m - 1]`. -/
theorem zVar_range_cast {m : ℕ} (hm : 0 < m) :
    zVar (fun i : ℕ => (i : ℝ)) (List.range m) = ((m : ℝ) ^ 2 - 1) / 12 := by
  have hsum_sq : ∀ n : ℕ, ((List.range n).map fun i : ℕ => ((i : ℝ)) ^ 2).sum =
      (n : ℝ) * ((n : ℝ) - 1) * (2 * (n : ℝ) - 1) / 6 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.map_append, List.sum_append, ih]
      simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero, Nat.cast_add,
        Nat.cast_one]
      ring
  have hl : List.range m ≠ [] := List.ne_nil_of_length_pos (by simpa using hm)
  have hpar := mean_sq_sub_eq_zVar_add_sq (fun i : ℕ => (i : ℝ)) hl 0
  simp only [sub_zero, List.length_range] at hpar
  rw [hsum_sq m, zMean_range_cast hm] at hpar
  have hm' : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hm)
  have hdiv : (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 / (m : ℝ) =
      ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := by
    field_simp [hm']
  rw [hdiv] at hpar
  linarith

end MeanAndVariance

section ZScoreProperties

variable {α : Type*}

/-- Centering of standardized z-scores: their empirical mean is `0` (`main.tex:124`). -/
theorem zMean_zScore_eq_zero (key : α → ℝ) (l : List α) :
    zMean (fun a => zScore key l (key a)) l = 0 := by
  simp only [zMean, zScore, sum_map_div]
  have hcent := zMean_centered_eq_zero key l
  simp only [zMean] at hcent
  by_cases hl : l = []
  · subst hl; simp
  · have hlen : (l.length : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (List.length_pos_of_ne_nil hl))
    have hsum : (l.map fun a => key a - (l.map key).sum / (l.length : ℝ)).sum = 0 := by
      exact (div_eq_zero_iff.mp hcent).resolve_right hlen
    rw [hsum, zero_div, zero_div]

/-- Unit variance of standardized z-scores when `zStd key l > 0` (`main.tex:125`). -/
theorem zVar_zScore_eq_one (key : α → ℝ) {l : List α} (hσ : 0 < zStd key l) :
    zVar (fun a => zScore key l (key a)) l = 1 := by
  have hvar_pos : 0 < zVar key l := by
    have := zStd_sq key l
    nlinarith
  have hvar_ne : zVar key l ≠ 0 := ne_of_gt hvar_pos
  rw [zVar, zMean_zScore_eq_zero key l]
  simp only [sub_zero, zScore]
  have hsq : (l.map fun a => ((key a - zMean key l) / zStd key l) ^ 2) =
      (l.map fun a => (key a - zMean key l) ^ 2 / zVar key l) := by
    apply List.map_congr_left
    intro a _
    rw [div_pow, zStd_sq key l]
  rw [hsq, sum_map_div]
  have hdef : (l.map fun a => (key a - zMean key l) ^ 2).sum / (l.length : ℝ) = zVar key l := rfl
  calc
    (l.map fun a => (key a - zMean key l) ^ 2).sum / zVar key l / (l.length : ℝ)
      = ((l.map fun a => (key a - zMean key l) ^ 2).sum / (l.length : ℝ)) / zVar key l := by ring
    _ = zVar key l / zVar key l := by rw [hdef]
    _ = 1 := div_self hvar_ne

/-- Unit standard deviation of standardized z-scores when `zStd key l > 0` (`main.tex:125`). -/
theorem zStd_zScore_eq_one (key : α → ℝ) {l : List α} (hσ : 0 < zStd key l) :
    zStd (fun a => zScore key l (key a)) l = 1 := by
  rw [zStd, zVar_zScore_eq_one key hσ, Real.sqrt_one]

/-- Z-score standardization preserves weak order (`main.tex:119, 126`). -/
theorem zScore_le_iff (key : α → ℝ) {l : List α} (hσ : 0 < zStd key l) (x y : ℝ) :
    zScore key l x ≤ zScore key l y ↔ x ≤ y := by
  simp only [zScore, div_le_div_iff_of_pos_right hσ, sub_le_sub_iff_right]

/-- Z-score standardization preserves strict order. -/
theorem zScore_lt_iff (key : α → ℝ) {l : List α} (hσ : 0 < zStd key l) (x y : ℝ) :
    zScore key l x < zScore key l y ↔ x < y := by
  simp only [zScore, div_lt_div_iff_of_pos_right hσ, sub_lt_sub_iff_right]

/-- `zScore` is invariant under list permutations (`main.tex:152`). -/
theorem zScore_perm (key : α → ℝ) {l₁ l₂ : List α} (h : List.Perm l₁ l₂) (x : ℝ) :
    zScore key l₁ x = zScore key l₂ x := by
  simp only [zScore, zMean_perm key h, zStd_perm key h]

/-- `zMinAbs` is invariant under list permutations (`main.tex:152`). -/
theorem zMinAbs_perm (key : α → ℝ) {l₁ l₂ : List α} (h : List.Perm l₁ l₂) :
    zMinAbs key l₁ = zMinAbs key l₂ := by
  simp only [zMinAbs, zMin_perm key h, zMean_perm key h, zStd_perm key h]

/-- Algebraic simplification of `zMinAbs`: since `min ≤ μ` and `σ > 0`,
`|(min - μ) / σ| = (μ - min) / σ`. -/
theorem zMinAbs_eq_sub_div (key : α → ℝ) {l : List α} (hl : l ≠ []) (hσ : 0 < zStd key l) :
    zMinAbs key l = (zMean key l - zMin key l) / zStd key l := by
  have hle : zMin key l - zMean key l ≤ 0 := sub_nonpos.mpr (zMin_le_zMean key hl)
  have hdiv : (zMin key l - zMean key l) / zStd key l ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg hle hσ.le
  rw [zMinAbs, abs_of_nonpos hdiv]
  ring

/-- Algebraic simplification of `zMap`: `h(x) = ((x - min) / σ) * scale`. -/
theorem zMap_eq_sub_zMin_div_zStd_mul (key : α → ℝ) {l : List α} (hl : l ≠ [])
    (hσ : 0 < zStd key l) (scale x : ℝ) :
    zMap key l scale x = (x - zMin key l) / zStd key l * scale := by
  rw [zMap, zScore, zMinAbs_eq_sub_div key hl hσ]
  have hσ_ne : zStd key l ≠ 0 := ne_of_gt hσ
  field_simp [hσ_ne]
  ring

/-- The shifted mapping `h` is nonnegative on every element of `l` (`main.tex:126`). -/
theorem zMap_nonneg_of_mem (key : α → ℝ) {l : List α} (hσ : 0 < zStd key l)
    {scale : ℝ} (hscale : 0 ≤ scale) {a : α} (ha : a ∈ l) :
    0 ≤ zMap key l scale (key a) := by
  have hl : l ≠ [] := List.ne_nil_of_mem ha
  rw [zMap_eq_sub_zMin_div_zStd_mul key hl hσ]
  exact mul_nonneg (div_nonneg (sub_nonneg.mpr (zMin_le key ha)) hσ.le) hscale

/-- `zMap` maps the minimum key to `0`. -/
theorem zMap_zMin (key : α → ℝ) {l : List α} (hl : l ≠ []) (hσ : 0 < zStd key l) (scale : ℝ) :
    zMap key l scale (zMin key l) = 0 := by
  rw [zMap_eq_sub_zMin_div_zStd_mul key hl hσ, sub_self, zero_div, zero_mul]

/-- `zMap` preserves weak order when `σ > 0` and `scale > 0` (`main.tex:119, 126`). -/
theorem zMap_le_iff (key : α → ℝ) {l : List α} (hσ : 0 < zStd key l)
    {scale : ℝ} (hscale : 0 < scale) (x y : ℝ) :
    zMap key l scale x ≤ zMap key l scale y ↔ x ≤ y := by
  simp only [zMap, mul_le_mul_iff_left₀ hscale, add_le_add_iff_right, zScore_le_iff key hσ]

/-- `zMap` preserves strict order when `σ > 0` and `scale > 0`. -/
theorem zMap_lt_iff (key : α → ℝ) {l : List α} (hσ : 0 < zStd key l)
    {scale : ℝ} (hscale : 0 < scale) (x y : ℝ) :
    zMap key l scale x < zMap key l scale y ↔ x < y := by
  simp only [zMap, mul_lt_mul_iff_left₀ hscale, add_lt_add_iff_right, zScore_lt_iff key hσ]

/-- `zMap` is invariant under list permutations (`main.tex:152`). -/
theorem zMap_perm (key : α → ℝ) {l₁ l₂ : List α} (h : List.Perm l₁ l₂) (scale x : ℝ) :
    zMap key l₁ scale x = zMap key l₂ scale x := by
  simp only [zMap, zScore_perm key h, zMinAbs_perm key h]

/-- Every bucket index lies strictly below `k` whenever `0 < k` (`main.tex:140–143`). -/
theorem zBucket_lt (key : α → ℝ) (l : List α) {k : ℕ} (hk : 0 < k) (scale x : ℝ) :
    zBucket key l k scale x < k := by
  unfold zBucket
  omega

/-- On nonnegative `zMap` values, the integer-floor formula `zBucketInt` agrees with `zBucket`. -/
theorem zBucketInt_eq_zBucket (key : α → ℝ) (l : List α) {k : ℕ} (hk : 0 < k) (scale x : ℝ)
    (hnn : 0 ≤ zMap key l scale x) :
    zBucketInt key l k scale x = (zBucket key l k scale x : ℤ) := by
  unfold zBucketInt zBucket
  rw [← Int.natCast_floor_eq_floor hnn]
  have hk1 : ((k : ℤ) - 1) = ((k - 1 : ℕ) : ℤ) := by omega
  rw [hk1, ← Nat.cast_min]

/-- The clipped bucket index `zBucket` is monotone in the key value. -/
theorem zBucket_mono (key : α → ℝ) {l : List α} (hσ : 0 < zStd key l)
    (k : ℕ) {scale : ℝ} (hscale : 0 < scale) {x y : ℝ} (hxy : x ≤ y) :
    zBucket key l k scale x ≤ zBucket key l k scale y := by
  unfold zBucket
  exact min_le_min_right (k - 1) (Nat.floor_mono ((zMap_le_iff key hσ hscale x y).mpr hxy))

/-- Strict bucket order implies strict key order (`main.tex:118`). -/
theorem lt_of_zBucket_lt (key : α → ℝ) {l : List α} (hσ : 0 < zStd key l)
    (k : ℕ) {scale : ℝ} (hscale : 0 < scale) {x y : ℝ}
    (hb : zBucket key l k scale x < zBucket key l k scale y) :
    x < y := by
  by_contra h
  push Not at h
  exact (not_lt_of_ge (zBucket_mono key hσ k hscale h)) hb

/-- `zBucket` is invariant under list permutations (`main.tex:152`). -/
theorem zBucket_perm (key : α → ℝ) {l₁ l₂ : List α} (h : List.Perm l₁ l₂)
    (k : ℕ) (scale x : ℝ) :
    zBucket key l₁ k scale x = zBucket key l₂ k scale x := by
  simp only [zBucket, zMap_perm key h]

/-- Popoviciu lower bound on `zMap` at the maximum element: `2 * scale ≤ h(max)`. -/
theorem two_mul_scale_le_zMap_zMax (key : α → ℝ) {l : List α} (hl : l ≠ [])
    (hσ : 0 < zStd key l) {scale : ℝ} (hscale : 0 ≤ scale) :
    2 * scale ≤ zMap key l scale (zMax key l) := by
  rw [zMap_eq_sub_zMin_div_zStd_mul key hl hσ]
  have hstd := zStd_le_half_range key hl
  have h2 : 2 ≤ (zMax key l - zMin key l) / zStd key l := by
    rw [le_div_iff₀ hσ]
    linarith
  exact mul_le_mul_of_nonneg_right h2 hscale

/-- The minimum element always lands in bucket `0`. -/
theorem zBucket_zMin_eq_zero (key : α → ℝ) {l : List α} (hl : l ≠ [])
    (hσ : 0 < zStd key l) (k : ℕ) (scale : ℝ) :
    zBucket key l k scale (zMin key l) = 0 := by
  simp only [zBucket, zMap_zMin key hl hσ, Nat.floor_zero, zero_min]

/-- Whenever `2 ≤ k` and `1 / 2 ≤ scale`, the maximum element lands in a bucket `≥ 1`. -/
theorem one_le_zBucket_zMax (key : α → ℝ) {l : List α} (hl : l ≠ [])
    (hσ : 0 < zStd key l) {k : ℕ} (hk : 2 ≤ k) {scale : ℝ} (hscale : (1 : ℝ) / 2 ≤ scale) :
    1 ≤ zBucket key l k scale (zMax key l) := by
  have h1 : (1 : ℝ) ≤ zMap key l scale (zMax key l) := by
    have h2 := two_mul_scale_le_zMap_zMax key hl hσ (by linarith)
    linarith
  have hfl : 1 ≤ ⌊zMap key l scale (zMax key l)⌋₊ := Nat.le_floor (by simpa using h1)
  unfold zBucket
  exact le_min hfl (by omega)

/-- If `zMap key l scale x < 1`, then `zBucket key l k scale x = 0`. -/
theorem zBucket_eq_zero_of_lt_one (key : α → ℝ) (l : List α) (k : ℕ) (scale x : ℝ)
    (h : zMap key l scale x < 1) :
    zBucket key l k scale x = 0 := by
  have hfl : ⌊zMap key l scale x⌋₊ = 0 := Nat.floor_eq_zero.mpr h
  simp only [zBucket, hfl, zero_min]

/-- When `zMap key l scale x < k - 1`, clipping at `k - 1` does not fire and `zBucket` equals
`⌊zMap key l scale x⌋₊`. -/
theorem zBucket_eq_floor_of_lt (key : α → ℝ) (l : List α) (k : ℕ) (scale x : ℝ)
    (h : zMap key l scale x < ((k - 1 : ℕ) : ℝ)) :
    zBucket key l k scale x = ⌊zMap key l scale x⌋₊ := by
  have hfl : ⌊zMap key l scale x⌋₊ ≤ k - 1 := by
    by_cases hnn : 0 ≤ zMap key l scale x
    · exact ((Nat.floor_lt hnn).mpr h).le
    · push Not at hnn
      rw [Nat.floor_of_nonpos hnn.le]
      exact Nat.zero_le _
  exact min_eq_left hfl

/-- Any two unclipped values landing in the same bucket are separated by strictly less than
`zStd / scale`. -/
theorem abs_sub_lt_of_zBucket_eq (key : α → ℝ) {l : List α} (hl : l ≠ [])
    (hσ : 0 < zStd key l) (k : ℕ) {scale : ℝ} (hscale : 0 < scale) {x y : ℝ}
    (hx_nn : 0 ≤ zMap key l scale x) (hy_nn : 0 ≤ zMap key l scale y)
    (hx_lt : zMap key l scale x < ((k - 1 : ℕ) : ℝ))
    (hy_lt : zMap key l scale y < ((k - 1 : ℕ) : ℝ))
    (heq : zBucket key l k scale x = zBucket key l k scale y) :
    |x - y| < zStd key l / scale := by
  rw [zBucket_eq_floor_of_lt key l k scale x hx_lt,
    zBucket_eq_floor_of_lt key l k scale y hy_lt] at heq
  have hx1 : (⌊zMap key l scale x⌋₊ : ℝ) ≤ zMap key l scale x := Nat.floor_le hx_nn
  have hx2 : zMap key l scale x < (⌊zMap key l scale x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  have hy1 : (⌊zMap key l scale y⌋₊ : ℝ) ≤ zMap key l scale y := Nat.floor_le hy_nn
  have hy2 : zMap key l scale y < (⌊zMap key l scale y⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [heq] at hx1 hx2
  have hdiff : |zMap key l scale x - zMap key l scale y| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  rw [zMap_eq_sub_zMin_div_zStd_mul key hl hσ, zMap_eq_sub_zMin_div_zStd_mul key hl hσ] at hdiff
  have hrew : (x - zMin key l) / zStd key l * scale - (y - zMin key l) / zStd key l * scale =
      (x - y) * (scale / zStd key l) := by
    ring
  rw [hrew, abs_mul, abs_of_pos (div_pos hscale hσ)] at hdiff
  rw [lt_div_iff₀ hscale]
  have hmul := mul_lt_mul_of_pos_right hdiff hσ
  have hσ_ne : zStd key l ≠ 0 := ne_of_gt hσ
  have hsimp : |x - y| * (scale / zStd key l) * zStd key l = |x - y| * scale := by
    field_simp [hσ_ne]
  linarith

/-- If `j ≤ zMap key l scale x < j + 1` and `j < k`, then `zBucket key l k scale x = j`. -/
theorem zBucket_eq_of_mem_Ico (key : α → ℝ) (l : List α) {k j : ℕ} (hjk : j < k)
    (scale x : ℝ) (hlo : (j : ℝ) ≤ zMap key l scale x)
    (hhi : zMap key l scale x < (j : ℝ) + 1) :
    zBucket key l k scale x = j := by
  have hfl : ⌊zMap key l scale x⌋₊ = j :=
    (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg j) hlo)).mpr ⟨hlo, hhi⟩
  unfold zBucket
  rw [hfl]
  exact min_eq_left (by omega)

end ZScoreProperties

section MidpointEstimator

variable {α : Type*}

/-- Exact inverse identity for `meanEst` (`main.tex:238–242`):
`h(meanEst(j)) = j + 1 / 2`. -/
theorem zMap_meanEst (key : α → ℝ) (l : List α) (hσ : 0 < zStd key l)
    {scale : ℝ} (hscale : scale ≠ 0) (j : ℕ) :
    zMap key l scale (meanEst (zMean key l) (zStd key l) (zMinAbs key l) scale j) =
      (j : ℝ) + 1 / 2 := by
  have hσ_ne : zStd key l ≠ 0 := ne_of_gt hσ
  unfold zMap zScore meanEst
  field_simp [hσ_ne, hscale]
  ring

/-- Midpoint identity (`main.tex:235–242`): if `h(x) = j` and `h(y) = j + 1`,
then `meanEst(j) = (x + y) / 2`. -/
theorem meanEst_eq_midpoint (key : α → ℝ) (l : List α) (hσ : 0 < zStd key l)
    {scale : ℝ} (hscale : scale ≠ 0) (j : ℕ) {x y : ℝ}
    (hx : zMap key l scale x = (j : ℝ)) (hy : zMap key l scale y = (j : ℝ) + 1) :
    meanEst (zMean key l) (zStd key l) (zMinAbs key l) scale j = (x + y) / 2 := by
  have hσ_ne : zStd key l ≠ 0 := ne_of_gt hσ
  have hm := zMap_meanEst key l hσ hscale j
  set m := meanEst (zMean key l) (zStd key l) (zMinAbs key l) scale j
  have havg : zMap key l scale m = (zMap key l scale x + zMap key l scale y) / 2 := by
    rw [hm, hx, hy]; ring
  unfold zMap zScore at havg
  have hlin : (m - zMean key l) / zStd key l =
      ((x - zMean key l) / zStd key l + (y - zMean key l) / zStd key l) / 2 := by
    have h1 : ((m - zMean key l) / zStd key l + zMinAbs key l) * scale =
        (((x - zMean key l) / zStd key l + (y - zMean key l) / zStd key l) / 2 +
          zMinAbs key l) * scale := by
      linarith
    have h2 := mul_right_cancel₀ hscale h1
    linarith
  have h3 : m - zMean key l = ((x - zMean key l) + (y - zMean key l)) / 2 := by
    have hmul := congrArg (· * zStd key l) hlin
    field_simp [hσ_ne] at hmul
    linarith
  linarith

/-- Closed-form expression for `meanEst` from `zMin`:
`meanEst μ σ Zmin scale j = zMin + ((j + 1 / 2) / scale) * σ`. -/
theorem meanEst_eq_zMin_add (key : α → ℝ) {l : List α} (hl : l ≠ []) (hσ : 0 < zStd key l)
    (scale : ℝ) (j : ℕ) :
    meanEst (zMean key l) (zStd key l) (zMinAbs key l) scale j =
      zMin key l + ((j : ℝ) + 1 / 2) / scale * zStd key l := by
  have hσ_ne : zStd key l ≠ 0 := ne_of_gt hσ
  rw [meanEst, zMinAbs_eq_sub_div key hl hσ]
  field_simp [hσ_ne]
  ring

end MidpointEstimator

section EquationOneNote

/-- Counterexample for the sign convention in Equation (1) (`main.tex:130–132`):
if `z_min` denotes the raw signed minimum z-score `(min - μ) / σ` rather than `|(min - μ) / σ|`
(cf. prose `main.tex:126` and Algorithm 1 `main.tex:190`), then on `S = [0, 2]` with `scale = 1`,
Equation (1) evaluates to `-2 < 0`, placing `0` outside `{0, ..., k - 1}` for every `k ≥ 1`. -/
theorem zMapLiteral_neg_counterexample :
    let l : List ℝ := [0, 2]
    zMean id l = 1 ∧ zStd id l = 1 ∧ zScore id l (zMin id l) = -1 ∧
      zMapLiteral id l 1 0 = -2 ∧ ⌊zMapLiteral id l 1 0⌋ = -2 ∧
      ∀ k : ℕ, 1 ≤ k → min ⌊zMapLiteral id l 1 0⌋ ((k : ℤ) - 1) < 0 := by
  intro l
  have hmean : zMean id l = 1 := by
    simp only [zMean, l, List.map_cons, List.map_nil, id_eq, List.sum_cons, List.sum_nil,
      List.length_cons, List.length_nil]
    norm_num
  have hmin : zMin id l = 0 := by
    simp only [zMin, l, List.foldl_cons, List.foldl_nil, id_eq]
    norm_num
  have hvar : zVar id l = 1 := by
    simp only [zVar, hmean, l, List.map_cons, List.map_nil, id_eq, List.sum_cons, List.sum_nil,
      List.length_cons, List.length_nil]
    norm_num
  have hstd : zStd id l = 1 := by
    rw [zStd, hvar, Real.sqrt_one]
  have hzmin : zScore id l (zMin id l) = -1 := by
    rw [zScore, hmin, hmean, hstd]
    norm_num
  have hlit : zMapLiteral id l 1 0 = -2 := by
    rw [zMapLiteral, hzmin, zScore, hmean, hstd]
    norm_num
  have hfl : ⌊(-2 : ℝ)⌋ = (-2 : ℤ) := by
    have hcast : ((-2 : ℤ) : ℝ) = (-2 : ℝ) := by norm_num
    rw [← hcast]
    exact Int.floor_intCast (-2)
  refine ⟨hmean, hstd, hzmin, hlit, ?_, ?_⟩
  · rw [hlit]
    exact hfl
  · intro k _
    rw [hlit, hfl]
    omega

end EquationOneNote

end Papers.arxiv_2605_14419
