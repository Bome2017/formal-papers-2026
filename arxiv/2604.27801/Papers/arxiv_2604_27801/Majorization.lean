module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Blanco-Romero, Florina Almenares
   Mendoza, "Variational and Majorization Principles in Lattice Reduction", arXiv:2604.27801,
   https://arxiv.org/abs/2604.27801. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Logic.Relation
public import TauCeti.Analysis.Convex.Majorization
public import TauCeti.Analysis.Convex.PermutationOrbit

import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# T-Transforms, Majorization, Schur-Convexity, and Entropy Functionals

This module formalizes the majorization framework of Section 3.4, Remark 1,
and Appendix B (C.1, Schur-$K$) of Javier Blanco-Romero and Florina Almenares Mendoza,
*Variational and Majorization Principles in Lattice Reduction* (`arXiv:2604.27801`), reusing
`TauCeti.robinHood`, `TauCeti.prefixSum`, and Rado's theorem
(`TauCeti.mem_convexHull_range_comp_perm_iff`).

## Main definitions

* `Papers.arxiv_2604_27801.tTransform`: the T-transform `T_{i,j,ε}` (Section 3.4, Definition 3),
  realized via `TauCeti.robinHood`.
* `Papers.arxiv_2604_27801.IsTTransformStep`: a single strict T-transform step `y = T_{i,j,ε} x`
  with `x i > x j` and `0 < ε < x i - x j`.
* `Papers.arxiv_2604_27801.TTransformMajorizedBy`: reachability by finitely many T-transforms
  (Section 3.4, Definition 4).
* `Papers.arxiv_2604_27801.IsClassicalMajorizedBy`: classical Marshall–Olkin–Arnold majorization
  via the permutohedron `convexHull ℝ (Set.range (fun σ ↦ x ∘ σ))`.
* `Papers.arxiv_2604_27801.IsSchurConvex`, `IsStrictSchurConvex`, `IsSchurConcave`,
  `IsStrictSchurConcave`, `IsSymmetric`, `IsMOAStrictSchurConvex`: Schur-convexity notions
  (Section 3.4, Definition 5).
* `Papers.arxiv_2604_27801.profileSumSq`, `profileMean`, `profileVariance`: quadratic profile
  statistics.
* `Papers.arxiv_2604_27801.shannonEntropy`, `renyiEntropy`, `minEntropy`, `schurTopK`:
  entropy functionals (Remark 1) and the top-`K` partial sum counterexample (Appendix B, C.1).

## Main results

* `isClassicalMajorizedBy_iff_tTransformMajorizedBy_sortDesc`: classical majorization holds iff
  the decreasing rearrangement of `y` is reachable from that of `x` by finitely many strict
  T-transforms.
* `StrictConvexOn.isStrictSchurConvex_sum`, `StrictConvexOn.isMOAStrictSchurConvex_sum`:
  separable sums of strictly convex functions are strictly Schur-convex.
* `isStrictSchurConvex_profileSumSq`: `x ↦ ∑ i, x i ^ 2` is strictly Schur-convex.
* `shannonEntropy_lt_of_isTTransformStep`, `renyiEntropy_lt_of_isTTransformStep`:
  normalized Shannon and Rényi entropies (`α ∈ (0, 1) ∪ (1, ∞)`) strictly increase under every
  T-transform on positive tuples (Remark 1).
* `minEntropy_le_of_isTTransformStep`, `not_isStrictSchurConcave_minEntropy_fin3`:
  Rényi min-entropy is weakly but not strictly Schur-concave (Remark 1).
* `schurTopK_isSchurConvex`, `schurTopK_not_isStrictSchurConvex`:
  top-`K` partial sums are symmetric and weakly Schur-convex, but not strictly Schur-convex
  for `3 ≤ d` and `1 ≤ K < d` (Appendix B, C.1).
-/

public section

open Finset Function

namespace Papers.arxiv_2604_27801

/-! ### T-transforms and majorization (Section 3.4, Definitions 3–4) -/

section TTransform

variable {d : ℕ}

/-- The T-transform `T_{i,j,ε}` acting on `x : Fin d → ℝ` by subtracting `ε` from coordinate `i`
and adding `ε` to coordinate `j`, leaving all other coordinates unchanged (Definition 3). -/
@[expose] def tTransform (x : Fin d → ℝ) (i j : Fin d) (ε : ℝ) : Fin d → ℝ :=
  TauCeti.robinHood x i j ε

/-- At coordinate `i ≠ j`, `tTransform x i j ε` subtracts `ε`. -/
@[simp]
theorem tTransform_apply_left (x : Fin d → ℝ) {i j : Fin d} (hij : i ≠ j) (ε : ℝ) :
    tTransform x i j ε i = x i - ε :=
  TauCeti.robinHood_apply_left x hij ε

/-- At coordinate `j ≠ i`, `tTransform x i j ε` adds `ε`. -/
@[simp]
theorem tTransform_apply_right (x : Fin d → ℝ) {i j : Fin d} (hij : i ≠ j) (ε : ℝ) :
    tTransform x i j ε j = x j + ε :=
  TauCeti.robinHood_apply_right x hij ε

/-- At coordinates other than `i` and `j`, `tTransform x i j ε` leaves `x` unchanged. -/
@[simp]
theorem tTransform_apply_of_ne (x : Fin d → ℝ) {i j k : Fin d} (hi : k ≠ i) (hj : k ≠ j)
    (ε : ℝ) : tTransform x i j ε k = x k :=
  TauCeti.robinHood_apply_of_ne x hi hj ε

/-- A T-transform preserves the total coordinate sum. -/
@[simp]
theorem sum_tTransform (x : Fin d → ℝ) (i j : Fin d) (ε : ℝ) :
    ∑ k, tTransform x i j ε k = ∑ k, x k :=
  TauCeti.sum_robinHood x i j ε

/-- Affine-ray representation of a T-transform:
`tTransform x i j ε = x + ε • (Pi.single j 1 - Pi.single i 1)`. -/
theorem tTransform_eq_add_smul (x : Fin d → ℝ) (i j : Fin d) (ε : ℝ) :
    tTransform x i j ε =
      x + ε • (Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) - Pi.single (M := fun _ ↦ ℝ) i (1 : ℝ)) := by
  ext m
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
  rcases eq_or_ne i j with rfl | hij
  · simp [tTransform, TauCeti.robinHood_self]
  rcases eq_or_ne m i with rfl | hmi
  · rw [tTransform_apply_left x hij]; simp [hij, sub_eq_add_neg]
  rcases eq_or_ne m j with rfl | hmj
  · rw [tTransform_apply_right x hij]; simp [hij.symm]
  · rw [tTransform_apply_of_ne x hmi hmj]; simp [hmi, hmj]

/-- `IsTTransformStep x y` means `y = T_{i,j,ε} x` for some coordinates `i, j` with `x i > x j`
and strictly interior transfer `ε ∈ (0, x i - x j)` (Definition 3). -/
def IsTTransformStep (x y : Fin d → ℝ) : Prop :=
  ∃ (i j : Fin d) (ε : ℝ), x j < x i ∧ 0 < ε ∧ ε < x i - x j ∧ y = tTransform x i j ε

/-- Characterization of `IsTTransformStep`. -/
theorem isTTransformStep_iff {x y : Fin d → ℝ} :
    IsTTransformStep x y ↔
      ∃ (i j : Fin d) (ε : ℝ), x j < x i ∧ 0 < ε ∧ ε < x i - x j ∧ y = tTransform x i j ε :=
  Iff.rfl

/-- `TTransformMajorizedBy y x` (written `y ≺ x` in Definition 4) holds when `y` is reachable
from `x` by finitely many T-transforms. -/
def TTransformMajorizedBy (y x : Fin d → ℝ) : Prop :=
  Relation.ReflTransGen IsTTransformStep x y

/-- Characterization of `TTransformMajorizedBy`. -/
theorem tTransformMajorizedBy_iff {y x : Fin d → ℝ} :
    TTransformMajorizedBy y x ↔ Relation.ReflTransGen IsTTransformStep x y :=
  Iff.rfl

/-- Classical Marshall–Olkin–Arnold majorization `y ≺ x`: by Rado's theorem
(`TauCeti.mem_convexHull_range_comp_perm_iff`), `y` lies in the convex hull of the permutation
orbit of `x`. -/
def IsClassicalMajorizedBy (y x : Fin d → ℝ) : Prop :=
  y ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin d) ↦ x ∘ σ)

/-- Characterization of `IsClassicalMajorizedBy`. -/
theorem isClassicalMajorizedBy_iff {y x : Fin d → ℝ} :
    IsClassicalMajorizedBy y x ↔
      y ∈ convexHull ℝ (Set.range fun σ : Equiv.Perm (Fin d) ↦ x ∘ σ) :=
  Iff.rfl

/-- Every tuple majorizes itself in the T-transform order. -/
theorem TTransformMajorizedBy.refl (x : Fin d → ℝ) : TTransformMajorizedBy x x :=
  Relation.ReflTransGen.refl

/-- A single T-transform step implies T-transform majorization. -/
theorem IsTTransformStep.tTransformMajorizedBy {x y : Fin d → ℝ} (h : IsTTransformStep x y) :
    TTransformMajorizedBy y x :=
  Relation.ReflTransGen.single h

/-- T-transform majorization is transitive. -/
theorem TTransformMajorizedBy.trans {z y x : Fin d → ℝ} (hzy : TTransformMajorizedBy z y)
    (hyx : TTransformMajorizedBy y x) : TTransformMajorizedBy z x :=
  Relation.ReflTransGen.trans hyx hzy

/-- Every tuple classically majorizes itself. -/
theorem IsClassicalMajorizedBy.refl (x : Fin d → ℝ) : IsClassicalMajorizedBy x x :=
  subset_convexHull ℝ _ ⟨1, rfl⟩

/-- Classical majorization is invariant under coordinate permutations on the left. -/
theorem IsClassicalMajorizedBy.comp_perm_left {y x : Fin d → ℝ} (h : IsClassicalMajorizedBy y x)
    (σ : Equiv.Perm (Fin d)) : IsClassicalMajorizedBy (y ∘ σ) x :=
  (Equiv.Perm.comp_perm_mem_convexHull_range_comp_perm_iff σ).2 h

/-- Classical majorization is invariant under coordinate permutations on the right. -/
theorem IsClassicalMajorizedBy.comp_perm_right {y x : Fin d → ℝ} (h : IsClassicalMajorizedBy y x)
    (σ : Equiv.Perm (Fin d)) : IsClassicalMajorizedBy y (x ∘ σ) := by
  have hrange : (Set.range fun τ : Equiv.Perm (Fin d) ↦ (x ∘ σ) ∘ τ) =
      Set.range fun τ : Equiv.Perm (Fin d) ↦ x ∘ τ := by
    ext z
    simp only [Set.mem_range]
    exact ⟨fun ⟨τ, hτ⟩ ↦ ⟨σ * τ, hτ⟩, fun ⟨τ, hτ⟩ ↦ ⟨σ⁻¹ * τ, by
      ext i
      simpa [Equiv.Perm.coe_mul] using congr_fun hτ i⟩⟩
  simpa [IsClassicalMajorizedBy, hrange] using h

/-- Classical majorization is transitive. -/
theorem IsClassicalMajorizedBy.trans {z y x : Fin d → ℝ} (hzy : IsClassicalMajorizedBy z y)
    (hyx : IsClassicalMajorizedBy y x) : IsClassicalMajorizedBy z x := by
  refine convexHull_min ?_ (convex_convexHull ℝ _) hzy
  rintro _ ⟨σ, rfl⟩
  exact hyx.comp_perm_left σ

/-- A single T-transform step preserves the total sum. -/
theorem IsTTransformStep.sum_eq {x y : Fin d → ℝ} (h : IsTTransformStep x y) :
    ∑ k, y k = ∑ k, x k := by
  obtain ⟨i, j, ε, -, -, -, rfl⟩ := h
  exact sum_tTransform x i j ε

/-- T-transform majorization preserves the total sum. -/
theorem TTransformMajorizedBy.sum_eq {y x : Fin d → ℝ} (h : TTransformMajorizedBy y x) :
    ∑ k, y k = ∑ k, x k := by
  induction h with
  | refl => rfl
  | tail _ hstep ih => exact hstep.sum_eq.trans ih

/-- Every single T-transform step lies in the permutohedron of `x`. -/
theorem IsTTransformStep.isClassicalMajorizedBy {x y : Fin d → ℝ} (h : IsTTransformStep x y) :
    IsClassicalMajorizedBy y x := by
  obtain ⟨i, j, ε, -, hε0, hεlt, rfl⟩ := h
  exact (convex_convexHull ℝ _).robinHood_mem (subset_convexHull ℝ _ ⟨1, rfl⟩)
    (subset_convexHull ℝ _ ⟨Equiv.swap i j, rfl⟩) hε0.le hεlt.le

/-- Every T-transform majorization implies classical Marshall–Olkin–Arnold majorization. -/
theorem TTransformMajorizedBy.isClassicalMajorizedBy {y x : Fin d → ℝ}
    (h : TTransformMajorizedBy y x) : IsClassicalMajorizedBy y x := by
  induction h with
  | refl => exact IsClassicalMajorizedBy.refl x
  | tail _ hstep ih => exact hstep.isClassicalMajorizedBy.trans ih

/-- Auxiliary identity for a separable function under a T-transform: only coordinates `i` and `j`
change. -/
theorem sum_tTransform_sub_sum (ψ : ℝ → ℝ) (x : Fin d → ℝ) {i j : Fin d} (hij : i ≠ j) (ε : ℝ) :
    ∑ k, ψ (tTransform x i j ε k) - ∑ k, ψ (x k) =
      (ψ (x i - ε) + ψ (x j + ε)) - (ψ (x i) + ψ (x j)) := by
  rw [← sum_sub_distrib]
  have hzero : ∀ k ∈ univ, k ∉ ({i, j} : Finset (Fin d)) →
      ψ (tTransform x i j ε k) - ψ (x k) = 0 := by
    intro k _ hk
    simp only [mem_insert, mem_singleton, not_or] at hk
    rw [tTransform_apply_of_ne x hk.1 hk.2, sub_self]
  rw [← sum_subset (subset_univ ({i, j} : Finset (Fin d))) hzero, sum_pair hij,
    tTransform_apply_left x hij, tTransform_apply_right x hij]
  ring

/-- A single T-transform step strictly decreases the sum of squares by `2 ε (x i - x j - ε)`. -/
theorem sum_sq_tTransform_eq (x : Fin d → ℝ) {i j : Fin d} (hij : i ≠ j) (ε : ℝ) :
    ∑ k, tTransform x i j ε k ^ 2 = ∑ k, x k ^ 2 - 2 * ε * (x i - x j - ε) := by
  have h := sum_tTransform_sub_sum (fun t : ℝ ↦ t ^ 2) x hij ε
  linarith

/-- A single T-transform step strictly decreases the sum of squares. -/
theorem IsTTransformStep.sum_sq_lt {x y : Fin d → ℝ} (h : IsTTransformStep x y) :
    ∑ k, y k ^ 2 < ∑ k, x k ^ 2 := by
  obtain ⟨i, j, ε, hlt, hε0, hεlt, rfl⟩ := h
  have hij : i ≠ j := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
  rw [sum_sq_tTransform_eq x hij ε]
  have hpos : 0 < 2 * ε * (x i - x j - ε) := by nlinarith
  linarith

/-- A single T-transform step never fixes `x` and never produces a permutation of `x`. -/
theorem IsTTransformStep.not_perm {x y : Fin d → ℝ} (h : IsTTransformStep x y)
    (σ : Equiv.Perm (Fin d)) : y ≠ x ∘ σ := by
  intro heq
  have hsq : ∑ k, y k ^ 2 = ∑ k, x k ^ 2 := by
    rw [heq]
    exact Equiv.sum_comp σ fun k ↦ x k ^ 2
  linarith [h.sum_sq_lt]

/-- A single T-transform step produces a distinct vector. -/
theorem IsTTransformStep.ne {x y : Fin d → ℝ} (h : IsTTransformStep x y) : y ≠ x :=
  h.not_perm 1

/-- If `y` is reached from `x` by finitely many T-transforms and `y ≠ x`, then `∑ y k ^ 2`
is strictly smaller than `∑ x k ^ 2`. -/
theorem TTransformMajorizedBy.sum_sq_lt_of_ne {y x : Fin d → ℝ} (h : TTransformMajorizedBy y x)
    (hne : y ≠ x) : ∑ k, y k ^ 2 < ∑ k, x k ^ 2 := by
  induction h with
  | refl => exact absurd rfl hne
  | @tail z w hxz hzw ih =>
    rcases eq_or_ne z x with rfl | hzx
    · exact hzw.sum_sq_lt
    · exact hzw.sum_sq_lt.trans (ih hzx)

/-- If `y` is reached from `x` by finitely many T-transforms and `y ≠ x`, then `y` is not a
permutation of `x`. -/
theorem TTransformMajorizedBy.not_perm_of_ne {y x : Fin d → ℝ} (h : TTransformMajorizedBy y x)
    (hne : y ≠ x) (σ : Equiv.Perm (Fin d)) : y ≠ x ∘ σ := by
  intro heq
  have hsq : ∑ k, y k ^ 2 = ∑ k, x k ^ 2 := by
    rw [heq]
    exact Equiv.sum_comp σ fun k ↦ x k ^ 2
  linarith [h.sum_sq_lt_of_ne hne]

/-- Every T-transform step keeps coordinates within `[min, max]` of the source, preserving
coordinatewise positivity. -/
theorem IsTTransformStep.pos {x y : Fin d → ℝ} (h : IsTTransformStep x y)
    (hx : ∀ k, 0 < x k) (k : Fin d) : 0 < y k := by
  obtain ⟨i, j, ε, hlt, hε0, hεlt, rfl⟩ := h
  have hij : i ≠ j := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
  rcases eq_or_ne k i with rfl | hki
  · rw [tTransform_apply_left x hij]; linarith [hx j]
  rcases eq_or_ne k j with rfl | hkj
  · rw [tTransform_apply_right x hij]; linarith [hx k]
  · rw [tTransform_apply_of_ne x hki hkj]; exact hx k

/-- Strict Robin Hood step preserving prefix-sum domination while decreasing the Hamming distance
to an antitone target `u`. -/
private theorem exists_strict_tTransform_card_lt {y u : Fin d → ℝ} (hu : Antitone u)
    (hle : ∀ k, TauCeti.prefixSum k u ≤ TauCeti.prefixSum k y) (hsum : ∑ i, u i = ∑ i, y i)
    (hne : y ≠ u) :
    ∃ z, IsTTransformStep y z ∧
      #{i | z i ≠ u i} < #{i | y i ≠ u i} ∧
      ∀ l, TauCeti.prefixSum l u ≤ TauCeti.prefixSum l z := by
  classical
  set D : Finset (Fin d) := {i | y i ≠ u i}
  have hDne : D.Nonempty := let ⟨i, hi⟩ := Function.ne_iff.1 hne; ⟨i, by simpa [D] using hi⟩
  set j := D.min' hDne
  have hjD : y j ≠ u j := (mem_filter.1 (D.min'_mem hDne)).2
  have hbelow : ∀ i, i < j → y i = u i := fun i hi ↦ by
    by_contra h
    exact not_le.2 hi (D.min'_le i (by simp [D, h]))
  have hj : u j < y j := by
    have h1 := hle (j + 1)
    rw [TauCeti.prefixSum_succ j.isLt, TauCeti.prefixSum_succ j.isLt,
      TauCeti.prefixSum_congr fun i hi ↦ (hbelow i (Fin.lt_def.2 hi)).symm] at h1
    exact lt_of_le_of_ne (by simpa using h1) hjD.symm
  set P : Finset (Fin d) := {i | j < i ∧ y i < u i}
  have hP : P.Nonempty := by
    by_contra hPe
    have hge : ∀ i, u i ≤ y i := fun i ↦ by
      rcases lt_trichotomy i j with h | rfl | h
      · exact (hbelow i h).ge
      · exact hj.le
      · by_contra h'
        exact hPe ⟨i, by simp [P, h, not_le.1 h']⟩
    have : ∑ i, u i < ∑ i, y i := sum_lt_sum (fun i _ ↦ hge i) ⟨j, mem_univ _, hj⟩
    linarith
  set k := P.min' hP
  have hk : j < k ∧ y k < u k := (mem_filter.1 (P.min'_mem hP)).2
  have hmid : ∀ i, j < i → i < k → u i ≤ y i := fun i hji hik ↦ by
    by_contra h
    exact not_le.2 hik (P.min'_le i (by simp [P, hji, not_le.1 h]))
  have hjk : j ≠ k := hk.1.ne
  have huk_le_uj : u k ≤ u j := hu hk.1.le
  set ε := min (y j - u j) (u k - y k)
  have hε0 : 0 < ε := lt_min (sub_pos.2 hj) (sub_pos.2 hk.2)
  have hεj : ε ≤ y j - u j := min_le_left _ _
  have hεlt : ε < y j - y k := by linarith
  have hstep : IsTTransformStep y (tTransform y j k ε) := ⟨j, k, ε, by linarith, hε0, hεlt, rfl⟩
  refine ⟨tTransform y j k ε, hstep, card_lt_card ((ssubset_iff_of_subset fun i ↦ ?_).2 ?_),
    fun l ↦ ?_⟩
  · simp only [mem_filter, mem_univ, true_and, D]
    intro hi
    by_cases hij : i = j
    · exact hij ▸ hjD
    by_cases hik : i = k
    · exact hik ▸ hk.2.ne
    rwa [tTransform_apply_of_ne y hij hik] at hi
  · rcases min_choice (y j - u j) (u k - y k) with h | h
    · refine ⟨j, D.min'_mem hDne, ?_⟩
      simp [tTransform_apply_left y hjk, ε, h]
    · refine ⟨k, by simpa [D] using hk.2.ne, ?_⟩
      simp only [mem_filter, mem_univ, true_and, not_not, tTransform_apply_right y hjk, ε, h]
      ring
  · rw [tTransform, TauCeti.prefixSum_robinHood]
    by_cases hkl : (k : ℕ) < l
    · simpa [hkl, (Fin.lt_def.1 hk.1).trans hkl] using hle l
    by_cases hjl : (j : ℕ) < l
    · have hgap : y j - u j ≤ TauCeti.prefixSum l y - TauCeti.prefixSum l u := by
        rw [TauCeti.prefixSum_def, TauCeti.prefixSum_def, ← sum_sub_distrib]
        refine single_le_sum (f := fun i ↦ y i - u i) (fun i hi ↦ ?_) (by simpa using hjl)
        rcases lt_trichotomy i j with h | rfl | h
        · simp [hbelow i h]
        · exact sub_nonneg.2 hj.le
        · exact sub_nonneg.2 (hmid i h (Fin.lt_def.2 (by simp at hi; omega)))
      simp only [hjl, hkl, ite_true, ite_false, add_zero]
      linarith
    · simpa [hjl, hkl] using hle l

/-- Any antitone tuple whose prefix sums are bounded by those of `x` with equal total sum is
reachable from `x` by finitely many strict T-transforms. -/
theorem tTransformMajorizedBy_of_prefixSum_le_of_sum_eq {x u : Fin d → ℝ} (hu : Antitone u)
    (hle : ∀ k, TauCeti.prefixSum k u ≤ TauCeti.prefixSum k x) (hsum : ∑ i, u i = ∑ i, x i) :
    TTransformMajorizedBy u x := by
  classical
  induction hm : #{i | x i ≠ u i} using Nat.strong_induction_on generalizing x with
  | _ m ih =>
    rcases eq_or_ne x u with rfl | hne
    · exact TTransformMajorizedBy.refl x
    obtain ⟨z, hstep, hcard, hle'⟩ := exists_strict_tTransform_card_lt hu hle hsum hne
    have hrest : TTransformMajorizedBy u z :=
      ih _ (hm ▸ hcard) hle' (hsum.trans hstep.sum_eq.symm) rfl
    exact hrest.trans hstep.tTransformMajorizedBy

/-- **Bridge between Definition 4 and classical Marshall–Olkin–Arnold majorization**: `y` is
classically majorized by `x` iff the decreasing rearrangement of `y` is reachable from the
decreasing rearrangement of `x` by finitely many strict T-transforms. -/
theorem isClassicalMajorizedBy_iff_tTransformMajorizedBy_sortDesc {y x : Fin d → ℝ} :
    IsClassicalMajorizedBy y x ↔
      TTransformMajorizedBy (y ∘ Tuple.sortDesc y) (x ∘ Tuple.sortDesc x) := by
  constructor
  · intro h
    have h' : IsClassicalMajorizedBy y (x ∘ Tuple.sortDesc x) :=
      h.comp_perm_right (Tuple.sortDesc x)
    have hrado := (TauCeti.mem_convexHull_range_comp_perm_iff
      (Tuple.antitone_sortDesc x)).1 h'
    refine tTransformMajorizedBy_of_prefixSum_le_of_sum_eq (Tuple.antitone_sortDesc y) hrado.1 ?_
    simpa [Equiv.sum_comp] using hrado.2
  · intro h
    have hcl := h.isClassicalMajorizedBy
    have h1 := hcl.comp_perm_left (Tuple.sortDesc y).symm
    have h2 := h1.comp_perm_right (Tuple.sortDesc x).symm
    have hy : (y ∘ Tuple.sortDesc y) ∘ (Tuple.sortDesc y).symm = y := by
      ext i; simp
    have hx : (x ∘ Tuple.sortDesc x) ∘ (Tuple.sortDesc x).symm = x := by
      ext i; simp
    simpa [hy, hx] using h2

end TTransform

/-! ### Schur-convexity and quadratic profile statistics (Section 3.4, Definition 5) -/

section SchurConvex

variable {d : ℕ}

/-- A function `F : (Fin d → ℝ) → ℝ` is symmetric if it is invariant under all coordinate
permutations. -/
def IsSymmetric (F : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ), F (x ∘ σ) = F x

/-- Characterization of `IsSymmetric`. -/
theorem isSymmetric_iff {F : (Fin d → ℝ) → ℝ} :
    IsSymmetric F ↔ ∀ (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ), F (x ∘ σ) = F x :=
  Iff.rfl

/-- Applying a symmetric function to a permuted tuple preserves its value. -/
theorem IsSymmetric.comp_perm {F : (Fin d → ℝ) → ℝ} (hF : IsSymmetric F)
    (σ : Equiv.Perm (Fin d)) (x : Fin d → ℝ) : F (x ∘ σ) = F x :=
  hF σ x

/-- `F` is Schur-convex (Definition 5): `y ≺ x` implies `F y ≤ F x`. -/
def IsSchurConvex (F : (Fin d → ℝ) → ℝ) : Prop :=
  ∀ ⦃x y : Fin d → ℝ⦄, TTransformMajorizedBy y x → F y ≤ F x

/-- Characterization of `IsSchurConvex`. -/
theorem isSchurConvex_iff {F : (Fin d → ℝ) → ℝ} :
    IsSchurConvex F ↔ ∀ ⦃x y : Fin d → ℝ⦄, TTransformMajorizedBy y x → F y ≤ F x :=
  Iff.rfl

/-- Monotonicity of a Schur-convex function under T-transform majorization. -/
theorem IsSchurConvex.le_of_majorized {F : (Fin d → ℝ) → ℝ} (hF : IsSchurConvex F)
    {x y : Fin d → ℝ} (h : TTransformMajorizedBy y x) : F y ≤ F x :=
  hF h

/-- `F` is strictly Schur-convex (Definition 5): `y ≺ x` implies `F y ≤ F x`, with strict
inequality whenever `y ≠ x`. -/
structure IsStrictSchurConvex (F : (Fin d → ℝ) → ℝ) : Prop where
  /-- Monotonicity under T-transform majorization. -/
  le_of_majorized : ∀ ⦃x y : Fin d → ℝ⦄, TTransformMajorizedBy y x → F y ≤ F x
  /-- Strict decrease whenever `y ≠ x`. -/
  lt_of_majorized_ne : ∀ ⦃x y : Fin d → ℝ⦄, TTransformMajorizedBy y x → y ≠ x → F y < F x

/-- `F` is Schur-concave (Definition 5) if `-F` is Schur-convex. -/
def IsSchurConcave (F : (Fin d → ℝ) → ℝ) : Prop :=
  IsSchurConvex fun x ↦ -F x

/-- Characterization of `IsSchurConcave`. -/
theorem isSchurConcave_iff {F : (Fin d → ℝ) → ℝ} :
    IsSchurConcave F ↔ IsSchurConvex fun x ↦ -F x :=
  Iff.rfl

/-- `F` is strictly Schur-concave (Definition 5) if `-F` is strictly Schur-convex. -/
def IsStrictSchurConcave (F : (Fin d → ℝ) → ℝ) : Prop :=
  IsStrictSchurConvex fun x ↦ -F x

/-- Characterization of `IsStrictSchurConcave`. -/
theorem isStrictSchurConcave_iff {F : (Fin d → ℝ) → ℝ} :
    IsStrictSchurConcave F ↔ IsStrictSchurConvex fun x ↦ -F x :=
  Iff.rfl

/-- A strictly Schur-concave function strictly increases along any nontrivial majorization step. -/
theorem IsStrictSchurConcave.lt_of_majorized_ne {F : (Fin d → ℝ) → ℝ}
    (hF : IsStrictSchurConcave F) {x y : Fin d → ℝ} (h : TTransformMajorizedBy y x) (hne : y ≠ x) :
    F x < F y := by
  have hneg := IsStrictSchurConvex.lt_of_majorized_ne hF h hne
  linarith

/-- Classical Marshall–Olkin–Arnold strict Schur-convexity: `F y ≤ F x` whenever `y` is
classically majorized by `x`, with strict inequality whenever `y` is not a permutation of `x`. -/
structure IsMOAStrictSchurConvex (F : (Fin d → ℝ) → ℝ) : Prop where
  /-- Monotonicity under classical majorization. -/
  le_of_classicalMajorized : ∀ ⦃x y : Fin d → ℝ⦄, IsClassicalMajorizedBy y x → F y ≤ F x
  /-- Strict decrease whenever `y` is not a coordinate permutation of `x`. -/
  lt_of_classicalMajorized_not_perm :
    ∀ ⦃x y : Fin d → ℝ⦄, IsClassicalMajorizedBy y x →
      (∀ σ : Equiv.Perm (Fin d), y ≠ x ∘ σ) → F y < F x

/-- Every classically (MOA) strictly Schur-convex function is symmetric. -/
theorem IsMOAStrictSchurConvex.isSymmetric {F : (Fin d → ℝ) → ℝ}
    (hF : IsMOAStrictSchurConvex F) : IsSymmetric F := by
  intro σ x
  have h1 : IsClassicalMajorizedBy (x ∘ σ) x := (IsClassicalMajorizedBy.refl x).comp_perm_left σ
  have h2 : IsClassicalMajorizedBy x (x ∘ σ) := (IsClassicalMajorizedBy.refl x).comp_perm_right σ
  exact le_antisymm (hF.le_of_classicalMajorized h1) (hF.le_of_classicalMajorized h2)

/-- Every classically (MOA) strictly Schur-convex function is strictly Schur-convex in the sense
of Definition 5. -/
theorem IsMOAStrictSchurConvex.isStrictSchurConvex {F : (Fin d → ℝ) → ℝ}
    (hF : IsMOAStrictSchurConvex F) : IsStrictSchurConvex F where
  le_of_majorized _ _ h := hF.le_of_classicalMajorized h.isClassicalMajorizedBy
  lt_of_majorized_ne _ _ h hne :=
    hF.lt_of_classicalMajorized_not_perm h.isClassicalMajorizedBy (h.not_perm_of_ne hne)

/-- A symmetric strictly Schur-convex function (in the sense of Definition 5) is also classically
(MOA) strictly Schur-convex. -/
theorem IsStrictSchurConvex.isMOAStrictSchurConvex {F : (Fin d → ℝ) → ℝ}
    (hF : IsStrictSchurConvex F) (hsym : IsSymmetric F) : IsMOAStrictSchurConvex F where
  le_of_classicalMajorized x y h := by
    rw [← hsym (Tuple.sortDesc y) y, ← hsym (Tuple.sortDesc x) x]
    exact hF.le_of_majorized (isClassicalMajorizedBy_iff_tTransformMajorizedBy_sortDesc.1 h)
  lt_of_classicalMajorized_not_perm x y h hperm := by
    rw [← hsym (Tuple.sortDesc y) y, ← hsym (Tuple.sortDesc x) x]
    refine hF.lt_of_majorized_ne (isClassicalMajorizedBy_iff_tTransformMajorizedBy_sortDesc.1 h) ?_
    intro heq
    apply hperm (Tuple.sortDesc x * (Tuple.sortDesc y)⁻¹)
    ext i
    have hi := congr_fun heq ((Tuple.sortDesc y)⁻¹ i)
    simpa [Equiv.Perm.coe_mul] using hi

/-- Every strictly Schur-convex function is Schur-convex. -/
theorem IsStrictSchurConvex.isSchurConvex {F : (Fin d → ℝ) → ℝ}
    (hF : IsStrictSchurConvex F) : IsSchurConvex F :=
  hF.le_of_majorized

/-- A function that strictly decreases on every single T-transform step is strictly Schur-convex. -/
theorem isStrictSchurConvex_of_step_lt {F : (Fin d → ℝ) → ℝ}
    (hstep : ∀ ⦃x y : Fin d → ℝ⦄, IsTTransformStep x y → F y < F x) :
    IsStrictSchurConvex F where
  le_of_majorized x y h := by
    induction h with
    | refl => exact le_rfl
    | tail _ hs ih => exact (hstep hs).le.trans ih
  lt_of_majorized_ne x y h hne := by
    induction h with
    | refl => exact absurd rfl hne
    | @tail z w hxz hzw ih =>
      rcases eq_or_ne z x with rfl | hzx
      · exact hstep hzw
      · exact (hstep hzw).trans (ih hzx)

/-- Under a convex function `ψ` on `s`, a T-transform between two entries in `s` does not increase
`ψ a + ψ b`. -/
theorem convexOn_pair_tTransform_le {s : Set ℝ} {ψ : ℝ → ℝ} (hψ : ConvexOn ℝ s ψ)
    {a b ε : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : b < a) (hε0 : 0 ≤ ε) (hεlt : ε ≤ a - b) :
    ψ (a - ε) + ψ (b + ε) ≤ ψ a + ψ b := by
  have hpos : 0 < a - b := sub_pos.2 hab
  set t := ε / (a - b)
  have ht0 : 0 ≤ t := div_nonneg hε0 hpos.le
  have ht1 : t ≤ 1 := div_le_one_of_le₀ hεlt hpos.le
  have h1t : 0 ≤ 1 - t := sub_nonneg.2 ht1
  have hsum : (1 - t) + t = 1 := by ring
  have hsum' : t + (1 - t) = 1 := by ring
  have ha' : (1 - t) • a + t • b = a - ε := by
    simp only [smul_eq_mul, t]; field_simp; ring
  have hb' : t • a + (1 - t) • b = b + ε := by
    simp only [smul_eq_mul, t]; field_simp; ring
  have h1 := hψ.2 ha hb h1t ht0 hsum
  have h2 := hψ.2 ha hb ht0 h1t hsum'
  rw [ha'] at h1
  rw [hb'] at h2
  simp only [smul_eq_mul] at h1 h2
  linarith

/-- Under a strictly convex function `ψ` on `s`, a strict T-transform between two entries in `s`
strictly decreases `ψ a + ψ b`. -/
theorem strictConvexOn_pair_tTransform_lt {s : Set ℝ} {ψ : ℝ → ℝ} (hψ : StrictConvexOn ℝ s ψ)
    {a b ε : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : b < a) (hε0 : 0 < ε) (hεlt : ε < a - b) :
    ψ (a - ε) + ψ (b + ε) < ψ a + ψ b := by
  have hpos : 0 < a - b := sub_pos.2 hab
  set t := ε / (a - b)
  have ht0 : 0 < t := div_pos hε0 hpos
  have ht1 : t < 1 := (div_lt_one hpos).2 hεlt
  have h1t : 0 < 1 - t := sub_pos.2 ht1
  have hsum : (1 - t) + t = 1 := by ring
  have hsum' : t + (1 - t) = 1 := by ring
  have ha' : (1 - t) • a + t • b = a - ε := by
    simp only [smul_eq_mul, t]; field_simp; ring
  have hb' : t • a + (1 - t) • b = b + ε := by
    simp only [smul_eq_mul, t]; field_simp; ring
  have h1 := hψ.2 ha hb hab.ne' h1t ht0 hsum
  have h2 := hψ.2 ha hb hab.ne' ht0 h1t hsum'
  rw [ha'] at h1
  rw [hb'] at h2
  simp only [smul_eq_mul] at h1 h2
  linarith

/-- Under a strictly concave function `ψ` on `s`, a strict T-transform between two entries in `s`
strictly increases `ψ a + ψ b`. -/
theorem strictConcaveOn_pair_tTransform_gt {s : Set ℝ} {ψ : ℝ → ℝ} (hψ : StrictConcaveOn ℝ s ψ)
    {a b ε : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : b < a) (hε0 : 0 < ε) (hεlt : ε < a - b) :
    ψ a + ψ b < ψ (a - ε) + ψ (b + ε) := by
  have h := strictConvexOn_pair_tTransform_lt hψ.neg ha hb hab hε0 hεlt
  simp only [Pi.neg_apply] at h
  linarith

/-- A separable sum `x ↦ ∑ i, ψ (x i)` with `ψ` strictly convex on `ℝ` strictly decreases under
every T-transform step. -/
theorem strictConvexOn_sum_lt_of_isTTransformStep {ψ : ℝ → ℝ} (hψ : StrictConvexOn ℝ Set.univ ψ)
    {x y : Fin d → ℝ} (h : IsTTransformStep x y) :
    ∑ i, ψ (y i) < ∑ i, ψ (x i) := by
  obtain ⟨i, j, ε, hlt, hε0, hεlt, rfl⟩ := h
  have hij : i ≠ j := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
  have hdiff := sum_tTransform_sub_sum ψ x hij ε
  have hpair := strictConvexOn_pair_tTransform_lt hψ (Set.mem_univ _) (Set.mem_univ _) hlt hε0 hεlt
  linarith

/-- Every separable sum `x ↦ ∑ i, ψ (x i)` is symmetric. -/
theorem isSymmetric_sum (ψ : ℝ → ℝ) : IsSymmetric (fun x : Fin d → ℝ ↦ ∑ i, ψ (x i)) :=
  fun σ x ↦ Equiv.sum_comp σ fun i ↦ ψ (x i)

/-- A separable sum of a strictly convex function is strictly Schur-convex. -/
theorem isStrictSchurConvex_sum_of_strictConvexOn {ψ : ℝ → ℝ} (hψ : StrictConvexOn ℝ Set.univ ψ) :
    IsStrictSchurConvex (fun x : Fin d → ℝ ↦ ∑ i, ψ (x i)) :=
  isStrictSchurConvex_of_step_lt fun _ _ h ↦ strictConvexOn_sum_lt_of_isTTransformStep hψ h

/-- A separable sum of a strictly convex function is classically (MOA) strictly Schur-convex. -/
theorem isMOAStrictSchurConvex_sum_of_strictConvexOn {ψ : ℝ → ℝ}
    (hψ : StrictConvexOn ℝ Set.univ ψ) :
    IsMOAStrictSchurConvex (fun x : Fin d → ℝ ↦ ∑ i, ψ (x i)) :=
  (isStrictSchurConvex_sum_of_strictConvexOn hψ).isMOAStrictSchurConvex (isSymmetric_sum ψ)

/-- Sum of squares `∑ i, p i ^ 2` of a profile. -/
def profileSumSq (p : Fin d → ℝ) : ℝ :=
  ∑ i, p i ^ 2

/-- Arithmetic mean `(1 / d) ∑ i, p i` of a profile. -/
noncomputable def profileMean (p : Fin d → ℝ) : ℝ :=
  (∑ i, p i) / (d : ℝ)

/-- Profile variance `(1 / d) ∑ i, (p i - mean p) ^ 2`. -/
noncomputable def profileVariance (p : Fin d → ℝ) : ℝ :=
  (∑ i, (p i - profileMean p) ^ 2) / (d : ℝ)

/-- Formula for `profileSumSq` as a finite sum. -/
theorem profileSumSq_eq_sum (p : Fin d → ℝ) : profileSumSq p = ∑ i, p i ^ 2 := by
  rw [profileSumSq]

/-- Formula for `profileMean` as sum divided by dimension. -/
theorem profileMean_eq_sum_div (p : Fin d → ℝ) : profileMean p = (∑ i, p i) / (d : ℝ) := by
  rw [profileMean]

/-- Formula for `profileVariance` as mean squared deviation from `profileMean`. -/
theorem profileVariance_eq_sum_div (p : Fin d → ℝ) :
    profileVariance p = (∑ i, (p i - profileMean p) ^ 2) / (d : ℝ) := by
  rw [profileVariance]

/-- Variance equals mean square minus square of the mean for `0 < d`. -/
theorem profileVariance_eq_sub_sq_mean (hd : 0 < d) (p : Fin d → ℝ) :
    profileVariance p = profileSumSq p / (d : ℝ) - profileMean p ^ 2 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hd.ne'
  unfold profileVariance profileSumSq profileMean
  have hexp : ∑ i : Fin d, (p i - (∑ j, p j) / (d : ℝ)) ^ 2 =
      ∑ i : Fin d, p i ^ 2 - (∑ j, p j) ^ 2 / (d : ℝ) := by
    have h1 : ∀ i : Fin d, (p i - (∑ j, p j) / (d : ℝ)) ^ 2 =
        p i ^ 2 - 2 * ((∑ j, p j) / (d : ℝ)) * p i + ((∑ j, p j) / (d : ℝ)) ^ 2 := fun i ↦ by ring
    simp_rw [h1, sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_fin, nsmul_eq_mul]
    field_simp
    ring
  rw [hexp]
  field_simp

/-- The sum of squares `profileSumSq` is strictly Schur-convex. -/
theorem isStrictSchurConvex_profileSumSq : IsStrictSchurConvex (profileSumSq (d := d)) :=
  isStrictSchurConvex_of_step_lt fun _ _ h ↦ h.sum_sq_lt

/-- The sum of squares `profileSumSq` is classically (MOA) strictly Schur-convex. -/
theorem isMOAStrictSchurConvex_profileSumSq : IsMOAStrictSchurConvex (profileSumSq (d := d)) :=
  isStrictSchurConvex_profileSumSq.isMOAStrictSchurConvex (isSymmetric_sum (· ^ 2))

end SchurConvex

/-! ### Entropy functionals on positive profiles (Remark 1) -/

section Entropy

variable {d : ℕ}

/-- Normalized profile `p / (∑ j, p j)` (Remark 1). -/
noncomputable def normalizedProfile (p : Fin d → ℝ) : Fin d → ℝ :=
  fun i ↦ p i / ∑ j, p j

/-- Coordinate evaluation of `normalizedProfile`. -/
theorem normalizedProfile_apply (p : Fin d → ℝ) (i : Fin d) :
    normalizedProfile p i = p i / ∑ j, p j := by
  rw [normalizedProfile]

/-- Scaling a strict T-transform by its conserved nonzero sum yields a strict T-transform on the
normalized profile (handling both positive and negative conserved sums). -/
theorem IsTTransformStep.map_normalizedProfile {p p' : Fin d → ℝ} (h : IsTTransformStep p p')
    (hsum : ∑ j, p j ≠ 0) :
    IsTTransformStep (normalizedProfile p) (normalizedProfile p') := by
  set S := ∑ j, p j
  have hsum' : ∑ j, p' j = S := h.sum_eq
  obtain ⟨i, j, ε, hlt, hε0, hεlt, rfl⟩ := h
  have hij : i ≠ j := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
  rcases lt_or_gt_of_ne hsum with hSneg | hSpos
  · refine ⟨j, i, ε / (-S), ?_, div_pos hε0 (neg_pos.2 hSneg), ?_, ?_⟩
    · simp only [normalizedProfile, div_eq_mul_inv]
      exact mul_lt_mul_of_neg_right hlt (inv_lt_zero.2 hSneg)
    · simp only [normalizedProfile]
      have : p j / S - p i / S = (p i - p j) / (-S) := by field_simp; ring
      rw [this]
      exact div_lt_div_of_pos_right hεlt (neg_pos.2 hSneg)
    · ext k
      rcases eq_or_ne k i with rfl | hki
      · rw [tTransform_apply_right _ hij.symm]
        simp only [normalizedProfile, hsum', tTransform_apply_left p hij]
        change (p k - ε) / S = p k / S + ε / -S
        field_simp; ring
      rcases eq_or_ne k j with rfl | hkj
      · rw [tTransform_apply_left _ hij.symm]
        simp only [normalizedProfile, hsum', tTransform_apply_right p hij]
        change (p k + ε) / S = p k / S - ε / -S
        field_simp; ring
      · rw [tTransform_apply_of_ne _ hkj hki]
        simp only [normalizedProfile, hsum', tTransform_apply_of_ne p hki hkj]
        rfl
  · refine ⟨i, j, ε / S, ?_, div_pos hε0 hSpos, ?_, ?_⟩
    · simp only [normalizedProfile]
      exact div_lt_div_of_pos_right hlt hSpos
    · simp only [normalizedProfile, ← sub_div]
      exact div_lt_div_of_pos_right hεlt hSpos
    · ext k
      rcases eq_or_ne k i with rfl | hki
      · rw [tTransform_apply_left _ hij]
        simp only [normalizedProfile, hsum', tTransform_apply_left p hij]
        change (p k - ε) / S = p k / S - ε / S
        field_simp
      rcases eq_or_ne k j with rfl | hkj
      · rw [tTransform_apply_right _ hij]
        simp only [normalizedProfile, hsum', tTransform_apply_right p hij]
        change (p k + ε) / S = p k / S + ε / S
        field_simp
      · rw [tTransform_apply_of_ne _ hki hkj]
        simp only [normalizedProfile, hsum', tTransform_apply_of_ne p hki hkj]
        rfl

/-- Shannon entropy `H(q) = -∑ i, q i * log (q i)` (Remark 1). -/
noncomputable def shannonEntropy (q : Fin d → ℝ) : ℝ :=
  ∑ i, Real.negMulLog (q i)

/-- Explicit sum formula for `shannonEntropy`: `H(q) = -∑ i, q i * log (q i)`. -/
theorem shannonEntropy_eq_sum (q : Fin d → ℝ) :
    shannonEntropy q = -∑ i, q i * Real.log (q i) := by
  rw [shannonEntropy, ← Finset.sum_neg_distrib]
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Real.negMulLog_def]
  dsimp only
  ring

/-- Rényi entropy of order `α`: `H_α(q) = (1 - α)⁻¹ * log (∑ i, q i ^ α)` (Remark 1). -/
noncomputable def renyiEntropy (α : ℝ) (q : Fin d → ℝ) : ℝ :=
  (1 - α)⁻¹ * Real.log (∑ i, q i ^ α)

/-- Explicit formula for `renyiEntropy`. -/
theorem renyiEntropy_eq (α : ℝ) (q : Fin d → ℝ) :
    renyiEntropy α q = (1 - α)⁻¹ * Real.log (∑ i, q i ^ α) := by
  rw [renyiEntropy]

/-- Rényi min-entropy `H_∞(q) = -log (max_i q i)` for nonempty dimension `d` (Remark 1). -/
noncomputable def minEntropy [NeZero d] (q : Fin d → ℝ) : ℝ :=
  -Real.log (univ.sup' univ_nonempty q)

/-- Explicit formula for `minEntropy`. -/
theorem minEntropy_eq [NeZero d] (q : Fin d → ℝ) :
    minEntropy q = -Real.log (univ.sup' univ_nonempty q) := by
  rw [minEntropy]

/-- **Remark 1 (Shannon entropy)**: every strict T-transform on a positive vector strictly
increases Shannon entropy. -/
theorem shannonEntropy_lt_of_isTTransformStep {q q' : Fin d → ℝ}
    (hq : ∀ i, 0 < q i) (h : IsTTransformStep q q') :
    shannonEntropy q < shannonEntropy q' := by
  obtain ⟨i, j, ε, hlt, hε0, hεlt, rfl⟩ := h
  have hij : i ≠ j := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
  have hdiff := sum_tTransform_sub_sum Real.negMulLog q hij ε
  have hpair := strictConcaveOn_pair_tTransform_gt Real.strictConcaveOn_negMulLog
    (Set.mem_Ici.2 (hq i).le) (Set.mem_Ici.2 (hq j).le) hlt hε0 hεlt
  unfold shannonEntropy
  linarith

/-- **Remark 1 (Rényi entropy of positive finite order `α ≠ 1`)**: every strict T-transform on a
positive vector strictly increases Rényi entropy `H_α`. -/
theorem renyiEntropy_lt_of_isTTransformStep {α : ℝ} (hα0 : 0 < α) (hα1 : α ≠ 1)
    {q q' : Fin d → ℝ} (hq : ∀ i, 0 < q i) (h : IsTTransformStep q q') :
    renyiEntropy α q < renyiEntropy α q' := by
  have hq' : ∀ k, 0 < q' k := h.pos hq
  obtain ⟨i, j, ε, hlt, hε0, hεlt, rfl⟩ := h
  have hij : i ≠ j := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
  have hsum_pos : 0 < ∑ k, q k ^ α :=
    sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (hq k) α) ⟨i, mem_univ i⟩
  have hsum'_pos : 0 < ∑ k, tTransform q i j ε k ^ α :=
    sum_pos (fun k _ ↦ Real.rpow_pos_of_pos (hq' k) α) ⟨i, mem_univ i⟩
  have hdiff := sum_tTransform_sub_sum (fun t : ℝ ↦ t ^ α) q hij ε
  unfold renyiEntropy
  rcases lt_or_gt_of_ne hα1 with hlt1 | hgt1
  · have hpair := strictConcaveOn_pair_tTransform_gt (Real.strictConcaveOn_rpow hα0 hlt1)
      (Set.mem_Ici.2 (hq i).le) (Set.mem_Ici.2 (hq j).le) hlt hε0 hεlt
    have hlog : Real.log (∑ k, q k ^ α) < Real.log (∑ k, tTransform q i j ε k ^ α) :=
      Real.log_lt_log hsum_pos (by linarith)
    exact mul_lt_mul_of_pos_left hlog (inv_pos.2 (sub_pos.2 hlt1))
  · have hpair := strictConvexOn_pair_tTransform_lt (strictConvexOn_rpow hgt1)
      (Set.mem_Ici.2 (hq i).le) (Set.mem_Ici.2 (hq j).le) hlt hε0 hεlt
    have hlog : Real.log (∑ k, tTransform q i j ε k ^ α) < Real.log (∑ k, q k ^ α) :=
      Real.log_lt_log hsum'_pos (by linarith)
    exact mul_lt_mul_of_neg_left hlog (inv_lt_zero.2 (sub_neg.2 hgt1))

/-- **Remark 1 (Weak Schur-concavity of min-entropy)**: every T-transform on a positive vector
does not decrease Rényi min-entropy `H_∞`. -/
theorem minEntropy_le_of_isTTransformStep [NeZero d] {q q' : Fin d → ℝ}
    (hq : ∀ i, 0 < q i) (h : IsTTransformStep q q') :
    minEntropy q ≤ minEntropy q' := by
  have hq' : ∀ k, 0 < q' k := h.pos hq
  obtain ⟨i, j, ε, hlt, hε0, hεlt, rfl⟩ := h
  have hij : i ≠ j := fun heq ↦ lt_irrefl _ (heq ▸ hlt)
  have hsup_le : univ.sup' univ_nonempty (tTransform q i j ε) ≤ univ.sup' univ_nonempty q := by
    refine sup'_le _ _ fun k _ ↦ ?_
    rcases eq_or_ne k i with rfl | hki
    · rw [tTransform_apply_left q hij]
      exact le_trans (by linarith) (le_sup' q (mem_univ k))
    rcases eq_or_ne k j with rfl | hkj
    · rw [tTransform_apply_right q hij]
      exact le_trans (by linarith) (le_sup' q (mem_univ i))
    · rw [tTransform_apply_of_ne q hki hkj]
      exact le_sup' q (mem_univ k)
  have hsup'_pos : 0 < univ.sup' univ_nonempty (tTransform q i j ε) :=
    lt_of_lt_of_le (hq' i) (le_sup' _ (mem_univ i))
  unfold minEntropy
  exact neg_le_neg (Real.log_le_log hsup'_pos hsup_le)

/-- **Remark 1 (Non-strictness of min-entropy)**: in dimension `3`, there is a positive
probability vector and a strict T-transform leaving `minEntropy` unchanged. -/
theorem exists_isTTransformStep_minEntropy_eq_fin3 :
    ∃ (q q' : Fin 3 → ℝ), (∀ i, 0 < q i) ∧ ∑ i, q i = 1 ∧
      IsTTransformStep q q' ∧ minEntropy q' = minEntropy q := by
  let q : Fin 3 → ℝ := ![3 / 5, 3 / 10, 1 / 10]
  let q' : Fin 3 → ℝ := tTransform q 1 2 (1 / 20)
  have hq : ∀ i, 0 < q i := by intro i; fin_cases i <;> norm_num [q]
  have hsum : ∑ i, q i = 1 := by simp [Fin.sum_univ_three, q]; norm_num
  have hstep : IsTTransformStep q q' :=
    ⟨1, 2, 1 / 20, by norm_num [q], by norm_num, by norm_num [q], rfl⟩
  have hq'0 : q' 0 = 3 / 5 := by
    dsimp only [q']
    rw [tTransform_apply_of_ne q (by decide) (by decide)]
    norm_num [q]
  have hq'1 : q' 1 = 1 / 4 := by
    dsimp only [q']
    rw [tTransform_apply_left q (by decide)]
    norm_num [q]
  have hq'2 : q' 2 = 3 / 20 := by
    dsimp only [q']
    rw [tTransform_apply_right q (by decide)]
    norm_num [q]
  have hsupq : univ.sup' univ_nonempty q = 3 / 5 := by
    refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i <;> norm_num [q]
    · exact le_trans (by norm_num [q]) (le_sup' q (mem_univ (0 : Fin 3)))
  have hsupq' : univ.sup' univ_nonempty q' = 3 / 5 := by
    refine le_antisymm (sup'_le _ _ fun i _ ↦ ?_) ?_
    · fin_cases i
      · exact le_of_eq hq'0
      · change q' 1 ≤ 3 / 5; linarith
      · change q' 2 ≤ 3 / 5; linarith
    · exact le_trans (le_of_eq hq'0.symm) (le_sup' q' (mem_univ (0 : Fin 3)))
  exact ⟨q, q', hq, hsum, hstep, by simp [minEntropy, hsupq, hsupq']⟩

end Entropy

/-! ### Top-`K` partial sum `Schur-K` (Appendix B, C.1) -/

section SchurTopK

variable {d : ℕ}

/-- The top-`K` partial sum `φ(p) = ∑_{i=1}^K p_{[i]}` of the decreasing rearrangement of `p`
(Appendix B, C.1). -/
noncomputable def schurTopK (K : ℕ) (p : Fin d → ℝ) : ℝ :=
  TauCeti.prefixSum K (p ∘ Tuple.sortDesc p)

/-- Explicit prefix-sum formula for `schurTopK`. -/
theorem schurTopK_eq_prefixSum (K : ℕ) (p : Fin d → ℝ) :
    schurTopK K p = TauCeti.prefixSum K (p ∘ Tuple.sortDesc p) := by
  rw [schurTopK]

/-- `schurTopK K` is symmetric under coordinate permutations. -/
theorem schurTopK_isSymmetric (K : ℕ) : IsSymmetric (schurTopK (d := d) K) := by
  intro σ p
  have h1 : IsClassicalMajorizedBy (p ∘ σ) p := (IsClassicalMajorizedBy.refl p).comp_perm_left σ
  have h2 : IsClassicalMajorizedBy p (p ∘ σ) := (IsClassicalMajorizedBy.refl p).comp_perm_right σ
  have hr1 := (TauCeti.mem_convexHull_range_comp_perm_iff (Tuple.antitone_sortDesc p)).1
    (h1.comp_perm_right (Tuple.sortDesc p))
  have hr2 := (TauCeti.mem_convexHull_range_comp_perm_iff (Tuple.antitone_sortDesc (p ∘ σ))).1
    (h2.comp_perm_right (Tuple.sortDesc (p ∘ σ)))
  exact le_antisymm (hr1.1 K) (hr2.1 K)

/-- `schurTopK K` is (weakly) Schur-convex. -/
theorem schurTopK_isSchurConvex (K : ℕ) : IsSchurConvex (schurTopK (d := d) K) := by
  intro x y h
  have hcl : IsClassicalMajorizedBy y (x ∘ Tuple.sortDesc x) :=
    h.isClassicalMajorizedBy.comp_perm_right (Tuple.sortDesc x)
  exact ((TauCeti.mem_convexHull_range_comp_perm_iff (Tuple.antitone_sortDesc x)).1 hcl).1 K

/-- On an antitone tuple `p`, `schurTopK K p` equals `TauCeti.prefixSum K p`. -/
theorem schurTopK_eq_prefixSum_of_antitone (K : ℕ) {p : Fin d → ℝ} (hp : Antitone p) :
    schurTopK K p = TauCeti.prefixSum K p := by
  have h1 := ((TauCeti.mem_convexHull_range_comp_perm_iff hp).1 (IsClassicalMajorizedBy.refl p)).1 K
  have h2 := ((TauCeti.mem_convexHull_range_comp_perm_iff_of_antitone
    (Tuple.antitone_sortDesc p) hp).1 ((IsClassicalMajorizedBy.refl p).comp_perm_right
      (Tuple.sortDesc p))).1 K
  exact le_antisymm h1 h2

/-- **Appendix B (C.1)**: for `3 ≤ d` and any `K : ℕ`, `schurTopK K` is not strictly
Schur-convex: there is a strict adjacent T-transform leaving `schurTopK K` unchanged. -/
theorem exists_adj_tTransform_schurTopK_eq (K : ℕ) (hd : 3 ≤ d) :
    ∃ (p : Fin d → ℝ) (i j : Fin d) (ε : ℝ),
      (j : ℕ) = i + 1 ∧ p j < p i ∧ 0 < ε ∧ ε < p i - p j ∧
      schurTopK K (tTransform p i j ε) = schurTopK K p := by
  -- Strictly decreasing profile `p m = -(m : ℝ)` has unit adjacent gaps.
  let p : Fin d → ℝ := fun m ↦ -(m.val : ℝ)
  have hp_anti : Antitone p := by
    intro a b hab
    simp only [p, neg_le_neg_iff, Nat.cast_le]
    exact hab
  by_cases hK2 : 2 ≤ K
  · -- Redistribute inside the top-`K` block at coordinates `(0, 1)` with `ε = 1/4`.
    let i : Fin d := ⟨0, by omega⟩
    let j : Fin d := ⟨1, by omega⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    let q := tTransform p i j (1 / 4)
    have hq_anti : Antitone q := by
      intro a b hab
      dsimp only [q]
      have hab' : a.val ≤ b.val := hab
      rcases eq_or_ne a i with rfl | hai
      · rcases eq_or_ne b i with rfl | hbi
        · exact le_rfl
        rcases eq_or_ne b j with rfl | hbj
        · rw [tTransform_apply_left p hij, tTransform_apply_right p hij]
          simp [p, i, j]; norm_num
        · rw [tTransform_apply_left p hij, tTransform_apply_of_ne p hbi hbj]
          have hb2 : 2 ≤ b.val := by
            have : b.val ≠ 0 := fun h ↦ hbi (Fin.ext h)
            have : b.val ≠ 1 := fun h ↦ hbj (Fin.ext h)
            omega
          simp only [p, i, Nat.cast_zero]
          have : (2 : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hb2
          linarith
      · rcases eq_or_ne a j with rfl | haj
        · rcases eq_or_ne b j with rfl | hbj
          · exact le_rfl
          have hbi : b ≠ i := by
            intro h; subst h; simp [i, j] at hab'
          rw [tTransform_apply_right p hij, tTransform_apply_of_ne p hbi hbj]
          have hb2 : 2 ≤ b.val := by
            have : b.val ≠ 1 := fun h ↦ hbj (Fin.ext h)
            simp only [j] at hab'; omega
          simp only [p, j, Nat.cast_one]
          have : (2 : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hb2
          linarith
        · have hbi : b ≠ i := by
            intro h; subst h; exact hai (Fin.ext (by simp [i] at hab' ⊢; omega))
          have hbj : b ≠ j := by
            intro h; subst h
            have ha0 : a.val ≠ 0 := fun h0 ↦ hai (Fin.ext h0)
            have ha1 : a.val ≠ 1 := fun h1 ↦ haj (Fin.ext h1)
            simp only [j] at hab'; omega
          rw [tTransform_apply_of_ne p hai haj, tTransform_apply_of_ne p hbi hbj]
          exact hp_anti hab
    refine ⟨p, i, j, 1 / 4, by simp [i, j], by simp [p, i, j], by norm_num,
      by simp [p, i, j]; norm_num, ?_⟩
    rw [schurTopK_eq_prefixSum_of_antitone K hq_anti, schurTopK_eq_prefixSum_of_antitone K hp_anti,
      show q = TauCeti.robinHood p i j (1 / 4) from rfl, TauCeti.prefixSum_robinHood]
    have hiK : (i : ℕ) < K := by simp [i]; omega
    have hjK : (j : ℕ) < K := by simp [j]; omega
    simp [hiK, hjK]
  · -- Here `K ≤ 1` and `d ≥ 3`, so redistribute inside the bottom block `(1, 2)` with `ε = 1/4`.
    let i : Fin d := ⟨1, by omega⟩
    let j : Fin d := ⟨2, by omega⟩
    have hij : i ≠ j := by simp [i, j, Fin.ext_iff]
    let q := tTransform p i j (1 / 4)
    have hq_anti : Antitone q := by
      intro a b hab
      dsimp only [q]
      have hab' : a.val ≤ b.val := hab
      rcases eq_or_ne a i with rfl | hai
      · rcases eq_or_ne b i with rfl | hbi
        · exact le_rfl
        rcases eq_or_ne b j with rfl | hbj
        · rw [tTransform_apply_left p hij, tTransform_apply_right p hij]
          simp [p, i, j]; norm_num
        · rw [tTransform_apply_left p hij, tTransform_apply_of_ne p hbi hbj]
          have hb3 : 3 ≤ b.val := by
            have : b.val ≠ 1 := fun h ↦ hbi (Fin.ext h)
            have : b.val ≠ 2 := fun h ↦ hbj (Fin.ext h)
            simp only [i] at hab'; omega
          simp only [p, i, Nat.cast_one]
          have : (3 : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hb3
          linarith
      · rcases eq_or_ne a j with rfl | haj
        · rcases eq_or_ne b j with rfl | hbj
          · exact le_rfl
          have hbi : b ≠ i := by intro h; subst h; simp [i, j] at hab'
          rw [tTransform_apply_right p hij, tTransform_apply_of_ne p hbi hbj]
          have hb3 : 3 ≤ b.val := by
            have : b.val ≠ 2 := fun h ↦ hbj (Fin.ext h)
            simp only [j] at hab'; omega
          simp only [p, j, Nat.cast_ofNat]
          have : (3 : ℝ) ≤ (b.val : ℝ) := by exact_mod_cast hb3
          linarith
        · rcases eq_or_ne b i with rfl | hbi
          · rw [tTransform_apply_of_ne p hai haj, tTransform_apply_left p hij]
            have ha0 : a.val = 0 := by
              have : a.val ≠ 1 := fun h ↦ hai (Fin.ext h)
              simp only [i] at hab'; omega
            simp only [p, ha0, Nat.cast_zero, neg_zero, i, Nat.cast_one]
            norm_num
          rcases eq_or_ne b j with rfl | hbj
          · rw [tTransform_apply_of_ne p hai haj, tTransform_apply_right p hij]
            have ha0 : a.val = 0 := by
              have : a.val ≠ 1 := fun h ↦ hai (Fin.ext h)
              have : a.val ≠ 2 := fun h ↦ haj (Fin.ext h)
              simp only [j] at hab'; omega
            simp only [p, ha0, Nat.cast_zero, neg_zero, j, Nat.cast_ofNat]
            norm_num
          · rw [tTransform_apply_of_ne p hai haj, tTransform_apply_of_ne p hbi hbj]
            exact hp_anti hab
    refine ⟨p, i, j, 1 / 4, by simp [i, j], by simp [p, i, j], by norm_num,
      by simp [p, i, j]; norm_num, ?_⟩
    rw [schurTopK_eq_prefixSum_of_antitone K hq_anti, schurTopK_eq_prefixSum_of_antitone K hp_anti,
      show q = TauCeti.robinHood p i j (1 / 4) from rfl, TauCeti.prefixSum_robinHood]
    have hiK : ¬ ((i : ℕ) < K) := by simp [i]; omega
    have hjK : ¬ ((j : ℕ) < K) := by simp [j]; omega
    simp [hiK, hjK]

/-- **Appendix B (C.1)**: `schurTopK K` is not strictly Schur-convex for `3 ≤ d`. -/
theorem schurTopK_not_isStrictSchurConvex (K : ℕ) (hd : 3 ≤ d) :
    ¬ IsStrictSchurConvex (schurTopK (d := d) K) := by
  intro hstrict
  obtain ⟨p, i, j, ε, -, hlt, hε0, hεlt, heq⟩ := exists_adj_tTransform_schurTopK_eq K hd
  have hstep : IsTTransformStep p (tTransform p i j ε) := ⟨i, j, ε, hlt, hε0, hεlt, rfl⟩
  have hlt' := hstrict.lt_of_majorized_ne hstep.tTransformMajorizedBy hstep.ne
  linarith

end SchurTopK

end Papers.arxiv_2604_27801
