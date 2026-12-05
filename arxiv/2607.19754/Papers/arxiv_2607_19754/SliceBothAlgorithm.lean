module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Grittin Nuntasombat, Nattawut Phetmak,
   Jittat Fakcharoenphol, "Robust Bichromatic Classification in 3D Using Planes and Slices",
   arXiv:2607.19754, https://arxiv.org/abs/2607.19754, DOI:
   https://doi.org/10.1109/ECTI-CON64996.2025.11100624. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2607_19754.Defs
public import Papers.arxiv_2607_19754.PlaneTightening
public import Papers.arxiv_2607_19754.OptimalClassifiers
public import Papers.arxiv_2607_19754.PencilBasis

/-!
# `O(n⁵)` Slice Classification for Both Outliers (Section 5.3) and Repaired Blue Outliers

This module implements the `O(n⁵)` Real-RAM algorithm for optimal slice classification in `ℝ³`
for any outlier mode (`OutlierMode.both` for Section 5.3, Theorem 5.3; `OutlierMode.blue` for
the repaired Section 5.2 algorithm; and `OutlierMode.red`).

## Main definitions

- `evalSliceT`: `O(n)` step-counted outlier evaluator for a `SliceClassifier`.
- `sliceCandsT`: `O(n⁴)` enumeration of canonical slice candidates (collinear thin slice,
  `(3, 1)`/`(1, 3)`/non-collinear thin slices, and `(2, 2)` slices).
- `solveSliceGeneralT`: `O(n⁵)` step-counted optimal slice solver for any `OutlierMode`.

## Main results

- `theorem_5_3_slice_both`: optimality and `O(n⁵)` Real-RAM complexity for slice classification
  minimizing total outliers `k = k_R + k_B` (Theorem 5.3, `main.tex:947-949`).
- `slice_blue_repaired_O_n5`: repaired `O(n⁵)` optimal slice algorithm for blue outliers
  (`OutlierMode.blue`), complementing the Section 5.2 refutations.
-/

namespace Papers.arxiv_2607_19754

open Cslib.Algorithms.Lean

/-! ## Vector Identity and Canonical Slice Reconstruction -/

private theorem cross3_cross3_eq (w u v : Point3) :
    cross3 w (cross3 u v) = (inner ℝ w v) • u - (inner ℝ w u) • v := by
  apply point3_ext <;>
    simp only [cross3_zero, cross3_one, cross3_two, inner_point3, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul] <;> ring

private theorem cross3_eq_zero_of_ortho_two {w u v : Point3}
    (hu : inner ℝ w u = 0) (hv : inner ℝ w v = 0) :
    cross3 w (cross3 u v) = 0 := by
  rw [cross3_cross3_eq, hu, hv, zero_smul, zero_smul, sub_self]

/-- Construct the closed slice with normal `n` whose boundary planes pass through `p` and `q`. -/
private noncomputable def sliceFromNormalAndPts (n : Point3) (hn : n ≠ 0) (p q : Point3) :
    SliceClassifier :=
  ⟨n, min (inner ℝ n p) (inner ℝ n q), max (inner ℝ n p) (inner ℝ n q), min_le_max, hn⟩

private theorem sliceFromNormalAndPts_region_eq {s : SliceClassifier} {n : Point3} (hn : n ≠ 0)
    {p q : Point3} (hcr : cross3 s.normal n = 0)
    (hp : p ∈ s.lowerPlane.planeSet) (hq : q ∈ s.upperPlane.planeSet) :
    (sliceFromNormalAndPts n hn p q).region = s.region := by
  have hp_eq : inner ℝ s.normal p = s.lo := SliceClassifier.mem_lowerPlane_planeSet.mp hp
  have hq_eq : inner ℝ s.normal q = s.hi := SliceClassifier.mem_upperPlane_planeSet.mp hq
  rw [cross3_eq_zero_iff] at hcr
  rcases hcr with h0 | ⟨c, hc⟩
  · exact absurd h0 s.normal_ne_zero
  · have hc_ne : c ≠ 0 := by intro h0; rw [h0, zero_smul] at hc; exact hn hc
    have hnp : inner ℝ n p = c * s.lo := by rw [hc, real_inner_smul_left, hp_eq]
    have hnq : inner ℝ n q = c * s.hi := by rw [hc, real_inner_smul_left, hq_eq]
    ext x
    rw [SliceClassifier.mem_region, SliceClassifier.mem_region]
    simp only [sliceFromNormalAndPts, hnp, hnq]
    rw [hc, real_inner_smul_left]
    rcases lt_or_gt_of_ne hc_ne with hneg | hpos
    · have hle : c * s.hi ≤ c * s.lo := mul_le_mul_of_nonpos_left s.lo_le_hi hneg.le
      rw [min_eq_right hle, max_eq_left hle]
      constructor <;> rintro ⟨h1, h2⟩
      · exact ⟨(mul_le_mul_left_of_neg hneg).mp h2, (mul_le_mul_left_of_neg hneg).mp h1⟩
      · exact ⟨mul_le_mul_of_nonpos_left h2 hneg.le, mul_le_mul_of_nonpos_left h1 hneg.le⟩
    · have hle : c * s.lo ≤ c * s.hi := mul_le_mul_of_nonneg_left s.lo_le_hi hpos.le
      rw [min_eq_left hle, max_eq_right hle]
      constructor <;> rintro ⟨h1, h2⟩
      · exact ⟨(mul_le_mul_iff_right₀ hpos).mp h1, (mul_le_mul_iff_right₀ hpos).mp h2⟩
      · exact ⟨mul_le_mul_of_nonneg_left h1 hpos.le, mul_le_mul_of_nonneg_left h2 hpos.le⟩

private theorem sliceFromNormalAndPts_comm (n : Point3) (hn : n ≠ 0) (p q : Point3) :
    (sliceFromNormalAndPts n hn p q).region = (sliceFromNormalAndPts n hn q p).region := by
  ext x
  simp only [SliceClassifier.mem_region, sliceFromNormalAndPts, min_comm, max_comm]

/-! ## Step-Counted Slice Evaluator and Fallback -/

/-- Step-counted outlier evaluation for a `SliceClassifier` in `O(|R| + |B|)` ticks. -/
public noncomputable def evalSliceT (mode : OutlierMode) (R B : List Point3)
    (s : SliceClassifier) : TimeM ℕ (Option ℕ) := by
  classical
  exact do
    let kR ← foldlT (fun acc r ↦
      stepT 1 (if s.lo < inner ℝ s.normal r ∧ inner ℝ s.normal r < s.hi
        then acc + 1 else acc)) 0 R
    let kB ← foldlT (fun acc b ↦
      stepT 1 (if ¬ (s.lo ≤ inner ℝ s.normal b ∧ inner ℝ s.normal b ≤ s.hi)
        then acc + 1 else acc)) 0 B
    TimeM.tick 1
    match mode with
    | .red => pure (if kB = 0 then some kR else none)
    | .blue => pure (if kR = 0 then some kB else none)
    | .both => pure (some (kR + kB))

private theorem foldl_count_slice {α : Type} (p : α → Prop) [DecidablePred p]
    (xs : List α) (init : ℕ) :
    xs.foldl (fun acc x ↦ if p x then acc + 1 else acc) init =
      init + xs.countP (fun x ↦ decide (p x)) := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.countP_cons, ih]
    by_cases h : p x
    · simp [h]; omega
    · simp [h]

public theorem evalSliceT_spec (mode : OutlierMode) {R B : List Point3}
    (hR : R.Nodup) (hB : B.Nodup) (s : SliceClassifier) :
    (evalSliceT mode R B s).ret = exactRegionScore mode R.toFinset B.toFinset s.region := by
  classical
  unfold evalSliceT
  simp only [TimeM.ret_bind, ret_foldlT, ret_stepT]
  rw [foldl_count_slice, foldl_count_slice, Nat.zero_add, Nat.zero_add]
  have hkR : R.countP (fun r ↦ decide (s.lo < inner ℝ s.normal r ∧ inner ℝ s.normal r < s.hi)) =
      redOutliers R.toFinset s.region := by
    symm
    apply redOutliers_toFinset_eq_countP hR
    intro r _
    rw [decide_eq_true_eq, SliceClassifier.mem_interior_region]
  have hkB : B.countP (fun b ↦ decide (¬ (s.lo ≤ inner ℝ s.normal b ∧ inner ℝ s.normal b ≤ s.hi))) =
      blueOutliers B.toFinset s.region := by
    symm
    apply blueOutliers_toFinset_eq_countP hB
    intro b _
    rw [decide_eq_true_eq, SliceClassifier.mem_region]
  rw [hkR, hkB]
  cases mode with
  | red =>
    simp only [TimeM.ret_pure]
    split_ifs with h0
    · exact (exactRegionScore_eq_some_iff.mpr
        ⟨(isFeasibleFor_red _ _ _).mpr h0, outlierScore_red _ _ _⟩).symm
    · exact (exactRegionScore_eq_none_iff.mpr (mt (isFeasibleFor_red _ _ _).mp h0)).symm
  | blue =>
    simp only [TimeM.ret_pure]
    split_ifs with h0
    · exact (exactRegionScore_eq_some_iff.mpr
        ⟨(isFeasibleFor_blue _ _ _).mpr h0, outlierScore_blue _ _ _⟩).symm
    · exact (exactRegionScore_eq_none_iff.mpr (mt (isFeasibleFor_blue _ _ _).mp h0)).symm
  | both =>
    simp only [TimeM.ret_pure]
    exact (exactRegionScore_eq_some_iff.mpr
      ⟨(isFeasibleFor_both _ _ _).mpr trivial,
       (outlierScore_both _ _ _).trans (totalOutliers_eq_add _ _ _)⟩).symm

public theorem time_evalSliceT_le (mode : OutlierMode) (R B : List Point3) (s : SliceClassifier) :
    (evalSliceT mode R B s).time ≤ 2 * (R.length + B.length) + 3 := by
  classical
  unfold evalSliceT
  simp only [TimeM.time_bind, TimeM.time_tick]
  have h1 := time_foldlT_le (fun acc r ↦ stepT 1 (if s.lo < inner ℝ s.normal r ∧
      inner ℝ s.normal r < s.hi then acc + 1 else acc)) 1 (fun _ _ ↦ by simp [time_stepT]) 0 R
  have h2 := time_foldlT_le (fun acc b ↦ stepT 1 (if ¬ (s.lo ≤ inner ℝ s.normal b ∧
      inner ℝ s.normal b ≤ s.hi) then acc + 1 else acc)) 1 (fun _ _ ↦ by simp [time_stepT]) 0 B
  cases mode <;> simp only [TimeM.time_pure] <;> omega

/-- Always-feasible fallback slice classifier computed in `O(|R| + |B|)` ticks. -/
public noncomputable def fallbackSliceT (mode : OutlierMode) (R B : List Point3) :
    TimeM ℕ SliceClassifier := do
  let minZ ← coordMinT 2 B
  let maxZ ← coordMaxT 2 B
  let maxZR ← coordMaxT 2 R
  TimeM.tick 1
  let e3 : Point3 := mkPoint3 0 0 1
  have he3 : e3 ≠ 0 := (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inr (Or.inr one_ne_zero))
  match mode with
  | .red => pure ⟨e3, minZ, max minZ maxZ, le_max_left _ _, he3⟩
  | .blue => pure ⟨e3, maxZR + 1, maxZR + 1, le_rfl, he3⟩
  | .both => pure ⟨e3, 0, 0, le_rfl, he3⟩

public theorem fallbackSliceT_feasible (mode : OutlierMode) (R B : List Point3) :
    IsFeasibleFor mode R.toFinset B.toFinset (fallbackSliceT mode R B).ret.region := by
  unfold fallbackSliceT
  simp only [TimeM.ret_bind]
  cases mode with
  | red =>
    simp only [TimeM.ret_pure, isFeasibleFor_red, blueOutliers_eq_zero_iff]
    intro b hb
    rw [List.mem_toFinset] at hb
    rw [SliceClassifier.mem_region]
    have hz : inner ℝ (mkPoint3 0 0 1) b = b 2 := by rw [inner_point3]; simp
    simp only [hz]
    exact ⟨coordMinT_le 2 B b hb, (le_coordMaxT 2 B b hb).trans (le_max_right _ _)⟩
  | blue =>
    simp only [TimeM.ret_pure, isFeasibleFor_blue, redOutliers_eq_zero_iff]
    intro r _ hmem
    rw [SliceClassifier.mem_interior_region] at hmem
    linarith
  | both => simp

public theorem time_fallbackSliceT_le (mode : OutlierMode) (R B : List Point3) :
    (fallbackSliceT mode R B).time ≤ 4 * (R.length + B.length) + 4 := by
  unfold fallbackSliceT
  simp only [TimeM.time_bind, TimeM.time_tick]
  have h1 := time_coordMinT_le 2 B
  have h2 := time_coordMaxT_le 2 B
  have h3 := time_coordMaxT_le 2 R
  cases mode <;> simp only [TimeM.time_pure] <;> omega

/-! ## `O(n⁴)` Canonical Slice Candidate Enumeration -/

/-- Enumerate canonical slice candidates from `P = R ++ B` in `O(|P|⁴)` ticks:
1. the collinear thin slice containing `P` whenever `P` is collinear,
2. all `(3, 1)`/`(1, 3)`/thin slices spanned by 3 non-collinear points `p₁, p₂, p₃` and a 4th point
   `q`, and
3. all `(2, 2)` slices whose normal is `cross3 (p₂ - p₁) (p₄ - p₃) ≠ 0`. -/
public noncomputable def sliceCandsT (P : List Point3) : TimeM ℕ (List SliceClassifier) := by
  classical
  exact do
    let col ← collinearPlanesT P
    let c31 ← flatMapT (fun p₁ ↦
      flatMapT (fun p₂ ↦
        flatMapT (fun p₃ ↦
          flatMapT (fun q ↦
            if h : cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0 then
              stepT 1 [sliceFromNormalAndPts (cross3 (p₂ - p₁) (p₃ - p₁)) h p₁ q]
            else
              stepT 1 []) P) P) P) P
    let c22 ← flatMapT (fun p₁ ↦
      flatMapT (fun p₂ ↦
        flatMapT (fun p₃ ↦
          flatMapT (fun p₄ ↦
            if h : cross3 (p₂ - p₁) (p₄ - p₃) ≠ 0 then
              stepT 1 [sliceFromNormalAndPts (cross3 (p₂ - p₁) (p₄ - p₃)) h p₁ p₃]
            else
              stepT 1 []) P) P) P) P
    TimeM.tick 1
    pure (col.1.toThinSlice :: (c31 ++ c22))

private theorem length_flatMap_le {α β : Type} (xs : List α) (f : α → List β) (K : ℕ)
    (hK : ∀ x, (f x).length ≤ K) : (xs.flatMap f).length ≤ xs.length * K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := hK x; omega

private theorem length_flatMap_four (P : List Point3)
    (f : Point3 → Point3 → Point3 → Point3 → List SliceClassifier)
    (hf : ∀ a b c d, (f a b c d).length ≤ 1) :
    (P.flatMap (fun a ↦ P.flatMap (fun b ↦ P.flatMap (fun c ↦ P.flatMap (f a b c))))).length ≤
      P.length ^ 4 := by
  have h1 : ∀ a b c, (P.flatMap (f a b c)).length ≤ P.length := fun a b c ↦ by
    have := length_flatMap_le P (f a b c) 1 (hf a b c); omega
  have h2 : ∀ a b, (P.flatMap (fun c ↦ P.flatMap (f a b c))).length ≤ P.length * P.length :=
    fun a b ↦ length_flatMap_le P _ P.length (h1 a b)
  have h3 : ∀ a, (P.flatMap (fun b ↦ P.flatMap (fun c ↦ P.flatMap (f a b c)))).length ≤
      P.length * (P.length * P.length) :=
    fun a ↦ length_flatMap_le P _ (P.length * P.length) (h2 a)
  have h4 := length_flatMap_le P _ (P.length * (P.length * P.length)) h3
  have hpow : P.length * (P.length * (P.length * P.length)) = P.length ^ 4 := by ring
  omega

private theorem time_flatMap_four (P : List Point3)
    (f : Point3 → Point3 → Point3 → Point3 → TimeM ℕ (List SliceClassifier))
    (ht : ∀ a b c d, (f a b c d).time ≤ 1)
    (hl : ∀ a b c d, (f a b c d).ret.length ≤ 1) :
    (flatMapT (fun a ↦ flatMapT (fun b ↦ flatMapT (fun c ↦ flatMapT (f a b c) P) P) P) P).time ≤
      6 * P.length ^ 4 + 4 * P.length ^ 3 + 4 * P.length ^ 2 + 4 * P.length + 1 := by
  let n := P.length
  have h1_len : ∀ a b c, (flatMapT (f a b c) P).ret.length ≤ n := fun a b c ↦ by
    rw [ret_flatMapT]; exact (length_flatMap_le P _ 1 (hl a b c)).trans (by simp [n])
  have h1_time : ∀ a b c, (flatMapT (f a b c) P).time ≤ 3 * n + 1 := fun a b c ↦ by
    have := time_flatMapT_le (f a b c) 1 1 (ht a b c) (hl a b c) P
    change _ ≤ n * (1 + 1 + 1) + 1 at this; omega
  have h2_len : ∀ a b, (flatMapT (fun c ↦ flatMapT (f a b c) P) P).ret.length ≤ n * n :=
    fun a b ↦ by rw [ret_flatMapT]; exact length_flatMap_le P _ n (h1_len a b)
  have h2_time : ∀ a b, (flatMapT (fun c ↦ flatMapT (f a b c) P) P).time ≤
      4 * n ^ 2 + 2 * n + 1 := fun a b ↦ by
    have := time_flatMapT_le (fun c ↦ flatMapT (f a b c) P) (3 * n + 1) n (h1_time a b)
      (h1_len a b) P
    have hmul : n * (3 * n + 1 + n + 1) + 1 = 4 * n ^ 2 + 2 * n + 1 := by ring
    change _ ≤ n * (3 * n + 1 + n + 1) + 1 at this; omega
  have h3_len : ∀ a, (flatMapT (fun b ↦ flatMapT (fun c ↦ flatMapT (f a b c) P) P) P).ret.length ≤
      n * (n * n) := fun a ↦ by
    rw [ret_flatMapT]; exact length_flatMap_le P _ (n * n) (h2_len a)
  have h3_time : ∀ a, (flatMapT (fun b ↦ flatMapT (fun c ↦ flatMapT (f a b c) P) P) P).time ≤
      5 * n ^ 3 + 2 * n ^ 2 + 2 * n + 1 := fun a ↦ by
    have := time_flatMapT_le (fun b ↦ flatMapT (fun c ↦ flatMapT (f a b c) P) P)
      (4 * n ^ 2 + 2 * n + 1) (n * n) (h2_time a) (h2_len a) P
    have hmul : n * (4 * n ^ 2 + 2 * n + 1 + n * n + 1) + 1 =
        5 * n ^ 3 + 2 * n ^ 2 + 2 * n + 1 := by ring
    change _ ≤ n * (4 * n ^ 2 + 2 * n + 1 + n * n + 1) + 1 at this; omega
  have h4 := time_flatMapT_le
    (fun a ↦ flatMapT (fun b ↦ flatMapT (fun c ↦ flatMapT (f a b c) P) P) P)
    (5 * n ^ 3 + 2 * n ^ 2 + 2 * n + 1) (n * (n * n)) h3_time h3_len P
  have hmul : n * (5 * n ^ 3 + 2 * n ^ 2 + 2 * n + 1 + n * (n * n) + 1) + 1 =
      6 * n ^ 4 + 2 * n ^ 3 + 2 * n ^ 2 + 2 * n + 1 := by ring
  change _ ≤ n * (5 * n ^ 3 + 2 * n ^ 2 + 2 * n + 1 + n * (n * n) + 1) + 1 at h4
  dsimp only [n] at h4 hmul
  omega

private theorem sliceCandsT_length_le (P : List Point3) :
    (sliceCandsT P).ret.length ≤ 2 * P.length ^ 4 + 1 := by
  classical
  unfold sliceCandsT
  simp only [TimeM.ret_bind, TimeM.ret_pure, List.length_cons, List.length_append]
  have h1 : (flatMapT (fun p₁ ↦ flatMapT (fun p₂ ↦ flatMapT (fun p₃ ↦ flatMapT (fun q ↦
      if h : cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0 then
        stepT 1 [sliceFromNormalAndPts (cross3 (p₂ - p₁) (p₃ - p₁)) h p₁ q]
      else stepT 1 []) P) P) P) P).ret.length ≤ P.length ^ 4 := by
    simp only [ret_flatMapT]
    exact length_flatMap_four P _ (fun a b c d ↦ by split_ifs <;> simp [ret_stepT])
  have h2 : (flatMapT (fun p₁ ↦ flatMapT (fun p₂ ↦ flatMapT (fun p₃ ↦ flatMapT (fun p₄ ↦
      if h : cross3 (p₂ - p₁) (p₄ - p₃) ≠ 0 then
        stepT 1 [sliceFromNormalAndPts (cross3 (p₂ - p₁) (p₄ - p₃)) h p₁ p₃]
      else stepT 1 []) P) P) P) P).ret.length ≤ P.length ^ 4 := by
    simp only [ret_flatMapT]
    exact length_flatMap_four P _ (fun a b c d ↦ by split_ifs <;> simp [ret_stepT])
  omega

private theorem time_sliceCandsT_le (P : List Point3) :
    (sliceCandsT P).time ≤ 12 * P.length ^ 4 + 8 * P.length ^ 3 + 8 * P.length ^ 2 +
      10 * P.length + 6 := by
  classical
  unfold sliceCandsT
  simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
  have hcol := time_collinearPlanesT_le P
  have h1 := time_flatMap_four P
    (fun p₁ p₂ p₃ q ↦
      if h : cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0 then
        stepT 1 [sliceFromNormalAndPts (cross3 (p₂ - p₁) (p₃ - p₁)) h p₁ q]
      else stepT 1 [])
    (fun a b c d ↦ by split_ifs <;> simp [time_stepT])
    (fun a b c d ↦ by split_ifs <;> simp [ret_stepT])
  have h2 := time_flatMap_four P
    (fun p₁ p₂ p₃ p₄ ↦
      if h : cross3 (p₂ - p₁) (p₄ - p₃) ≠ 0 then
        stepT 1 [sliceFromNormalAndPts (cross3 (p₂ - p₁) (p₄ - p₃)) h p₁ p₃]
      else stepT 1 [])
    (fun a b c d ↦ by split_ifs <;> simp [time_stepT])
    (fun a b c d ↦ by split_ifs <;> simp [ret_stepT])
  omega

private theorem mem_sliceCandsT_collinear (P : List Point3) :
    (collinearPlanesT P).ret.1.toThinSlice ∈ (sliceCandsT P).ret := by
  classical
  simp [sliceCandsT]

private theorem mem_sliceCandsT_31 {P : List Point3} {p₁ p₂ p₃ q : Point3}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hp₃ : p₃ ∈ P) (hq : q ∈ P)
    (hcr : cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0) :
    sliceFromNormalAndPts (cross3 (p₂ - p₁) (p₃ - p₁)) hcr p₁ q ∈ (sliceCandsT P).ret := by
  classical
  unfold sliceCandsT
  simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, List.mem_append, ret_flatMapT]
  right; left
  rw [List.mem_flatMap]; refine ⟨p₁, hp₁, ?_⟩
  rw [List.mem_flatMap]; refine ⟨p₂, hp₂, ?_⟩
  rw [List.mem_flatMap]; refine ⟨p₃, hp₃, ?_⟩
  rw [List.mem_flatMap]; refine ⟨q, hq, ?_⟩
  simp [hcr, ret_stepT]

private theorem mem_sliceCandsT_22 {P : List Point3} {p₁ p₂ p₃ p₄ : Point3}
    (hp₁ : p₁ ∈ P) (hp₂ : p₂ ∈ P) (hp₃ : p₃ ∈ P) (hp₄ : p₄ ∈ P)
    (hcr : cross3 (p₂ - p₁) (p₄ - p₃) ≠ 0) :
    sliceFromNormalAndPts (cross3 (p₂ - p₁) (p₄ - p₃)) hcr p₁ p₃ ∈ (sliceCandsT P).ret := by
  classical
  unfold sliceCandsT
  simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, List.mem_append, ret_flatMapT]
  right; right
  rw [List.mem_flatMap]; refine ⟨p₁, hp₁, ?_⟩
  rw [List.mem_flatMap]; refine ⟨p₂, hp₂, ?_⟩
  rw [List.mem_flatMap]; refine ⟨p₃, hp₃, ?_⟩
  rw [List.mem_flatMap]; refine ⟨p₄, hp₄, ?_⟩
  simp [hcr, ret_stepT]

private theorem exists_optimal_in_sliceCandsT (mode : OutlierMode) (R B : List Point3) :
    ∃ s ∈ (sliceCandsT (R ++ B)).ret,
      IsOptimalClassifier SliceClassifier.region mode R.toFinset B.toFinset s := by
  classical
  let P := R ++ B
  have hP_fin : P.toFinset = R.toFinset ∪ B.toFinset := by simp [P]
  -- Helper: any thin slice containing all of `R.toFinset ∪ B.toFinset` has `0` outliers and is
  -- globally optimal for every `mode`.
  have hthin_all_opt : ∀ (h : Plane3), (∀ q ∈ P, q ∈ h.planeSet) →
      IsOptimalClassifier SliceClassifier.region mode R.toFinset B.toFinset h.toThinSlice := by
    intro h hall
    have hkR : redOutliers R.toFinset h.toThinSlice.region = 0 := by
      rw [redOutliers_eq_zero_iff]
      intro r _ hmem; rw [Plane3.toThinSlice_interior] at hmem; exact Set.notMem_empty r hmem
    have hkB : blueOutliers B.toFinset h.toThinSlice.region = 0 := by
      rw [blueOutliers_eq_zero_iff]
      intro b hb
      rw [Plane3.toThinSlice_region]
      exact hall b (List.mem_append_right R (List.mem_toFinset.mp hb))
    rw [isOptimalClassifier_iff]
    refine ⟨?_, fun s' _ ↦ ?_⟩
    · cases mode <;> simp [hkR, hkB]
    · cases mode <;> simp [hkR, hkB, totalOutliers_eq_add]
  -- Case 1: `P` is collinear -> `collinearPlanesT P` gives a thin slice containing all of `P`.
  by_cases hcol : ∀ a ∈ P, ∀ b ∈ P, ∀ c ∈ P, cross3 (b - a) (c - a) = 0
  · refine ⟨(collinearPlanesT P).ret.1.toThinSlice, mem_sliceCandsT_collinear P, ?_⟩
    exact hthin_all_opt _ (fun q hq ↦ ((collinearPlanesT_spec P).2 hcol q hq).1)
  · push Not at hcol
    rcases hcol with ⟨a₀, ha₀, b₀, hb₀, c₀, hc₀, hcr₀⟩
    -- Case 2: `|R.toFinset ∪ B.toFinset| ≤ 3` -> `a₀, b₀, c₀` are all of `P.toFinset`!
    by_cases hcard : 4 ≤ (R.toFinset ∪ B.toFinset).card
    · -- Case 3: `4 ≤ |R ∪ B|` -> apply `exists_optimalClassifier` + Repaired Lemma 3.1!
      rcases exists_optimalClassifier SliceClassifier.region mode R.toFinset B.toFinset
          ⟨(fallbackSliceT mode R B).ret, fallbackSliceT_feasible mode R B⟩ with ⟨s₀, hopt₀⟩
      rcases lemma_3_1_repaired_canonical_slice mode R.toFinset B.toFinset hcard s₀ hopt₀ with
        ⟨s', hopt', hcan⟩
      rcases hcan with ⟨heq_lh, _⟩ | ⟨_, h31L | h31U | h22⟩
      · -- Thin slice: tighten `s'.lowerPlane` via `tighten_plane_noncollinear` using `a₀, b₀, c₀`.
        have hnoncol : ∃ p₁ ∈ R.toFinset ∪ B.toFinset, ∃ p₂ ∈ R.toFinset ∪ B.toFinset,
            ∃ p₃ ∈ R.toFinset ∪ B.toFinset, cross3 (p₂ - p₁) (p₃ - p₁) ≠ 0 := by
          rw [← hP_fin]
          exact ⟨a₀, List.mem_toFinset.mpr ha₀, b₀, List.mem_toFinset.mpr hb₀,
            c₀, List.mem_toFinset.mpr hc₀, hcr₀⟩
        rcases tighten_plane_noncollinear (R.toFinset ∪ B.toFinset) hnoncol s'.lowerPlane with
          ⟨h'', hsp, p₁, hp₁U, p₂, hp₂U, p₃, hp₃U, hp₁h, hp₂h, hp₃h, hcr⟩
        have hreg_s' : s'.region = s'.lowerPlane.planeSet := by
          ext x
          rw [SliceClassifier.mem_region, SliceClassifier.mem_lowerPlane_planeSet, heq_lh]
          constructor
          · rintro ⟨h1, h2⟩; linarith
          · intro h1; exact ⟨h1.ge, h1.le⟩
        have hopt_h'' : IsOptimalClassifier SliceClassifier.region mode R.toFinset B.toFinset
            h''.toThinSlice := by
          have hkR : redOutliers R.toFinset h''.toThinSlice.region ≤
              redOutliers R.toFinset s'.region := by
            have h0 : redOutliers R.toFinset h''.toThinSlice.region = 0 := by
              rw [redOutliers_eq_zero_iff]
              intro r _ hm; rw [Plane3.toThinSlice_interior] at hm; exact Set.notMem_empty r hm
            omega
          have hkB : blueOutliers B.toFinset h''.toThinSlice.region ≤
              blueOutliers B.toFinset s'.region := by
            apply blueOutliers_le_of_subset
            intro b hb hmem
            rw [Plane3.toThinSlice_region]
            rw [hreg_s'] at hmem
            exact hsp.mem_planeSet (Finset.mem_union_right _ hb) hmem
          exact isOptimalClassifier_of_le hopt' hkR hkB
        have hcr_h'' : cross3 h''.normal (cross3 (p₂ - p₁) (p₃ - p₁)) = 0 := by
          apply cross3_eq_zero_of_ortho_two
          · rw [inner_sub_right]
            linarith [Plane3.mem_planeSet.mp hp₁h, Plane3.mem_planeSet.mp hp₂h]
          · rw [inner_sub_right]
            linarith [Plane3.mem_planeSet.mp hp₁h, Plane3.mem_planeSet.mp hp₃h]
        have hreg_eq : (sliceFromNormalAndPts (cross3 (p₂ - p₁) (p₃ - p₁)) hcr p₁ p₁).region =
            h''.toThinSlice.region := by
          let hthin_s : SliceClassifier :=
            ⟨h''.normal, h''.offset, h''.offset, le_rfl, h''.normal_ne_zero⟩
          have h1 := sliceFromNormalAndPts_region_eq (s := hthin_s) hcr hcr_h''
            (by rw [SliceClassifier.mem_lowerPlane_planeSet]; exact Plane3.mem_planeSet.mp hp₁h)
            (by rw [SliceClassifier.mem_upperPlane_planeSet]; exact Plane3.mem_planeSet.mp hp₁h)
          rw [h1]
          ext x
          rw [SliceClassifier.mem_region, Plane3.toThinSlice_region, Plane3.mem_planeSet]
          simp only [hthin_s]
          exact ⟨fun ⟨a, b⟩ ↦ by linarith, fun e ↦ ⟨e.ge, e.le⟩⟩
        rw [← hP_fin] at hp₁U hp₂U hp₃U
        refine ⟨sliceFromNormalAndPts (cross3 (p₂ - p₁) (p₃ - p₁)) hcr p₁ p₁,
          mem_sliceCandsT_31 (List.mem_toFinset.mp hp₁U) (List.mem_toFinset.mp hp₂U)
            (List.mem_toFinset.mp hp₃U) (List.mem_toFinset.mp hp₁U) hcr, ?_⟩
        exact isOptimalClassifier_of_le hopt_h'' (by rw [hreg_eq]) (by rw [hreg_eq])
      · -- `(3, 1)` lower: `p₁, p₂, p₃ ∈ s'.lowerPlane`, `q ∈ s'.upperPlane`.
        rcases h31L with ⟨p₁, hp₁U, p₂, hp₂U, p₃, hp₃U, q, hqU, hp₁L, hp₂L, hp₃L, hqH, hcr⟩
        have hcr_s' : cross3 s'.normal (cross3 (p₂ - p₁) (p₃ - p₁)) = 0 := by
          apply cross3_eq_zero_of_ortho_two
          · rw [inner_sub_right]
            linarith [SliceClassifier.mem_lowerPlane_planeSet.mp hp₁L,
              SliceClassifier.mem_lowerPlane_planeSet.mp hp₂L]
          · rw [inner_sub_right]
            linarith [SliceClassifier.mem_lowerPlane_planeSet.mp hp₁L,
              SliceClassifier.mem_lowerPlane_planeSet.mp hp₃L]
        have hreg_eq := sliceFromNormalAndPts_region_eq hcr hcr_s' hp₁L hqH
        rw [← hP_fin] at hp₁U hp₂U hp₃U hqU
        exact ⟨sliceFromNormalAndPts (cross3 (p₂ - p₁) (p₃ - p₁)) hcr p₁ q,
          mem_sliceCandsT_31 (List.mem_toFinset.mp hp₁U) (List.mem_toFinset.mp hp₂U)
            (List.mem_toFinset.mp hp₃U) (List.mem_toFinset.mp hqU) hcr,
          isOptimalClassifier_of_le hopt' (by rw [hreg_eq]) (by rw [hreg_eq])⟩
      · -- `(1, 3)` upper: `p₁, p₂, p₃ ∈ s'.upperPlane`, `q ∈ s'.lowerPlane`.
        rcases h31U with ⟨p₁, hp₁U, p₂, hp₂U, p₃, hp₃U, q, hqU, hp₁H, hp₂H, hp₃H, hqL, hcr⟩
        have hcr_s' : cross3 s'.normal (cross3 (p₂ - p₁) (p₃ - p₁)) = 0 := by
          apply cross3_eq_zero_of_ortho_two
          · rw [inner_sub_right]
            linarith [SliceClassifier.mem_upperPlane_planeSet.mp hp₁H,
              SliceClassifier.mem_upperPlane_planeSet.mp hp₂H]
          · rw [inner_sub_right]
            linarith [SliceClassifier.mem_upperPlane_planeSet.mp hp₁H,
              SliceClassifier.mem_upperPlane_planeSet.mp hp₃H]
        have hreg_eq : (sliceFromNormalAndPts (cross3 (p₂ - p₁) (p₃ - p₁)) hcr p₁ q).region =
            s'.region := by
          rw [sliceFromNormalAndPts_comm]
          exact sliceFromNormalAndPts_region_eq hcr hcr_s' hqL hp₁H
        rw [← hP_fin] at hp₁U hp₂U hp₃U hqU
        exact ⟨sliceFromNormalAndPts (cross3 (p₂ - p₁) (p₃ - p₁)) hcr p₁ q,
          mem_sliceCandsT_31 (List.mem_toFinset.mp hp₁U) (List.mem_toFinset.mp hp₂U)
            (List.mem_toFinset.mp hp₃U) (List.mem_toFinset.mp hqU) hcr,
          isOptimalClassifier_of_le hopt' (by rw [hreg_eq]) (by rw [hreg_eq])⟩
      · -- `(2, 2)`: `p₁, p₂ ∈ s'.lowerPlane`, `p₃, p₄ ∈ s'.upperPlane`.
        rcases h22 with ⟨p₁, hp₁U, p₂, hp₂U, p₃, hp₃U, p₄, hp₄U, hp₁L, hp₂L, hp₃H, hp₄H, hcr⟩
        have hcr_s' : cross3 s'.normal (cross3 (p₂ - p₁) (p₄ - p₃)) = 0 := by
          apply cross3_eq_zero_of_ortho_two
          · rw [inner_sub_right]
            linarith [SliceClassifier.mem_lowerPlane_planeSet.mp hp₁L,
              SliceClassifier.mem_lowerPlane_planeSet.mp hp₂L]
          · rw [inner_sub_right]
            linarith [SliceClassifier.mem_upperPlane_planeSet.mp hp₃H,
              SliceClassifier.mem_upperPlane_planeSet.mp hp₄H]
        have hreg_eq := sliceFromNormalAndPts_region_eq hcr hcr_s' hp₁L hp₃H
        rw [← hP_fin] at hp₁U hp₂U hp₃U hp₄U
        exact ⟨sliceFromNormalAndPts (cross3 (p₂ - p₁) (p₄ - p₃)) hcr p₁ p₃,
          mem_sliceCandsT_22 (List.mem_toFinset.mp hp₁U) (List.mem_toFinset.mp hp₂U)
            (List.mem_toFinset.mp hp₃U) (List.mem_toFinset.mp hp₄U) hcr,
          isOptimalClassifier_of_le hopt' (by rw [hreg_eq]) (by rw [hreg_eq])⟩
    · -- Small case `|R ∪ B| ≤ 3` with non-collinear `a₀, b₀, c₀ ∈ P`: `{a₀, b₀, c₀} = P.toFinset`.
      have hne_ab : a₀ ≠ b₀ := by
        intro h; subst h; apply hcr₀
        apply point3_ext <;> simp only [cross3_zero, cross3_one, cross3_two, PiLp.sub_apply,
          PiLp.zero_apply] <;> ring
      have hne_ac : a₀ ≠ c₀ := by
        intro h; subst h; apply hcr₀
        apply point3_ext <;> simp only [cross3_zero, cross3_one, cross3_two, PiLp.sub_apply,
          PiLp.zero_apply] <;> ring
      have hne_bc : b₀ ≠ c₀ := by
        intro h; subst h; apply hcr₀
        apply point3_ext <;> simp only [cross3_zero, cross3_one, cross3_two, PiLp.sub_apply,
          PiLp.zero_apply] <;> ring
      let T : Finset Point3 := {a₀, b₀, c₀}
      have hT_sub : T ⊆ R.toFinset ∪ B.toFinset := by
        rw [← hP_fin]
        intro q hq
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl <;> exact List.mem_toFinset.mpr (by assumption)
      have hT_card : T.card = 3 := by
        simp only [T, Finset.card_insert_of_notMem, Finset.mem_insert, Finset.mem_singleton,
          Finset.card_singleton, not_or, hne_ab, hne_ac, hne_bc, not_false_eq_true, and_self]
      have hT_eq : T = R.toFinset ∪ B.toFinset :=
        Finset.eq_of_subset_of_card_le hT_sub (by omega)
      let h_pl : Plane3 := ⟨cross3 (b₀ - a₀) (c₀ - a₀),
        inner ℝ (cross3 (b₀ - a₀) (c₀ - a₀)) a₀, hcr₀⟩
      have hall_pl : ∀ q ∈ P, q ∈ h_pl.planeSet := by
        intro q hq
        have hqT : q ∈ T := by rw [hT_eq, ← hP_fin]; exact List.mem_toFinset.mpr hq
        simp only [T, Finset.mem_insert, Finset.mem_singleton] at hqT
        rw [Plane3.mem_planeSet]
        rcases hqT with hq' | hq' | hq'
        · rw [hq']
        · rw [hq']
          have hsub : inner ℝ (cross3 (b₀ - a₀) (c₀ - a₀)) (b₀ - a₀) = 0 :=
            inner_cross3_left (b₀ - a₀) (c₀ - a₀)
          rw [inner_sub_right] at hsub; simp only [h_pl]; linarith
        · rw [hq']
          have hsub : inner ℝ (cross3 (b₀ - a₀) (c₀ - a₀)) (c₀ - a₀) = 0 :=
            inner_cross3_right (b₀ - a₀) (c₀ - a₀)
          rw [inner_sub_right] at hsub; simp only [h_pl]; linarith
      have hreg_eq : (sliceFromNormalAndPts (cross3 (b₀ - a₀) (c₀ - a₀)) hcr₀ a₀ a₀).region =
          h_pl.toThinSlice.region := by
        ext x
        rw [SliceClassifier.mem_region, Plane3.toThinSlice_region, Plane3.mem_planeSet]
        simp only [sliceFromNormalAndPts, h_pl, min_self, max_self]
        constructor
        · rintro ⟨h1, h2⟩; linarith
        · intro h1; exact ⟨h1.ge, h1.le⟩
      exact ⟨sliceFromNormalAndPts (cross3 (b₀ - a₀) (c₀ - a₀)) hcr₀ a₀ a₀,
        mem_sliceCandsT_31 ha₀ hb₀ hc₀ ha₀ hcr₀,
        isOptimalClassifier_of_le (hthin_all_opt h_pl hall_pl) (by rw [hreg_eq]) (by rw [hreg_eq])⟩

/-! ## Top-Level `O(n⁵)` Slice Solver, Theorem 5.3, and Repaired Section 5.2 Solver -/

/-- `O(n⁵)` step-counted optimal slice solver for any `OutlierMode`. -/
public noncomputable def solveSliceGeneralT (mode : OutlierMode) (R B : List Point3) :
    TimeM ℕ SliceClassifier := do
  let fb ← fallbackSliceT mode R B
  let fbScoreOpt ← evalSliceT mode R B fb
  let fbScore := fbScoreOpt.getD (R.length + B.length)
  let cands ← sliceCandsT (R ++ B)
  let best ← argMinOptT (evalSliceT mode R B) (fb, fbScore) cands
  pure best.1

private theorem solveSliceGeneralT_spec (mode : OutlierMode) (R B : List Point3)
    (hR : R.Nodup) (hB : B.Nodup) :
    IsOptimalClassifier SliceClassifier.region mode R.toFinset B.toFinset
      (solveSliceGeneralT mode R B).ret ∧
    (solveSliceGeneralT mode R B).time ≤ 80 * ((R.length + B.length) ^ 5 + 1) := by
  let P := R ++ B
  let n := R.length + B.length
  have hPn : P.length = n := List.length_append
  set fb := (fallbackSliceT mode R B).ret
  have hfb_s : (evalSliceT mode R B fb).ret =
      some (outlierScore mode R.toFinset B.toFinset fb.region) := by
    rw [evalSliceT_spec mode hR hB, exactRegionScore_eq_some_iff]
    exact ⟨fallbackSliceT_feasible mode R B, rfl⟩
  set fbScore := (evalSliceT mode R B fb).ret.getD n
  have hfbScore_eq : fbScore = outlierScore mode R.toFinset B.toFinset fb.region := by
    simp only [fbScore, hfb_s, Option.getD_some]
  have hret_eq : (solveSliceGeneralT mode R B).ret =
      (argMinOptT (evalSliceT mode R B) (fb, fbScore) (sliceCandsT P).ret).ret.1 := by
    unfold solveSliceGeneralT; simp [P, fb, fbScore, n]
  refine ⟨?_, ?_⟩
  · rw [hret_eq]
    rcases exists_optimal_in_sliceCandsT mode R B with ⟨sOpt, hsOpt_mem, hsOpt_opt⟩
    have hspec := argMinOptT_spec (evalSliceT mode R B) (fb, fbScore) (sliceCandsT P).ret
    have hopt_s : (evalSliceT mode R B sOpt).ret =
        some (outlierScore mode R.toFinset B.toFinset sOpt.region) := by
      rw [evalSliceT_spec mode hR hB, exactRegionScore_eq_some_iff]
      exact ⟨hsOpt_opt.feasible, rfl⟩
    set res := (argMinOptT (evalSliceT mode R B) (fb, fbScore) (sliceCandsT P).ret).ret
    have hle_opt : res.2 ≤ outlierScore mode R.toFinset B.toFinset sOpt.region :=
      hspec.2.2 sOpt hsOpt_mem _ hopt_s
    have hres_feas_score : IsFeasibleFor mode R.toFinset B.toFinset res.1.region ∧
        outlierScore mode R.toFinset B.toFinset res.1.region = res.2 := by
      rcases hspec.2.1 with hEq | ⟨x, _, hxsome, hfst⟩
      · rw [hEq]
        exact ⟨fallbackSliceT_feasible mode R B, hfbScore_eq.symm⟩
      · rw [hfst]
        exact exactRegionScore_eq_some_iff.mp ((evalSliceT_spec mode hR hB x).symm.trans hxsome)
    rw [isOptimalClassifier_iff]
    refine ⟨hres_feas_score.1, fun s' hs' ↦ ?_⟩
    rw [hres_feas_score.2]
    exact hle_opt.trans (hsOpt_opt.le_of_feasible s' hs')
  · unfold solveSliceGeneralT
    simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
    have ht_fb := time_fallbackSliceT_le mode R B
    have ht_eval_fb := time_evalSliceT_le mode R B fb
    have ht_cands := time_sliceCandsT_le P
    have hlen := sliceCandsT_length_le P
    have ht_arg := time_argMinOptT_le (evalSliceT mode R B) (2 * n + 3)
      (fun s ↦ time_evalSliceT_le mode R B s) (fb, fbScore) (sliceCandsT P).ret
    rw [hPn] at ht_cands hlen
    have hp1 : n ≤ n ^ 5 + 1 := by
      rcases eq_or_ne n 0 with hn | hne
      · rw [hn]; omega
      · exact (Nat.le_self_pow (by decide : 5 ≠ 0) n).trans (Nat.le_succ _)
    have hp2 : n ^ 2 ≤ n ^ 5 + 1 := by
      rcases eq_or_ne n 0 with hn | hne
      · rw [hn]; omega
      · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hne) (by decide : 2 ≤ 5)).trans
          (Nat.le_succ _)
    have hp3 : n ^ 3 ≤ n ^ 5 + 1 := by
      rcases eq_or_ne n 0 with hn | hne
      · rw [hn]; omega
      · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hne) (by decide : 3 ≤ 5)).trans
          (Nat.le_succ _)
    have hp4 : n ^ 4 ≤ n ^ 5 + 1 := by
      rcases eq_or_ne n 0 with hn | hne
      · rw [hn]; omega
      · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hne) (by decide : 4 ≤ 5)).trans
          (Nat.le_succ _)
    have hmul : (sliceCandsT P).ret.length * (2 * n + 3 + 2) ≤ (2 * n ^ 4 + 1) * (2 * n + 5) :=
      Nat.mul_le_mul_right _ hlen
    have hexp : (2 * n ^ 4 + 1) * (2 * n + 5) = 4 * n ^ 5 + 10 * n ^ 4 + 2 * n + 5 := by ring
    change (fallbackSliceT mode R B).time + ((evalSliceT mode R B fb).time + ((sliceCandsT P).time +
      (argMinOptT (evalSliceT mode R B) (fb, fbScore) (sliceCandsT P).ret).time)) ≤ _
    dsimp only [n] at *
    omega

/-- **Theorem 5.3** (`main.tex:947-949`): Given finite point sets `R, B ⊆ ℝ³` of total size
`n = |R| + |B|`, `solveSliceGeneralT .both R B` computes an optimal slice classifier minimizing
total outliers `k = k_R + k_B` in `O(n⁵)` Real-RAM ticks (`≤ 80 * (n^5 + 1)`). -/
public theorem theorem_5_3_slice_both (R B : List Point3) (hR : R.Nodup) (hB : B.Nodup) :
    IsOptimalClassifier SliceClassifier.region .both R.toFinset B.toFinset
      (solveSliceGeneralT .both R B).ret ∧
    (solveSliceGeneralT .both R B).time ≤ 80 * ((R.length + B.length) ^ 5 + 1) :=
  solveSliceGeneralT_spec .both R B hR hB

/-- **Repaired Section 5.2 algorithm**: Given finite point sets `R, B ⊆ ℝ³` of total size
`n = |R| + |B|`, `solveSliceGeneralT .blue R B` computes an optimal slice classifier minimizing
blue outliers `k_B` subject to `k_R = 0` in `O(n⁵)` Real-RAM ticks (`≤ 80 * (n^5 + 1)`),
replacing the refuted `O(n³ log n)` claim of Section 5.2. -/
public theorem slice_blue_repaired_O_n5 (R B : List Point3) (hR : R.Nodup) (hB : B.Nodup) :
    IsOptimalClassifier SliceClassifier.region .blue R.toFinset B.toFinset
      (solveSliceGeneralT .blue R B).ret ∧
    (solveSliceGeneralT .blue R B).time ≤ 80 * ((R.length + B.length) ^ 5 + 1) :=
  solveSliceGeneralT_spec .blue R B hR hB

end Papers.arxiv_2607_19754
