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

public import Papers.arxiv_2607_19754.UpperEnvelopePlanar


/-!
# Section 4: `O(n³)` Optimal Halfplane Classifier Algorithm (Theorem 4.1)

This module formalizes Section 4 (`main.tex:783-811`) of `arXiv:2607.19754`, proving Theorem 4.1
for both `OutlierMode.red` (minimize `k_R` subject to `k_B = 0`) and `OutlierMode.blue` (minimize
`k_B` subject to `k_R = 0`) in `O(n³)` Real-RAM ticks with zero general-position assumptions:

* **6 signed coordinate transforms (`axisTransform`)**: reduce any halfplane `h` (whose normal is
  nonzero) to a non-vertical "above" halfplane (`normal 2 > 0`).
* **Upper-envelope active-edge extraction (`activeEdgesT`)**: extracts all edges of the planar
  upper-envelope graph `upperEnvelopeGraph B` in `O(|B|³)` ticks, with output length strictly
  bounded by `≤ 3 * |B|` via `card_upperEnvelopeGraph_edges_le`.
* **Candidate generation (`brrCandidatesT`, `halfplaneDirCandsT`)**: generates `O(n²)` dual points
  covering `(0, 0)`, parallel-strip lines, BBB endpoints, BBR edge-red intersections, and BRR
  interval endpoints in `O(n³)` ticks, and evaluates each in `O(n)` ticks.
* **Theorem 4.1 (`theorem_4_1_halfplane_red`, `theorem_4_1_halfplane_blue`)**: optimality and
  explicit `O(n³)` step count (`≤ 600 * (n³ + 1)`), with the blue-outlier algorithm obtained by
  exact `(R, B) ↦ (B, R)` and `h ↦ h.neg` symmetry.
-/

namespace Papers.arxiv_2607_19754

open Cslib.Algorithms.Lean

/-! ## Signed Axis Isometric Transforms -/

/-- Six signed coordinate permutations mapping each signed axis `(±z, ±x, ±y)` to `+z`. -/
public def axisTransform (k : Fin 6) (p : Point3) : Point3 :=
  match k.val with
  | 0 => mkPoint3 (p 0) (p 1) (p 2)
  | 1 => mkPoint3 (p 0) (p 1) (-p 2)
  | 2 => mkPoint3 (p 1) (p 2) (p 0)
  | 3 => mkPoint3 (p 1) (p 2) (-p 0)
  | 4 => mkPoint3 (p 2) (p 0) (p 1)
  | _ => mkPoint3 (p 2) (p 0) (-p 1)

/-- Inverse of `axisTransform k`. -/
public def axisTransformInv (k : Fin 6) (p : Point3) : Point3 :=
  match k.val with
  | 0 => mkPoint3 (p 0) (p 1) (p 2)
  | 1 => mkPoint3 (p 0) (p 1) (-p 2)
  | 2 => mkPoint3 (p 2) (p 0) (p 1)
  | 3 => mkPoint3 (-p 2) (p 0) (p 1)
  | 4 => mkPoint3 (p 1) (p 2) (p 0)
  | _ => mkPoint3 (p 1) (-p 2) (p 0)

public theorem axisTransform_inv (k : Fin 6) (p : Point3) :
    axisTransform k (axisTransformInv k p) = p := by
  fin_cases k <;> apply point3_ext <;> simp [axisTransform, axisTransformInv]

public theorem axisTransformInv_self (k : Fin 6) (p : Point3) :
    axisTransformInv k (axisTransform k p) = p := by
  fin_cases k <;> apply point3_ext <;> simp [axisTransform, axisTransformInv]

public theorem axisTransform_injective (k : Fin 6) : Function.Injective (axisTransform k) :=
  Function.LeftInverse.injective (axisTransformInv_self k)

public theorem axisTransformInv_injective (k : Fin 6) : Function.Injective (axisTransformInv k) :=
  Function.LeftInverse.injective (axisTransform_inv k)

public theorem axisTransform_zero (k : Fin 6) : axisTransform k 0 = 0 := by
  fin_cases k <;> apply point3_ext <;> simp [axisTransform]

public theorem axisTransformInv_zero (k : Fin 6) : axisTransformInv k 0 = 0 := by
  fin_cases k <;> apply point3_ext <;> simp [axisTransformInv]

public theorem inner_axisTransform (k : Fin 6) (p q : Point3) :
    inner ℝ (axisTransform k p) (axisTransform k q) = inner ℝ p q := by
  fin_cases k <;> simp only [axisTransform, inner_point3, mkPoint3_zero, mkPoint3_one,
    mkPoint3_two] <;> ring

public theorem exists_axisTransform_normal_pos {n : Point3} (hn : n ≠ 0) :
    ∃ k : Fin 6, 0 < axisTransform k n 2 := by
  by_cases h2 : n 2 ≠ 0
  · rcases lt_or_gt_of_ne h2 with hlt | hgt
    · exact ⟨1, by change 0 < (mkPoint3 (n 0) (n 1) (-n 2)) 2; rw [mkPoint3_two]; linarith⟩
    · exact ⟨0, by change 0 < (mkPoint3 (n 0) (n 1) (n 2)) 2; rw [mkPoint3_two]; exact hgt⟩
  · by_cases h0 : n 0 ≠ 0
    · rcases lt_or_gt_of_ne h0 with hlt | hgt
      · exact ⟨3, by change 0 < (mkPoint3 (n 1) (n 2) (-n 0)) 2; rw [mkPoint3_two]; linarith⟩
      · exact ⟨2, by change 0 < (mkPoint3 (n 1) (n 2) (n 0)) 2; rw [mkPoint3_two]; exact hgt⟩
    · have h1 : n 1 ≠ 0 := by
        intro h1; apply hn; apply point3_ext
        · exact not_not.mp h0
        · exact h1
        · exact not_not.mp h2
      rcases lt_or_gt_of_ne h1 with hlt | hgt
      · exact ⟨5, by change 0 < (mkPoint3 (n 2) (n 0) (-n 1)) 2; rw [mkPoint3_two]; linarith⟩
      · exact ⟨4, by change 0 < (mkPoint3 (n 2) (n 0) (n 1)) 2; rw [mkPoint3_two]; exact hgt⟩

/-- Pull back a plane along `axisTransform k`. -/
public def pullbackPlane (k : Fin 6) (h : Plane3) : Plane3 where
  normal := axisTransformInv k h.normal
  offset := h.offset
  normal_ne_zero := fun h0 ↦
    h.normal_ne_zero ((axisTransformInv_injective k) (h0.trans (axisTransformInv_zero k).symm))

/-- Push forward a plane along `axisTransform k`. -/
public def pushforwardPlane (k : Fin 6) (h : Plane3) : Plane3 where
  normal := axisTransform k h.normal
  offset := h.offset
  normal_ne_zero := fun h0 ↦
    h.normal_ne_zero ((axisTransform_injective k) (h0.trans (axisTransform_zero k).symm))

public theorem mem_pullbackPlane_closedHalfspace (k : Fin 6) (h : Plane3) (p : Point3) :
    p ∈ (pullbackPlane k h).closedHalfspace ↔ axisTransform k p ∈ h.closedHalfspace := by
  simp only [Plane3.mem_closedHalfspace, pullbackPlane]
  rw [← inner_axisTransform k (axisTransformInv k h.normal) p, axisTransform_inv]

public theorem mem_pullbackPlane_openHalfspace (k : Fin 6) (h : Plane3) (p : Point3) :
    p ∈ (pullbackPlane k h).openHalfspace ↔ axisTransform k p ∈ h.openHalfspace := by
  simp only [Plane3.mem_openHalfspace, pullbackPlane]
  rw [← inner_axisTransform k (axisTransformInv k h.normal) p, axisTransform_inv]

public theorem mem_pushforwardPlane_closedHalfspace (k : Fin 6) (h : Plane3) (p : Point3) :
    axisTransform k p ∈ (pushforwardPlane k h).closedHalfspace ↔ p ∈ h.closedHalfspace := by
  simp only [Plane3.mem_closedHalfspace, pushforwardPlane, inner_axisTransform]

public theorem mem_pushforwardPlane_openHalfspace (k : Fin 6) (h : Plane3) (p : Point3) :
    axisTransform k p ∈ (pushforwardPlane k h).openHalfspace ↔ p ∈ h.openHalfspace := by
  simp only [Plane3.mem_openHalfspace, pushforwardPlane, inner_axisTransform]

public theorem redOutliers_pullbackPlane (k : Fin 6) (R : Finset Point3) (h : Plane3) :
    redOutliers R (pullbackPlane k h).closedHalfspace =
      redOutliers (R.image (axisTransform k)) h.closedHalfspace := by
  classical
  let L := R.toList
  have hLnd : L.Nodup := Finset.nodup_toList R
  have hLfin : L.toFinset = R := by ext x; simp [L]
  have hMnd : (L.map (axisTransform k)).Nodup := hLnd.map (axisTransform_injective k)
  have hMfin : (L.map (axisTransform k)).toFinset = R.image (axisTransform k) := by
    ext y; simp [L]
  rw [← hMfin, ← hLfin,
    redOutliers_toFinset_eq_countP hLnd _
      (fun r ↦ decide (r ∈ (pullbackPlane k h).openHalfspace))
      (fun r _ ↦ by rw [Plane3.interior_closedHalfspace, decide_eq_true_eq]),
    redOutliers_toFinset_eq_countP hMnd _
      (fun y ↦ decide (y ∈ h.openHalfspace))
      (fun y _ ↦ by rw [Plane3.interior_closedHalfspace, decide_eq_true_eq]),
    List.countP_map]
  refine List.countP_congr (fun r _ ↦ ?_)
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact mem_pullbackPlane_openHalfspace k h r

public theorem blueOutliers_pullbackPlane (k : Fin 6) (B : Finset Point3) (h : Plane3) :
    blueOutliers B (pullbackPlane k h).closedHalfspace =
      blueOutliers (B.image (axisTransform k)) h.closedHalfspace := by
  classical
  let L := B.toList
  have hLnd : L.Nodup := Finset.nodup_toList B
  have hLfin : L.toFinset = B := by ext x; simp [L]
  have hMnd : (L.map (axisTransform k)).Nodup := hLnd.map (axisTransform_injective k)
  have hMfin : (L.map (axisTransform k)).toFinset = B.image (axisTransform k) := by
    ext y; simp [L]
  rw [← hMfin, ← hLfin,
    blueOutliers_toFinset_eq_countP hLnd _
      (fun b ↦ decide (b ∉ (pullbackPlane k h).closedHalfspace))
      (fun b _ ↦ by rw [decide_eq_true_eq]),
    blueOutliers_toFinset_eq_countP hMnd _
      (fun y ↦ decide (y ∉ h.closedHalfspace))
      (fun y _ ↦ by rw [decide_eq_true_eq]),
    List.countP_map]
  refine List.countP_congr (fun b _ ↦ ?_)
  simp only [Function.comp_apply, decide_eq_true_eq, not_iff_not]
  exact mem_pullbackPlane_closedHalfspace k h b

public theorem redOutliers_pushforwardPlane (k : Fin 6) (R : Finset Point3) (h : Plane3) :
    redOutliers (R.image (axisTransform k)) (pushforwardPlane k h).closedHalfspace =
      redOutliers R h.closedHalfspace := by
  have h1 : pullbackPlane k (pushforwardPlane k h) = h := by
    cases h with | mk n o hn =>
      simp only [pullbackPlane, pushforwardPlane, axisTransformInv_self]
  rw [← redOutliers_pullbackPlane k R (pushforwardPlane k h), h1]

public theorem blueOutliers_pushforwardPlane (k : Fin 6) (B : Finset Point3) (h : Plane3) :
    blueOutliers (B.image (axisTransform k)) (pushforwardPlane k h).closedHalfspace =
      blueOutliers B h.closedHalfspace := by
  have h1 : pullbackPlane k (pushforwardPlane k h) = h := by
    cases h with | mk n o hn =>
      simp only [pullbackPlane, pushforwardPlane, axisTransformInv_self]
  rw [← blueOutliers_pullbackPlane k B (pushforwardPlane k h), h1]

/-! ## 1D Interval Helpers -/

private noncomputable def maxOpt (o : Option ℝ) (x : ℝ) : Option ℝ := by
  classical exact match o with | none => some x | some a => some (max a x)

private noncomputable def minOpt (o : Option ℝ) (x : ℝ) : Option ℝ := by
  classical exact match o with | none => some x | some a => some (min a x)

/-- Membership in an open optional-endpoint real interval `(lo, hi)`. -/
@[expose]
public def InOpenOpt (lo hi : Option ℝ) (t : ℝ) : Prop :=
  (∀ a, lo = some a → a < t) ∧ (∀ b, hi = some b → t < b)

/-- Membership in a closed optional-endpoint real interval `[lo, hi]`. -/
@[expose]
public def InClosedOpt (lo hi : Option ℝ) (t : ℝ) : Prop :=
  (∀ a, lo = some a → a ≤ t) ∧ (∀ b, hi = some b → t ≤ b)

private noncomputable def openOptNonempty (lo hi : Option ℝ) : Bool := by
  classical
  exact match lo, hi with
  | some a, some b => decide (a < b)
  | _, _ => true

private theorem openOptNonempty_eq_true_iff (lo hi : Option ℝ) :
    openOptNonempty lo hi = true ↔ ∃ t : ℝ, InOpenOpt lo hi t := by
  classical
  unfold openOptNonempty InOpenOpt
  cases lo with
  | none =>
    cases hi with
    | none => simp only [true_iff]; exact ⟨0, by simp, by simp⟩
    | some b => simp only [true_iff]; exact ⟨b - 1, by simp, fun _ h ↦ by cases h; linarith⟩
  | some a =>
    cases hi with
    | none => simp only [true_iff]; exact ⟨a + 1, fun _ h ↦ by cases h; linarith, by simp⟩
    | some b =>
      simp only [decide_eq_true_eq]
      constructor
      · intro hab
        exact ⟨(a + b) / 2, fun _ h ↦ by cases h; linarith, fun _ h ↦ by cases h; linarith⟩
      · rintro ⟨t, ha, hb⟩
        exact (ha a rfl).trans (hb b rfl)

private theorem inOpenOpt_maxOpt {lo hi : Option ℝ} {x t : ℝ} :
    InOpenOpt (maxOpt lo x) hi t ↔ InOpenOpt lo hi t ∧ x < t := by
  classical
  unfold InOpenOpt maxOpt
  cases lo with
  | none =>
    simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_imp_iff, implies_true, true_and]
    tauto
  | some a =>
    simp only [Option.some.injEq, forall_eq', max_lt_iff]
    tauto

private theorem inOpenOpt_minOpt {lo hi : Option ℝ} {x t : ℝ} :
    InOpenOpt lo (minOpt hi x) t ↔ InOpenOpt lo hi t ∧ t < x := by
  classical
  unfold InOpenOpt minOpt
  cases hi with
  | none =>
    simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_imp_iff, implies_true, and_true]
  | some b =>
    simp only [Option.some.injEq, forall_eq', lt_min_iff]
    tauto

private theorem inClosedOpt_maxOpt {lo hi : Option ℝ} {x t : ℝ} :
    InClosedOpt (maxOpt lo x) hi t ↔ InClosedOpt lo hi t ∧ x ≤ t := by
  classical
  unfold InClosedOpt maxOpt
  cases lo with
  | none =>
    simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_imp_iff, implies_true, true_and]
    tauto
  | some a =>
    simp only [Option.some.injEq, forall_eq', max_le_iff]
    tauto

private theorem inClosedOpt_minOpt {lo hi : Option ℝ} {x t : ℝ} :
    InClosedOpt lo (minOpt hi x) t ↔ InClosedOpt lo hi t ∧ t ≤ x := by
  classical
  unfold InClosedOpt minOpt
  cases hi with
  | none =>
    simp only [Option.some.injEq, forall_eq', reduceCtorEq, false_imp_iff, implies_true, and_true]
  | some b =>
    simp only [Option.some.injEq, forall_eq', le_min_iff]
    tauto

/-! ## Upper-Envelope Active-Edge Extraction (`O(|B|³)`) -/

/-- Strict lexicographic order on the `(x, y)` coordinates `(p 0, p 1)` of two 3D points. -/
public def LexXY (p q : Point3) : Prop :=
  p 0 < q 0 ∨ (p 0 = q 0 ∧ p 1 < q 1)

public theorem lexXY_asymm {p q : Point3} (h : LexXY p q) : ¬ LexXY q p := by
  rcases h with h0 | ⟨h0, h1⟩
  · rintro (h0' | ⟨h0', _⟩) <;> linarith
  · rintro (h0' | ⟨_, h1'⟩) <;> linarith

public theorem lexXY_total_of_xy_ne {p q : Point3} (hne : p 0 ≠ q 0 ∨ p 1 ≠ q 1) :
    LexXY p q ∨ LexXY q p := by
  rcases lt_trichotomy (p 0) (q 0) with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · have h1 : p 1 ≠ q 1 := hne.resolve_left (not_not.mpr heq)
    rcases lt_or_gt_of_ne h1 with hlt1 | hgt1
    · exact Or.inl (Or.inr ⟨heq, hlt1⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hgt1⟩)
  · exact Or.inr (Or.inl hgt)

public theorem lexXY_xy_ne {p q : Point3} (h : LexXY p q) : p 0 ≠ q 0 ∨ p 1 ≠ q 1 := by
  rcases h with h0 | ⟨_, h1⟩
  · exact Or.inl h0.ne
  · exact Or.inr h1.ne

/-- Data for an active upper-envelope edge `b₁* ∩ b₂*` parameterized by
`(px + t * dx, py + t * dy)` with open active interval `(tLo, tHi)`. -/
public structure ActiveEdge where
  /-- First defining blue point of the active edge. -/
  b₁ : Point3
  /-- Second defining blue point of the active edge. -/
  b₂ : Point3
  /-- Base `x`-coordinate on the projected intersection line `b₁* = b₂*`. -/
  px : ℝ
  /-- Base `y`-coordinate on the projected intersection line `b₁* = b₂*`. -/
  py : ℝ
  /-- Direction `x`-component along the projected intersection line. -/
  dx : ℝ
  /-- Direction `y`-component along the projected intersection line. -/
  dy : ℝ
  /-- Optional strict lower parameter endpoint of the open active segment. -/
  tLo : Option ℝ
  /-- Optional strict upper parameter endpoint of the open active segment. -/
  tHi : Option ℝ

/-- Canonical base point and direction for the 2D intersection line `p₁* = p₂*`. -/
@[expose]
public noncomputable def lineParam (p₁ p₂ : Point3) : ℝ × ℝ × ℝ × ℝ :=
  let dx0 := p₂ 0 - p₁ 0
  let dy0 := p₂ 1 - p₁ 1
  let s2 := dx0 * dx0 + dy0 * dy0
  let k := (p₂ 2 - p₁ 2) / s2
  (k * dx0, k * dy0, -dy0, dx0)

/-- Direction `x`-component of `lineParam p₁ p₂`. -/
public theorem lineParam_dx (p₁ p₂ : Point3) : (lineParam p₁ p₂).2.2.1 = -(p₂ 1 - p₁ 1) := rfl

/-- Direction `y`-component of `lineParam p₁ p₂`. -/
public theorem lineParam_dy (p₁ p₂ : Point3) : (lineParam p₁ p₂).2.2.2 = p₂ 0 - p₁ 0 := rfl

public theorem lineParam_eval_eq {p₁ p₂ : Point3} (hne : p₁ 0 ≠ p₂ 0 ∨ p₁ 1 ≠ p₂ 1) (t : ℝ) :
    let lp := lineParam p₁ p₂
    dualPlaneEval p₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) =
      dualPlaneEval p₂ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) := by
  set dx0 := p₂ 0 - p₁ 0
  set dy0 := p₂ 1 - p₁ 1
  set s2 := dx0 * dx0 + dy0 * dy0
  have hs2 : s2 ≠ 0 := by
    have hpos : 0 < s2 := by
      rcases hne with h | h
      · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr (sub_ne_zero.mpr h.symm))
          (mul_self_nonneg _)
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
          (mul_self_pos.mpr (sub_ne_zero.mpr h.symm))
    exact hpos.ne'
  simp only [lineParam, dualPlaneEval_eq]
  change p₁ 0 * ((p₂ 2 - p₁ 2) / s2 * dx0 + t * (-dy0)) +
      p₁ 1 * ((p₂ 2 - p₁ 2) / s2 * dy0 + t * dx0) - p₁ 2 =
      p₂ 0 * ((p₂ 2 - p₁ 2) / s2 * dx0 + t * (-dy0)) +
      p₂ 1 * ((p₂ 2 - p₁ 2) / s2 * dy0 + t * dx0) - p₂ 2
  field_simp [hs2]
  dsimp only [dx0, dy0, s2]
  ring

public theorem lineParam_surj {p₁ p₂ : Point3} (hne : p₁ 0 ≠ p₂ 0 ∨ p₁ 1 ≠ p₂ 1)
    {x y : ℝ} (heq : dualPlaneEval p₁ x y = dualPlaneEval p₂ x y) :
    ∃ t : ℝ, let lp := lineParam p₁ p₂
      x = lp.1 + t * lp.2.2.1 ∧ y = lp.2.1 + t * lp.2.2.2 := by
  set dx0 := p₂ 0 - p₁ 0
  set dy0 := p₂ 1 - p₁ 1
  set s2 := dx0 * dx0 + dy0 * dy0
  have hs2 : 0 < s2 := by
    rcases hne with h | h
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr (sub_ne_zero.mpr h.symm))
        (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
        (mul_self_pos.mpr (sub_ne_zero.mpr h.symm))
  have hlin : dx0 * x + dy0 * y = p₂ 2 - p₁ 2 := by
    simp only [dualPlaneEval_eq] at heq; dsimp only [dx0, dy0]; linarith
  refine ⟨(-dy0 * x + dx0 * y) / s2, ?_, ?_⟩
  · simp only [lineParam]
    change x = (p₂ 2 - p₁ 2) / s2 * dx0 + (-dy0 * x + dx0 * y) / s2 * (-dy0)
    field_simp [hs2.ne']
    dsimp only [s2]
    linear_combination dx0 * hlin
  · simp only [lineParam]
    change y = (p₂ 2 - p₁ 2) / s2 * dy0 + (-dy0 * x + dx0 * y) / s2 * dx0
    field_simp [hs2.ne']
    dsimp only [s2]
    linear_combination dy0 * hlin

/-- Step of filtering an ordered pair `(b₁, b₂)` against a point `w ∈ B`. -/
private noncomputable def edgeFilterStep (b₁ b₂ : Point3)
    (acc : Bool × Option ℝ × Option ℝ) (w : Point3) : Bool × Option ℝ × Option ℝ := by
  classical
  let dx0 := b₂ 0 - b₁ 0
  let dy0 := b₂ 1 - b₁ 1
  let s2 := dx0 * dx0 + dy0 * dy0
  let lp := lineParam b₁ b₂
  let aw := (w 0 - b₁ 0) * lp.2.2.1 + (w 1 - b₁ 1) * lp.2.2.2
  let cw := dualPlaneEval w lp.1 lp.2.1 - dualPlaneEval b₁ lp.1 lp.2.1
  exact
    if 0 < aw then (acc.1, acc.2.1, minOpt acc.2.2 (-cw / aw))
    else if aw < 0 then (acc.1, maxOpt acc.2.1 (-cw / aw), acc.2.2)
    else if 0 < cw then (false, acc.2.1, acc.2.2)
    else if cw = 0 then
      let lam := ((w 0 - b₁ 0) * dx0 + (w 1 - b₁ 1) * dy0) / s2
      if 0 ≤ lam ∧ lam ≤ 1 then acc else (false, acc.2.1, acc.2.2)
    else acc

private theorem foldl_edgeFilterStep_spec (b₁ b₂ : Point3) (_hlex : LexXY b₁ b₂)
    (ws : List Point3) (init : Bool × Option ℝ × Option ℝ) :
    let res := ws.foldl (edgeFilterStep b₁ b₂) init
    let dx0 := b₂ 0 - b₁ 0
    let dy0 := b₂ 1 - b₁ 1
    let s2 := dx0 * dx0 + dy0 * dy0
    let lp := lineParam b₁ b₂
    (res.1 = true ↔
      init.1 = true ∧
      ∀ w ∈ ws,
        let aw := (w 0 - b₁ 0) * lp.2.2.1 + (w 1 - b₁ 1) * lp.2.2.2
        let cw := dualPlaneEval w lp.1 lp.2.1 - dualPlaneEval b₁ lp.1 lp.2.1
        aw = 0 →
          cw ≤ 0 ∧
          (cw = 0 →
            let lam := ((w 0 - b₁ 0) * dx0 + (w 1 - b₁ 1) * dy0) / s2
            0 ≤ lam ∧ lam ≤ 1)) ∧
    (∀ t : ℝ, InOpenOpt res.2.1 res.2.2 t ↔
      InOpenOpt init.2.1 init.2.2 t ∧
      ∀ w ∈ ws,
        let aw := (w 0 - b₁ 0) * lp.2.2.1 + (w 1 - b₁ 1) * lp.2.2.2
        aw ≠ 0 →
          dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) <
            dualPlaneEval b₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2)) ∧
    (∀ t : ℝ, InClosedOpt res.2.1 res.2.2 t ↔
      InClosedOpt init.2.1 init.2.2 t ∧
      ∀ w ∈ ws,
        let aw := (w 0 - b₁ 0) * lp.2.2.1 + (w 1 - b₁ 1) * lp.2.2.2
        aw ≠ 0 →
          dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤
            dualPlaneEval b₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2)) := by
  classical
  induction ws generalizing init with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons]
    have hrec := ih (edgeFilterStep b₁ b₂ init w)
    set dx0 := b₂ 0 - b₁ 0
    set dy0 := b₂ 1 - b₁ 1
    set s2 := dx0 * dx0 + dy0 * dy0
    set lp := lineParam b₁ b₂
    set aw := (w 0 - b₁ 0) * lp.2.2.1 + (w 1 - b₁ 1) * lp.2.2.2
    set cw := dualPlaneEval w lp.1 lp.2.1 - dualPlaneEval b₁ lp.1 lp.2.1
    have hdiff : ∀ t : ℝ,
        dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) -
          dualPlaneEval b₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) =
        cw + t * aw := by
      intro t; simp only [cw, aw, dualPlaneEval_eq]; ring
    have hstep_def : edgeFilterStep b₁ b₂ init w =
        if 0 < aw then (init.1, init.2.1, minOpt init.2.2 (-cw / aw))
        else if aw < 0 then (init.1, maxOpt init.2.1 (-cw / aw), init.2.2)
        else if 0 < cw then (false, init.2.1, init.2.2)
        else if cw = 0 then
          if 0 ≤ ((w 0 - b₁ 0) * dx0 + (w 1 - b₁ 1) * dy0) / s2 ∧
              ((w 0 - b₁ 0) * dx0 + (w 1 - b₁ 1) * dy0) / s2 ≤ 1
          then init else (false, init.2.1, init.2.2)
        else init := rfl
    have hstep_ok : (edgeFilterStep b₁ b₂ init w).1 = true ↔
        init.1 = true ∧
        (aw = 0 → cw ≤ 0 ∧
          (cw = 0 →
            let lam := ((w 0 - b₁ 0) * dx0 + (w 1 - b₁ 1) * dy0) / s2
            0 ≤ lam ∧ lam ≤ 1)) := by
      rw [hstep_def]
      split_ifs with h1 h2 h3 h4 h5
      · simp [h1.ne']
      · simp [h2.ne]
      · simp only [false_iff, not_and]
        intro _ h; have := (h (by linarith)).1; linarith
      · simp [h4, h5]
      · simp only [false_iff, not_and]
        intro _ h; exact h5 ((h (by linarith)).2 h4)
      · have hcw_le : cw ≤ 0 := not_lt.mp h3
        simp [hcw_le, h4]
    have hstep_open : ∀ t : ℝ,
        InOpenOpt (edgeFilterStep b₁ b₂ init w).2.1 (edgeFilterStep b₁ b₂ init w).2.2 t ↔
        InOpenOpt init.2.1 init.2.2 t ∧
          (aw ≠ 0 →
            dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) <
              dualPlaneEval b₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2)) := by
      intro t
      rw [hstep_def]
      split_ifs with h1 h2 h3 h4 h5
      · rw [inOpenOpt_minOpt]
        have hiff : t < -cw / aw ↔
            dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) <
              dualPlaneEval b₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) := by
          rw [lt_div_iff₀ h1,
            show (dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) <
              dualPlaneEval b₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2)) ↔
              dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) -
              dualPlaneEval b₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) < 0 from
                sub_lt_zero.symm, hdiff t]
          constructor <;> intro h <;> linarith
        simp [h1.ne', hiff]
      · rw [inOpenOpt_maxOpt]
        have hiff : -cw / aw < t ↔
            dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) <
              dualPlaneEval b₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) := by
          rw [div_lt_iff_of_neg h2,
            show (dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) <
              dualPlaneEval b₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2)) ↔
              dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) -
              dualPlaneEval b₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) < 0 from
                sub_lt_zero.symm, hdiff t]
          constructor <;> intro h <;> linarith
        simp [h2.ne, hiff]
      · have haw0 : aw = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        simp [haw0]
      · have haw0 : aw = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        simp [haw0]
      · have haw0 : aw = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        simp [haw0]
      · have haw0 : aw = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        simp [haw0]
    have hstep_closed : ∀ t : ℝ,
        InClosedOpt (edgeFilterStep b₁ b₂ init w).2.1 (edgeFilterStep b₁ b₂ init w).2.2 t ↔
        InClosedOpt init.2.1 init.2.2 t ∧
          (aw ≠ 0 →
            dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤
              dualPlaneEval b₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2)) := by
      intro t
      rw [hstep_def]
      split_ifs with h1 h2 h3 h4 h5
      · rw [inClosedOpt_minOpt]
        have hiff : t ≤ -cw / aw ↔
            dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤
              dualPlaneEval b₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) := by
          rw [le_div_iff₀ h1,
            show (dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤
              dualPlaneEval b₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2)) ↔
              dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) -
              dualPlaneEval b₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤ 0 from
                sub_nonpos.symm, hdiff t]
          constructor <;> intro h <;> linarith
        simp [h1.ne', hiff]
      · rw [inClosedOpt_maxOpt]
        have hiff : -cw / aw ≤ t ↔
            dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤
              dualPlaneEval b₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) := by
          rw [div_le_iff_of_neg h2,
            show (dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤
              dualPlaneEval b₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2)) ↔
              dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) -
              dualPlaneEval b₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤ 0 from
                sub_nonpos.symm, hdiff t]
          constructor <;> intro h <;> linarith
        simp [h2.ne, hiff]
      · have haw0 : aw = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        simp [haw0]
      · have haw0 : aw = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        simp [haw0]
      · have haw0 : aw = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        simp [haw0]
      · have haw0 : aw = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
        simp [haw0]
    refine ⟨?_, ?_, ?_⟩
    · rw [hrec.1, hstep_ok]; simp only [List.mem_cons, forall_eq_or_imp]; tauto
    · intro t; rw [hrec.2.1 t, hstep_open t]; simp only [List.mem_cons, forall_eq_or_imp]; tauto
    · intro t; rw [hrec.2.2 t, hstep_closed t]; simp only [List.mem_cons, forall_eq_or_imp]; tauto

/-- Test one pair `(b₁, b₂)` for being an active upper-envelope edge in `O(|B|)` ticks. -/
private noncomputable def checkActiveEdgeT (B : List Point3) (b₁ b₂ : Point3) :
    TimeM ℕ (List ActiveEdge) := by
  classical
  exact if LexXY b₁ b₂ then do
    let res ← foldlT (fun acc w ↦ stepT 1 (edgeFilterStep b₁ b₂ acc w)) (true, none, none) B
    TimeM.tick 1
    let lp := lineParam b₁ b₂
    if res.1 && openOptNonempty res.2.1 res.2.2 then
      pure [⟨b₁, b₂, lp.1, lp.2.1, lp.2.2.1, lp.2.2.2, res.2.1, res.2.2⟩]
    else
      pure []
  else stepT 1 []

/-- Extract all active edges of `U(B*)` in `O(|B|³)` ticks. -/
public noncomputable def activeEdgesT (B : List Point3) : TimeM ℕ (List ActiveEdge) :=
  flatMapT (fun b₁ ↦ flatMapT (fun b₂ ↦ checkActiveEdgeT B b₁ b₂) B) B

private theorem length_flatMap_le {α β : Type} (xs : List α) (f : α → List β) (K : ℕ)
    (hK : ∀ x, (f x).length ≤ K) : (xs.flatMap f).length ≤ xs.length * K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := hK x; omega

public theorem time_activeEdgesT_le (B : List Point3) :
    (activeEdgesT B).time ≤ 10 * B.length ^ 3 + 10 := by
  classical
  unfold activeEdgesT
  have hcheck_t : ∀ b₁ b₂, (checkActiveEdgeT B b₁ b₂).time ≤ 2 * B.length + 3 := by
    intro b₁ b₂
    unfold checkActiveEdgeT
    split_ifs
    · simp only [TimeM.time_bind, TimeM.time_tick]
      have hf := time_foldlT_le (fun acc w ↦ stepT 1 (edgeFilterStep b₁ b₂ acc w)) 1
        (fun _ _ ↦ by simp [time_stepT]) (true, none, none) B
      have hif : ∀ (c : Bool) (xs : List ActiveEdge),
          (if c then (pure xs : TimeM ℕ (List ActiveEdge)) else pure []).time = 0 := by
        intro c xs; cases c <;> simp
      rw [hif]; omega
    · simp
  have hcheck_l : ∀ b₁ b₂, (checkActiveEdgeT B b₁ b₂).ret.length ≤ 1 := by
    intro b₁ b₂
    unfold checkActiveEdgeT
    split_ifs
    · simp only [TimeM.ret_bind]
      split_ifs <;> simp
    · simp
  have hinner_t : ∀ b₁,
      (flatMapT (fun b₂ ↦ checkActiveEdgeT B b₁ b₂) B).time ≤
        B.length * (2 * B.length + 5) + 1 := by
    intro b₁
    have h := time_flatMapT_le _ (2 * B.length + 3) 1 (hcheck_t b₁) (hcheck_l b₁) B
    nlinarith
  have hinner_l : ∀ b₁,
      (flatMapT (fun b₂ ↦ checkActiveEdgeT B b₁ b₂) B).ret.length ≤ B.length := by
    intro b₁; rw [ret_flatMapT]
    have h := length_flatMap_le B _ 1 (hcheck_l b₁)
    omega
  have houter := time_flatMapT_le _ (B.length * (2 * B.length + 5) + 1) B.length
    hinner_t hinner_l B
  have h1 : B.length ≤ B.length ^ 3 + 1 := by
    rcases eq_or_ne B.length 0 with h0 | hne
    · rw [h0]; omega
    · exact (Nat.le_self_pow (by decide : 3 ≠ 0) B.length).trans (Nat.le_succ _)
  have h2 : B.length ^ 2 ≤ B.length ^ 3 + 1 := by
    rcases eq_or_ne B.length 0 with h0 | hne
    · rw [h0]; omega
    · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hne) (by decide : 2 ≤ 3)).trans
        (Nat.le_succ _)
  nlinarith

/-- Every edge returned by `activeEdgesT B` corresponds to a genuine adjacency in
`upperEnvelopeGraph B.toFinset`, hence `(activeEdgesT B).ret.length ≤ 3 * B.length`. -/
public theorem activeEdgesT_sound_and_len {B : List Point3} (hB : B.Nodup) :
    (∀ e ∈ (activeEdgesT B).ret,
      e.b₁ ∈ B ∧ e.b₂ ∈ B ∧ LexXY e.b₁ e.b₂ ∧
      e.px = (lineParam e.b₁ e.b₂).1 ∧ e.py = (lineParam e.b₁ e.b₂).2.1 ∧
      e.dx = (lineParam e.b₁ e.b₂).2.2.1 ∧ e.dy = (lineParam e.b₁ e.b₂).2.2.2 ∧
      ∃ (hb₁ : IsStrictFace B.toFinset e.b₁) (hb₂ : IsStrictFace B.toFinset e.b₂),
        (upperEnvelopeGraph B.toFinset).Adj ⟨e.b₁, hb₁⟩ ⟨e.b₂, hb₂⟩) ∧
    (activeEdgesT B).ret.length ≤ 3 * B.length := by
  classical
  have hmem_edge : ∀ e ∈ (activeEdgesT B).ret,
      e.b₁ ∈ B ∧ e.b₂ ∈ B ∧ LexXY e.b₁ e.b₂ ∧
      e.px = (lineParam e.b₁ e.b₂).1 ∧ e.py = (lineParam e.b₁ e.b₂).2.1 ∧
      e.dx = (lineParam e.b₁ e.b₂).2.2.1 ∧ e.dy = (lineParam e.b₁ e.b₂).2.2.2 ∧
      ∃ (hb₁ : IsStrictFace B.toFinset e.b₁) (hb₂ : IsStrictFace B.toFinset e.b₂),
        (upperEnvelopeGraph B.toFinset).Adj ⟨e.b₁, hb₁⟩ ⟨e.b₂, hb₂⟩ := by
    intro e he
    unfold activeEdgesT at he
    rw [ret_flatMapT, List.mem_flatMap] at he
    rcases he with ⟨b₁, hb₁B, he1⟩
    rw [ret_flatMapT, List.mem_flatMap] at he1
    rcases he1 with ⟨b₂, hb₂B, he2⟩
    unfold checkActiveEdgeT at he2
    split_ifs at he2 with hlex
    · simp only [TimeM.ret_bind, ret_foldlT, ret_stepT] at he2
      set res := B.foldl (edgeFilterStep b₁ b₂) (true, none, none)
      split_ifs at he2 with hcond
      · simp only [TimeM.ret_pure, List.mem_singleton] at he2
        subst he2
        simp only [Bool.and_eq_true] at hcond
        have hspec := foldl_edgeFilterStep_spec b₁ b₂ hlex B (true, none, none)
        have hok := hspec.1.mp hcond.1
        rcases (openOptNonempty_eq_true_iff res.2.1 res.2.2).mp hcond.2 with ⟨t₀, ht₀⟩
        have hopen := (hspec.2.1 t₀).mp ht₀
        set lp := lineParam b₁ b₂
        set x₀ := lp.1 + t₀ * lp.2.2.1
        set y₀ := lp.2.1 + t₀ * lp.2.2.2
        set dx0 := b₂ 0 - b₁ 0
        set dy0 := b₂ 1 - b₁ 1
        set s2 := dx0 * dx0 + dy0 * dy0
        have hs2 : 0 < s2 := by
          rcases lexXY_xy_ne hlex with h | h
          · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr (sub_ne_zero.mpr h.symm))
              (mul_self_nonneg _)
          · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
              (mul_self_pos.mpr (sub_ne_zero.mpr h.symm))
        have heq12 : dualPlaneEval b₁ x₀ y₀ = dualPlaneEval b₂ x₀ y₀ :=
          lineParam_eval_eq (lexXY_xy_ne hlex) t₀
        -- Classify every `w ∈ B` at `(x₀, y₀)`: either `w*(x₀, y₀) < b₁*(x₀, y₀)`, or `w*`
        -- coincides with `(1 - lam) b₁* + lam b₂*` everywhere with `lam ∈ [0, 1]`.
        have hclassify : ∀ w ∈ B,
            dualPlaneEval w x₀ y₀ < dualPlaneEval b₁ x₀ y₀ ∨
            (∃ lam : ℝ, 0 ≤ lam ∧ lam ≤ 1 ∧
              ∀ x y : ℝ, dualPlaneEval w x y =
                (1 - lam) * dualPlaneEval b₁ x y + lam * dualPlaneEval b₂ x y) := by
          intro w hwB
          set aw := (w 0 - b₁ 0) * lp.2.2.1 + (w 1 - b₁ 1) * lp.2.2.2
          set cw := dualPlaneEval w lp.1 lp.2.1 - dualPlaneEval b₁ lp.1 lp.2.1
          by_cases haw : aw ≠ 0
          · exact Or.inl (hopen.2 w hwB haw)
          · push Not at haw
            have hcw := hok.2 w hwB haw
            have hval_eq : dualPlaneEval w x₀ y₀ - dualPlaneEval b₁ x₀ y₀ = cw := by
              have h1 : dualPlaneEval w x₀ y₀ - dualPlaneEval b₁ x₀ y₀ = cw + t₀ * aw := by
                simp only [x₀, y₀, cw, aw, dualPlaneEval_eq]; ring
              rw [h1, haw, mul_zero, add_zero]
            rcases lt_or_eq_of_le hcw.1 with hlt | hcw0
            · exact Or.inl (by linarith)
            · right
              let lam := ((w 0 - b₁ 0) * dx0 + (w 1 - b₁ 1) * dy0) / s2
              have hlam := hcw.2 hcw0
              refine ⟨lam, hlam.1, hlam.2, fun x y ↦ ?_⟩
              have hwx : w 0 - b₁ 0 = lam * dx0 := by
                have hperp : (w 0 - b₁ 0) * (-dy0) + (w 1 - b₁ 1) * dx0 = 0 := haw
                dsimp only [lam, s2]
                rw [div_mul_eq_mul_div, eq_div_iff hs2.ne']
                linear_combination -dy0 * hperp
              have hwy : w 1 - b₁ 1 = lam * dy0 := by
                have hperp : (w 0 - b₁ 0) * (-dy0) + (w 1 - b₁ 1) * dx0 = 0 := haw
                dsimp only [lam, s2]
                rw [div_mul_eq_mul_div, eq_div_iff hs2.ne']
                linear_combination dx0 * hperp
              have hbase : dualPlaneEval w lp.1 lp.2.1 = dualPlaneEval b₁ lp.1 lp.2.1 :=
                sub_eq_zero.mp hcw0
              have hbase12 : dualPlaneEval b₁ lp.1 lp.2.1 = dualPlaneEval b₂ lp.1 lp.2.1 := by
                have h0 := lineParam_eval_eq (lexXY_xy_ne hlex) 0
                simpa using h0
              have hdiff_w : dualPlaneEval w x y - dualPlaneEval b₁ x y =
                  (w 0 - b₁ 0) * (x - lp.1) + (w 1 - b₁ 1) * (y - lp.2.1) := by
                have h1 : dualPlaneEval w x y - dualPlaneEval b₁ x y =
                    (dualPlaneEval w lp.1 lp.2.1 - dualPlaneEval b₁ lp.1 lp.2.1) +
                    (w 0 - b₁ 0) * (x - lp.1) + (w 1 - b₁ 1) * (y - lp.2.1) := by
                  simp only [dualPlaneEval_eq]; ring
                rw [h1, hbase, sub_self, zero_add]
              have hdiff_2 : dualPlaneEval b₂ x y - dualPlaneEval b₁ x y =
                  dx0 * (x - lp.1) + dy0 * (y - lp.2.1) := by
                have h1 : dualPlaneEval b₂ x y - dualPlaneEval b₁ x y =
                    (dualPlaneEval b₂ lp.1 lp.2.1 - dualPlaneEval b₁ lp.1 lp.2.1) +
                    dx0 * (x - lp.1) + dy0 * (y - lp.2.1) := by
                  simp only [dx0, dy0, dualPlaneEval_eq]; ring
                rw [h1, hbase12, sub_self, zero_add]
              rw [hwx, hwy] at hdiff_w
              linear_combination hdiff_w - lam * hdiff_2
        -- Helper: choose `δ > 0` small enough that all strict `w` stay below `b₁` / `b₂` when
        -- moving `± δ * (dx0, dy0)` from `(x₀, y₀)`.
        let Bstrict := B.toFinset.filter (fun w ↦ dualPlaneEval w x₀ y₀ < dualPlaneEval b₁ x₀ y₀)
        let delOf : Point3 → ℝ := fun w ↦
          (dualPlaneEval b₁ x₀ y₀ - dualPlaneEval w x₀ y₀) /
            (2 * (|(w 0 - b₁ 0) * dx0 + (w 1 - b₁ 1) * dy0| +
              |(w 0 - b₂ 0) * dx0 + (w 1 - b₂ 1) * dy0| + 1))
        let δ : ℝ := if h : Bstrict.Nonempty then (Bstrict.image delOf).min' (h.image _) else 1
        have hδ_pos : 0 < δ := by
          dsimp only [δ]
          split_ifs with h
          · rcases Finset.mem_image.mp (Finset.min'_mem (Bstrict.image delOf) (h.image delOf)) with
              ⟨w, hw, heq⟩
            rw [← heq]
            have hlt := (Finset.mem_filter.mp hw).2
            dsimp only [delOf]; positivity
          · norm_num
        have hne12 : b₁ ≠ b₂ := fun h ↦ (lexXY_asymm hlex) (h ▸ hlex)
        -- Step `- δ * (dx0, dy0)` to prove `IsStrictFace B.toFinset b₁`.
        have hsf1 : IsStrictFace B.toFinset b₁ := by
          refine ⟨List.mem_toFinset.mpr hb₁B, x₀ - δ * dx0, y₀ - δ * dy0, fun w hwB hwne ↦ ?_⟩
          have hwL : w ∈ B := List.mem_toFinset.mp hwB
          rcases hclassify w hwL with hlt | ⟨lam, hlam0, hlam1, hconv⟩
          · have hwS : w ∈ Bstrict := Finset.mem_filter.mpr ⟨hwB, hlt⟩
            have hneS : Bstrict.Nonempty := ⟨w, hwS⟩
            have hδ_le : δ ≤ delOf w := by
              simp only [δ, hneS, ↓reduceDIte]
              exact Finset.min'_le _ _ (Finset.mem_image_of_mem delOf hwS)
            set s := (w 0 - b₁ 0) * dx0 + (w 1 - b₁ 1) * dy0
            set den := |s| + |(w 0 - b₂ 0) * dx0 + (w 1 - b₂ 1) * dy0| + 1
            have hden_pos : 0 < den := by dsimp only [den]; positivity
            have hs_le : -s ≤ den := by
              dsimp only [den]; linarith [neg_le_abs s, abs_nonneg ((w 0 - b₂ 0) * dx0 +
                (w 1 - b₂ 1) * dy0)]
            have hprod : δ * den ≤ (dualPlaneEval b₁ x₀ y₀ - dualPlaneEval w x₀ y₀) / 2 := by
              calc δ * den ≤ delOf w * den := by gcongr
                _ = (dualPlaneEval b₁ x₀ y₀ - dualPlaneEval w x₀ y₀) / 2 := by
                    dsimp only [delOf, den, s]; field_simp [hden_pos.ne']
            have hexp : dualPlaneEval w (x₀ - δ * dx0) (y₀ - δ * dy0) -
                dualPlaneEval b₁ (x₀ - δ * dx0) (y₀ - δ * dy0) =
                (dualPlaneEval w x₀ y₀ - dualPlaneEval b₁ x₀ y₀) + δ * (-s) := by
              simp only [s, dualPlaneEval_eq]; ring
            nlinarith
          · have hlam_pos : 0 < lam := by
              refine lt_of_le_of_ne hlam0 (fun h0 ↦ hwne ?_)
              have h0' : lam = 0 := h0.symm
              have hall : ∀ x y : ℝ, dualPlaneEval w x y = dualPlaneEval b₁ x y := by
                intro x y; rw [hconv x y, h0']; ring
              have h00 := hall 0 0; have h10 := hall 1 0; have h01 := hall 0 1
              simp only [dualPlaneEval_eq] at h00 h10 h01
              apply point3_ext <;> linarith
            rw [hconv]
            have hstep2 : dualPlaneEval b₂ (x₀ - δ * dx0) (y₀ - δ * dy0) -
                dualPlaneEval b₁ (x₀ - δ * dx0) (y₀ - δ * dy0) = -(δ * s2) := by
              have h1 : dualPlaneEval b₂ (x₀ - δ * dx0) (y₀ - δ * dy0) -
                  dualPlaneEval b₁ (x₀ - δ * dx0) (y₀ - δ * dy0) =
                  (dualPlaneEval b₂ x₀ y₀ - dualPlaneEval b₁ x₀ y₀) - δ * s2 := by
                simp only [dx0, dy0, s2, dualPlaneEval_eq]; ring
              rw [h1, heq12, sub_self, zero_sub]
            have hprod : 0 < lam * (δ * s2) := mul_pos hlam_pos (mul_pos hδ_pos hs2)
            nlinarith
        -- Step `+ δ * (dx0, dy0)` to prove `IsStrictFace B.toFinset b₂`.
        have hsf2 : IsStrictFace B.toFinset b₂ := by
          refine ⟨List.mem_toFinset.mpr hb₂B, x₀ + δ * dx0, y₀ + δ * dy0, fun w hwB hwne ↦ ?_⟩
          have hwL : w ∈ B := List.mem_toFinset.mp hwB
          rcases hclassify w hwL with hlt | ⟨lam, hlam0, hlam1, hconv⟩
          · have hwS : w ∈ Bstrict := Finset.mem_filter.mpr ⟨hwB, hlt⟩
            have hneS : Bstrict.Nonempty := ⟨w, hwS⟩
            have hδ_le : δ ≤ delOf w := by
              simp only [δ, hneS, ↓reduceDIte]
              exact Finset.min'_le _ _ (Finset.mem_image_of_mem delOf hwS)
            set s := (w 0 - b₂ 0) * dx0 + (w 1 - b₂ 1) * dy0
            set den := |(w 0 - b₁ 0) * dx0 + (w 1 - b₁ 1) * dy0| + |s| + 1
            have hden_pos : 0 < den := by dsimp only [den]; positivity
            have hs_le : s ≤ den := by
              dsimp only [den]; linarith [le_abs_self s, abs_nonneg ((w 0 - b₁ 0) * dx0 +
                (w 1 - b₁ 1) * dy0)]
            have hprod : δ * den ≤ (dualPlaneEval b₁ x₀ y₀ - dualPlaneEval w x₀ y₀) / 2 := by
              calc δ * den ≤ delOf w * den := by gcongr
                _ = (dualPlaneEval b₁ x₀ y₀ - dualPlaneEval w x₀ y₀) / 2 := by
                    dsimp only [delOf, den, s]; field_simp [hden_pos.ne']
            have hexp : dualPlaneEval w (x₀ + δ * dx0) (y₀ + δ * dy0) -
                dualPlaneEval b₂ (x₀ + δ * dx0) (y₀ + δ * dy0) =
                (dualPlaneEval w x₀ y₀ - dualPlaneEval b₁ x₀ y₀) + δ * s := by
              have h1 : dualPlaneEval w (x₀ + δ * dx0) (y₀ + δ * dy0) -
                  dualPlaneEval b₂ (x₀ + δ * dx0) (y₀ + δ * dy0) =
                  (dualPlaneEval w x₀ y₀ - dualPlaneEval b₂ x₀ y₀) + δ * s := by
                simp only [s, dualPlaneEval_eq]; ring
              rw [h1, ← heq12]
            nlinarith
          · have hlam_lt : lam < 1 := by
              refine lt_of_le_of_ne hlam1 (fun h1 ↦ hwne ?_)
              have hall : ∀ x y : ℝ, dualPlaneEval w x y = dualPlaneEval b₂ x y := by
                intro x y; rw [hconv x y, h1]; ring
              have h00 := hall 0 0; have h10 := hall 1 0; have h01 := hall 0 1
              simp only [dualPlaneEval_eq] at h00 h10 h01
              apply point3_ext <;> linarith
            rw [hconv]
            have hstep1 : dualPlaneEval b₁ (x₀ + δ * dx0) (y₀ + δ * dy0) -
                dualPlaneEval b₂ (x₀ + δ * dx0) (y₀ + δ * dy0) = -(δ * s2) := by
              have h1 : dualPlaneEval b₁ (x₀ + δ * dx0) (y₀ + δ * dy0) -
                  dualPlaneEval b₂ (x₀ + δ * dx0) (y₀ + δ * dy0) =
                  (dualPlaneEval b₁ x₀ y₀ - dualPlaneEval b₂ x₀ y₀) - δ * s2 := by
                simp only [dx0, dy0, s2, dualPlaneEval_eq]; ring
              rw [h1, heq12, sub_self, zero_sub]
            have hprod : 0 < (1 - lam) * (δ * s2) :=
              mul_pos (sub_pos.mpr hlam_lt) (mul_pos hδ_pos hs2)
            nlinarith
        refine ⟨hb₁B, hb₂B, hlex, rfl, rfl, rfl, rfl, hsf1, hsf2, ?_⟩
        refine ⟨fun h ↦ hne12 (congr_arg Subtype.val h), x₀, y₀, heq12, fun w hw1 hw2 ↦ ?_⟩
        have hwL : w.1 ∈ B := List.mem_toFinset.mp w.2.1
        rcases hclassify w.1 hwL with hlt | ⟨lam, hlam0, hlam1, hconv⟩
        · exact hlt
        · exfalso
          rcases w.2 with ⟨_, xw, yw, hw_strict⟩
          have h1 := hw_strict b₁ (List.mem_toFinset.mpr hb₁B) (fun h ↦ hw1 (Subtype.ext h.symm))
          have h2 := hw_strict b₂ (List.mem_toFinset.mpr hb₂B) (fun h ↦ hw2 (Subtype.ext h.symm))
          have hc := hconv xw yw
          rcases eq_or_lt_of_le hlam0 with h0 | hpos
          · rw [← h0] at hc; linarith
          · nlinarith [mul_nonneg (sub_nonneg.mpr hlam1) (sub_nonneg.mpr h1.le)]
      · simp at he2
    · simp at he2
  -- Prove `(activeEdgesT B).ret.length ≤ 3 * B.length` via injection into `edgeSet`.
  refine ⟨hmem_edge, ?_⟩
  -- First, `(activeEdgesT B).ret` maps injectively to ordered pairs `(e.b₁, e.b₂)` without
  -- duplicates.
  have hpair_nodup : ((activeEdgesT B).ret.map (fun e ↦ (e.b₁, e.b₂))).Nodup := by
    unfold activeEdgesT
    rw [ret_flatMapT, List.map_flatMap]
    have hinner_sub : ∀ b₁,
        ((flatMapT (fun b₂ ↦ checkActiveEdgeT B b₁ b₂) B).ret.map (fun e ↦ (e.b₁, e.b₂))).Nodup ∧
        ∀ p ∈ (flatMapT (fun b₂ ↦ checkActiveEdgeT B b₁ b₂) B).ret.map (fun e ↦ (e.b₁, e.b₂)),
          p.1 = b₁ := by
      intro b₁
      rw [ret_flatMapT, List.map_flatMap]
      have hcell : ∀ b₂,
          (((checkActiveEdgeT B b₁ b₂).ret.map (fun e ↦ (e.b₁, e.b₂))) = [(b₁, b₂)] ∨
            ((checkActiveEdgeT B b₁ b₂).ret.map (fun e ↦ (e.b₁, e.b₂))) = []) := by
        intro b₂; unfold checkActiveEdgeT
        split_ifs
        · simp only [TimeM.ret_bind]; split_ifs <;> simp
        · simp
      constructor
      · refine List.nodup_flatMap.mpr ⟨fun b₂ _ ↦ ?_, ?_⟩
        · rcases hcell b₂ with h | h <;> rw [h] <;> simp
        · exact hB.imp_of_mem fun {a b} _ _ hab ↦ by
            intro x hxa hxb
            dsimp only at hxa hxb
            rcases hcell a with ha | ha <;> rw [ha] at hxa
            · rcases hcell b with hb | hb <;> rw [hb] at hxb
              · simp only [List.mem_singleton] at hxa hxb
                exact hab (congr_arg Prod.snd (hxa.symm.trans hxb))
              · simp at hxb
            · simp at hxa
      · intro p hp
        rcases List.mem_flatMap.mp hp with ⟨b₂, _, hpb⟩
        rcases hcell b₂ with h | h <;> rw [h] at hpb
        · simp only [List.mem_singleton] at hpb; rw [hpb]
        · simp at hpb
    refine List.nodup_flatMap.mpr ⟨fun b₁ _ ↦ (hinner_sub b₁).1, ?_⟩
    exact hB.imp_of_mem fun {a b} _ _ hab ↦ by
      intro x hxa hxb
      exact hab (((hinner_sub a).2 x hxa).symm.trans ((hinner_sub b).2 x hxb))
  let G := upperEnvelopeGraph B.toFinset
  let EFin : Finset (Point3 × Point3) := ((activeEdgesT B).ret.map (fun e ↦ (e.b₁, e.b₂))).toFinset
  have hcard_eq : (activeEdgesT B).ret.length = EFin.card := by
    rw [List.toFinset_card_of_nodup hpair_nodup, List.length_map]
  have hEFin_sub : ∀ p ∈ EFin,
      ∃ (hb₁ : IsStrictFace B.toFinset p.1) (hb₂ : IsStrictFace B.toFinset p.2),
        LexXY p.1 p.2 ∧ G.Adj ⟨p.1, hb₁⟩ ⟨p.2, hb₂⟩ := by
    intro p hp
    rcases List.mem_map.mp (List.mem_toFinset.mp hp) with ⟨e, he, rfl⟩
    rcases hmem_edge e he with ⟨_, _, hlex, _, _, _, _, hb₁, hb₂, hadj⟩
    exact ⟨hb₁, hb₂, hlex, hadj⟩
  -- Injection `EFin → G.edgeSet`.
  let φ : { p // p ∈ EFin } → { e // e ∈ G.edgeSet } := fun p ↦
    let h := hEFin_sub p.1 p.2
    ⟨s(⟨p.1.1, h.choose⟩, ⟨p.1.2, h.choose_spec.choose⟩), h.choose_spec.choose_spec.2⟩
  have hφ_inj : Function.Injective φ := by
    rintro ⟨p, hp⟩ ⟨q, hq⟩ hEq
    have hsym := congr_arg Subtype.val hEq
    dsimp only [φ] at hsym
    have hp_lex := (hEFin_sub p hp).choose_spec.choose_spec.1
    have hq_lex := (hEFin_sub q hq).choose_spec.choose_spec.1
    rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · apply Subtype.ext; apply Prod.ext
      · exact congr_arg Subtype.val h1
      · exact congr_arg Subtype.val h2
    · exfalso
      have h1' : p.1 = q.2 := congr_arg Subtype.val h1
      have h2' : p.2 = q.1 := congr_arg Subtype.val h2
      rw [h1', h2'] at hp_lex
      exact lexXY_asymm hq_lex hp_lex
  have hfinE : G.edgeSet.Finite := by
    have hfinV : Finite (StrictFace B.toFinset) :=
      (B.toFinset.finite_toSet.subset
        (show { x | IsStrictFace B.toFinset x } ⊆ (B.toFinset : Set Point3) from
          fun _ hb ↦ hb.1)).to_subtype
    exact Set.toFinite G.edgeSet
  have hfinE_sub : Finite { e // e ∈ G.edgeSet } := hfinE.to_subtype
  have hle_card : Nat.card { p // p ∈ EFin } ≤ Nat.card { e // e ∈ G.edgeSet } :=
    Nat.card_le_card_of_injective φ hφ_inj
  have h1 : Nat.card { p // p ∈ EFin } = EFin.card := by simp
  have h2 : Nat.card { e // e ∈ G.edgeSet } = G.edgeSet.ncard :=
    (Set.ncard_def G.edgeSet).symm
  have h3 := card_upperEnvelopeGraph_edges_le B.toFinset
  have h4 : B.toFinset.card = B.length := List.toFinset_card_of_nodup hB
  dsimp only [G] at h2 hle_card
  omega

/-- Completeness of `activeEdgesT B`: every edge `(u, v)` of `upperEnvelopeGraph B.toFinset`
with `LexXY u.1 v.1` appears in `(activeEdgesT B).ret`, with exact open/closed interval specs. -/
public theorem activeEdgesT_complete {B : List Point3} {u v : StrictFace B.toFinset}
    (hadj : (upperEnvelopeGraph B.toFinset).Adj u v) (hlex : LexXY u.1 v.1) :
    ∃ e ∈ (activeEdgesT B).ret,
      e.b₁ = u.1 ∧ e.b₂ = v.1 ∧
      e.px = (lineParam u.1 v.1).1 ∧ e.py = (lineParam u.1 v.1).2.1 ∧
      e.dx = (lineParam u.1 v.1).2.2.1 ∧ e.dy = (lineParam u.1 v.1).2.2.2 ∧
      (∀ t : ℝ, InOpenOpt e.tLo e.tHi t ↔
        ∀ w ∈ B,
          let lp := lineParam u.1 v.1
          (w 0 - u.1 0) * lp.2.2.1 + (w 1 - u.1 1) * lp.2.2.2 ≠ 0 →
            dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) <
              dualPlaneEval u.1 (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2)) ∧
      (∀ t : ℝ, InClosedOpt e.tLo e.tHi t ↔
        ∀ w ∈ B,
          let lp := lineParam u.1 v.1
          (w 0 - u.1 0) * lp.2.2.1 + (w 1 - u.1 1) * lp.2.2.2 ≠ 0 →
            dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤
              dualPlaneEval u.1 (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2)) := by
  classical
  have huB : u.1 ∈ B := List.mem_toFinset.mp u.2.1
  have hvB : v.1 ∈ B := List.mem_toFinset.mp v.2.1
  rcases hadj with ⟨huv_ne, x₀, y₀, heq0, hlt0⟩
  rcases lineParam_surj (lexXY_xy_ne hlex) heq0 with ⟨t₀, hx₀, hy₀⟩
  set lp := lineParam u.1 v.1
  set dx0 := v.1 0 - u.1 0
  set dy0 := v.1 1 - u.1 1
  set s2 := dx0 * dx0 + dy0 * dy0
  have hs2 : 0 < s2 := by
    rcases lexXY_xy_ne hlex with h | h
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.mpr (sub_ne_zero.mpr h.symm))
        (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _)
        (mul_self_pos.mpr (sub_ne_zero.mpr h.symm))
  -- Find `ε > 0` such that on `(t₀ - ε, t₀ + ε)` every strict face `w ∉ {u, v}` stays strictly
  -- below `u* = v*`.
  let others := B.toFinset.filter (fun w ↦
    ∃ hsf : IsStrictFace B.toFinset w, (⟨w, hsf⟩ : StrictFace B.toFinset) ≠ u ∧
      (⟨w, hsf⟩ : StrictFace B.toFinset) ≠ v)
  let epsOf : Point3 → ℝ := fun w ↦
    (dualPlaneEval u.1 x₀ y₀ - dualPlaneEval w x₀ y₀) /
      (2 * (|(w 0 - u.1 0) * lp.2.2.1 + (w 1 - u.1 1) * lp.2.2.2| + 1))
  let ε : ℝ := if h : others.Nonempty then (others.image epsOf).min' (h.image _) else 1
  have hε_pos : 0 < ε := by
    dsimp only [ε]
    split_ifs with h
    · rcases Finset.mem_image.mp (Finset.min'_mem (others.image epsOf) (h.image epsOf)) with
        ⟨w, hw, heq⟩
      rw [← heq]
      rcases (Finset.mem_filter.mp hw).2 with ⟨hsf, hwu, hwv⟩
      have hlt := hlt0 ⟨w, hsf⟩ hwu hwv
      dsimp only [epsOf]; positivity
    · norm_num
  -- Every `w ∈ B` satisfies `w*(lp(t)) ≤ u*(lp(t))` for ALL `t ∈ (t₀ - ε, t₀ + ε)`.
  have hle_nbhd : ∀ t : ℝ, |t - t₀| < ε → ∀ w ∈ B,
      dualPlaneEval w (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤
        dualPlaneEval u.1 (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) := by
    intro t ht w hwB
    have hBne : B.toFinset.Nonempty := ⟨u.1, u.2.1⟩
    rcases exists_strictFace_mem_cell hBne (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) with
      ⟨wStar, hwStar⟩
    refine (hwStar w (List.mem_toFinset.mpr hwB)).trans ?_
    by_cases h1 : wStar = u
    · rw [h1]
    · by_cases h2 : wStar = v
      · rw [h2, ← lineParam_eval_eq (lexXY_xy_ne hlex) t]
      · have hwO : wStar.1 ∈ others := Finset.mem_filter.mpr ⟨wStar.2.1, wStar.2, h1, h2⟩
        have hneO : others.Nonempty := ⟨wStar.1, hwO⟩
        have hε_le : ε ≤ epsOf wStar.1 := by
          simp only [ε, hneO, ↓reduceDIte]
          exact Finset.min'_le _ _ (Finset.mem_image_of_mem epsOf hwO)
        have hlt_w : dualPlaneEval wStar.1 x₀ y₀ < dualPlaneEval u.1 x₀ y₀ := hlt0 wStar h1 h2
        set s := (wStar.1 0 - u.1 0) * lp.2.2.1 + (wStar.1 1 - u.1 1) * lp.2.2.2
        have hpos' : (0 : ℝ) < |s| + 1 := by positivity
        have hprod : |t - t₀| * (|s| + 1) ≤
          (dualPlaneEval u.1 x₀ y₀ - dualPlaneEval wStar.1 x₀ y₀) / 2 := by
          calc |t - t₀| * (|s| + 1)
              ≤ epsOf wStar.1 * (|s| + 1) := by gcongr; exact ht.le.trans hε_le
            _ = (dualPlaneEval u.1 x₀ y₀ - dualPlaneEval wStar.1 x₀ y₀) / 2 := by
                dsimp only [epsOf, s]; field_simp [hpos'.ne']
        have hbound : (t - t₀) * s ≤ |t - t₀| * (|s| + 1) := by
          calc (t - t₀) * s ≤ |(t - t₀) * s| := le_abs_self _
            _ = |t - t₀| * |s| := abs_mul _ _
            _ ≤ |t - t₀| * (|s| + 1) := by gcongr; linarith
        have hexp : dualPlaneEval wStar.1 (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) -
            dualPlaneEval u.1 (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) =
            (dualPlaneEval wStar.1 x₀ y₀ - dualPlaneEval u.1 x₀ y₀) + (t - t₀) * s := by
          rw [hx₀, hy₀]; simp only [s, dualPlaneEval_eq]; ring
        linarith
  set res := B.foldl (edgeFilterStep u.1 v.1) (true, none, none)
  have hspec := foldl_edgeFilterStep_spec u.1 v.1 hlex B (true, none, none)
  have hok_true : res.1 = true := by
    rw [hspec.1]
    refine ⟨rfl, fun w hwB haw0 ↦ ?_⟩
    set cw := dualPlaneEval w lp.1 lp.2.1 - dualPlaneEval u.1 lp.1 lp.2.1
    have hval0 : dualPlaneEval w x₀ y₀ - dualPlaneEval u.1 x₀ y₀ = cw := by
      have h1 : dualPlaneEval w x₀ y₀ - dualPlaneEval u.1 x₀ y₀ =
          cw + t₀ * ((w 0 - u.1 0) * lp.2.2.1 + (w 1 - u.1 1) * lp.2.2.2) := by
        rw [hx₀, hy₀]; simp only [cw, dualPlaneEval_eq]; ring
      rw [h1, haw0, mul_zero, add_zero]
    have hcw_le : cw ≤ 0 := by
      have hle := hle_nbhd t₀ (by simp [hε_pos]) w hwB
      rw [← hx₀, ← hy₀] at hle; linarith
    refine ⟨hcw_le, fun hcw0 ↦ ?_⟩
    set lam := ((w 0 - u.1 0) * dx0 + (w 1 - u.1 1) * dy0) / s2
    have hwx : w 0 - u.1 0 = lam * dx0 := by
      have hperp : (w 0 - u.1 0) * (-dy0) + (w 1 - u.1 1) * dx0 = 0 := haw0
      dsimp only [lam, s2]
      rw [div_mul_eq_mul_div, eq_div_iff hs2.ne']
      linear_combination -dy0 * hperp
    have hwy : w 1 - u.1 1 = lam * dy0 := by
      have hperp : (w 0 - u.1 0) * (-dy0) + (w 1 - u.1 1) * dx0 = 0 := haw0
      dsimp only [lam, s2]
      rw [div_mul_eq_mul_div, eq_div_iff hs2.ne']
      linear_combination dx0 * hperp
    have hconv : ∀ x y : ℝ, dualPlaneEval w x y =
        (1 - lam) * dualPlaneEval u.1 x y + lam * dualPlaneEval v.1 x y := by
      intro x y
      have hbase : dualPlaneEval w lp.1 lp.2.1 = dualPlaneEval u.1 lp.1 lp.2.1 :=
        sub_eq_zero.mp hcw0
      have hbase12 : dualPlaneEval u.1 lp.1 lp.2.1 = dualPlaneEval v.1 lp.1 lp.2.1 := by
        have h0 := lineParam_eval_eq (lexXY_xy_ne hlex) 0
        simpa using h0
      have h1 : dualPlaneEval w x y - dualPlaneEval u.1 x y =
          (w 0 - u.1 0) * (x - lp.1) + (w 1 - u.1 1) * (y - lp.2.1) := by
        have h := show dualPlaneEval w x y - dualPlaneEval u.1 x y =
            (dualPlaneEval w lp.1 lp.2.1 - dualPlaneEval u.1 lp.1 lp.2.1) +
            (w 0 - u.1 0) * (x - lp.1) + (w 1 - u.1 1) * (y - lp.2.1) by
          simp only [dualPlaneEval_eq]; ring
        rw [h, hbase, sub_self, zero_add]
      have h2 : dualPlaneEval v.1 x y - dualPlaneEval u.1 x y =
          dx0 * (x - lp.1) + dy0 * (y - lp.2.1) := by
        have h := show dualPlaneEval v.1 x y - dualPlaneEval u.1 x y =
            (dualPlaneEval v.1 lp.1 lp.2.1 - dualPlaneEval u.1 lp.1 lp.2.1) +
            dx0 * (x - lp.1) + dy0 * (y - lp.2.1) by
          simp only [dx0, dy0, dualPlaneEval_eq]; ring
        rw [h, hbase12, sub_self, zero_add]
      rw [hwx, hwy] at h1; linear_combination h1 - lam * h2
    constructor
    · by_contra hneg; push Not at hneg
      rcases u.2 with ⟨_, xu, yu, hu_strict⟩
      have hlt_v := hu_strict v.1 v.2.1 (fun h ↦ huv_ne (Subtype.ext h.symm))
      have hle_w : dualPlaneEval w xu yu ≤ dualPlaneEval u.1 xu yu := by
        by_cases hw : w = u.1
        · rw [hw]
        · exact (hu_strict w (List.mem_toFinset.mpr hwB) hw).le
      have hc := hconv xu yu
      nlinarith
    · by_contra hgt; push Not at hgt
      rcases v.2 with ⟨_, xv, yv, hv_strict⟩
      have hlt_u := hv_strict u.1 u.2.1 (fun h ↦ huv_ne (Subtype.ext h))
      have hle_w : dualPlaneEval w xv yv ≤ dualPlaneEval v.1 xv yv := by
        by_cases hw : w = v.1
        · rw [hw]
        · exact (hv_strict w (List.mem_toFinset.mpr hwB) hw).le
      have hc := hconv xv yv
      nlinarith
  have ht0_in_open : InOpenOpt res.2.1 res.2.2 t₀ := by
    rw [hspec.2.1 t₀]
    refine ⟨⟨by simp, by simp⟩, fun w hwB haw_ne ↦ ?_⟩
    set aw := (w 0 - u.1 0) * lp.2.2.1 + (w 1 - u.1 1) * lp.2.2.2
    have hle0 := hle_nbhd t₀ (by simp [hε_pos]) w hwB
    refine lt_of_le_of_ne hle0 (fun heq_w ↦ ?_)
    let s : ℝ := if 0 < aw then ε / 2 else -(ε / 2)
    have hs_abs : |t₀ + s - t₀| < ε := by
      rw [add_sub_cancel_left]
      dsimp only [s]
      split_ifs
      · rw [abs_of_pos (by linarith)]; linarith
      · rw [abs_of_neg (by linarith)]; linarith
    have hle_s := hle_nbhd (t₀ + s) hs_abs w hwB
    have hexp : dualPlaneEval w (lp.1 + (t₀ + s) * lp.2.2.1) (lp.2.1 + (t₀ + s) * lp.2.2.2) -
        dualPlaneEval u.1 (lp.1 + (t₀ + s) * lp.2.2.1) (lp.2.1 + (t₀ + s) * lp.2.2.2) =
        (dualPlaneEval w (lp.1 + t₀ * lp.2.2.1) (lp.2.1 + t₀ * lp.2.2.2) -
          dualPlaneEval u.1 (lp.1 + t₀ * lp.2.2.1) (lp.2.1 + t₀ * lp.2.2.2)) + s * aw := by
      simp only [aw, dualPlaneEval_eq]; ring
    have hs_pos : 0 < s * aw := by
      dsimp only [s]; split_ifs with hpos
      · exact mul_pos (by linarith) hpos
      · have hneg : aw < 0 := lt_of_le_of_ne (not_lt.mp hpos) haw_ne
        exact mul_pos_of_neg_of_neg (by linarith) hneg
    linarith
  have hne_open : openOptNonempty res.2.1 res.2.2 = true :=
    (openOptNonempty_eq_true_iff res.2.1 res.2.2).mpr ⟨t₀, ht0_in_open⟩
  refine ⟨⟨u.1, v.1, lp.1, lp.2.1, lp.2.2.1, lp.2.2.2, res.2.1, res.2.2⟩, ?_,
    rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · unfold activeEdgesT
    rw [ret_flatMapT, List.mem_flatMap]
    refine ⟨u.1, huB, ?_⟩
    rw [ret_flatMapT, List.mem_flatMap]
    refine ⟨v.1, hvB, ?_⟩
    unfold checkActiveEdgeT
    simp only [hlex, ↓reduceIte, TimeM.ret_bind, ret_foldlT, ret_stepT]
    change _ ∈ (if res.1 && openOptNonempty res.2.1 res.2.2 then
      (pure [⟨u.1, v.1, lp.1, lp.2.1, lp.2.2.1, lp.2.2.2, res.2.1, res.2.2⟩] :
        TimeM ℕ (List ActiveEdge)) else pure []).ret
    simp [hok_true, hne_open]
  · intro t
    rw [hspec.2.1 t]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by simp, by simp⟩, h⟩⟩
  · intro t
    rw [hspec.2.2 t]
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨by simp, by simp⟩, h⟩⟩

/-! ## BRR Candidate Extraction (`O(|R|² * |B|)`) -/

/-- One fold step intersecting the feasible parameter interval along `r₁* ∩ r₂*` with `b* ≤ r₁*`. -/
public noncomputable def brrIntervalStep (r₁ r₂ : Point3)
    (acc : Bool × Option ℝ × Option ℝ) (b : Point3) : Bool × Option ℝ × Option ℝ := by
  classical
  let lp := lineParam r₁ r₂
  let ab := (b 0 - r₁ 0) * lp.2.2.1 + (b 1 - r₁ 1) * lp.2.2.2
  let cb := dualPlaneEval b lp.1 lp.2.1 - dualPlaneEval r₁ lp.1 lp.2.1
  exact
    if 0 < ab then (acc.1, acc.2.1, minOpt acc.2.2 (-cb / ab))
    else if ab < 0 then (acc.1, maxOpt acc.2.1 (-cb / ab), acc.2.2)
    else if 0 < cb then (false, acc.2.1, acc.2.2)
    else acc

public theorem foldl_brrIntervalStep_spec (r₁ r₂ : Point3)
    (bs : List Point3) (init : Bool × Option ℝ × Option ℝ) :
    let res := bs.foldl (brrIntervalStep r₁ r₂) init
    let lp := lineParam r₁ r₂
    (∀ t : ℝ, (res.1 = true ∧ InClosedOpt res.2.1 res.2.2 t) ↔
      (init.1 = true ∧ InClosedOpt init.2.1 init.2.2 t ∧
        ∀ b ∈ bs, dualPlaneEval b (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤
          dualPlaneEval r₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2))) ∧
    (∀ b ∈ bs,
      let ab := (b 0 - r₁ 0) * lp.2.2.1 + (b 1 - r₁ 1) * lp.2.2.2
      let cb := dualPlaneEval b lp.1 lp.2.1 - dualPlaneEval r₁ lp.1 lp.2.1
      (0 < ab → ∃ hi, res.2.2 = some hi ∧ hi ≤ -cb / ab) ∧
      (ab < 0 → ∃ lo, res.2.1 = some lo ∧ -cb / ab ≤ lo)) := by
  classical
  have hmono : ∀ (xs : List Point3) (st : Bool × Option ℝ × Option ℝ),
      let r := xs.foldl (brrIntervalStep r₁ r₂) st
      (∀ lo, st.2.1 = some lo → ∃ lo', r.2.1 = some lo' ∧ lo ≤ lo') ∧
      (∀ hi, st.2.2 = some hi → ∃ hi', r.2.2 = some hi' ∧ hi' ≤ hi) := by
    intro xs
    induction xs with
    | nil => intro st; exact ⟨fun lo h ↦ ⟨lo, h, le_rfl⟩, fun hi h ↦ ⟨hi, h, le_rfl⟩⟩
    | cons b xs ih =>
      intro st; simp only [List.foldl_cons]
      have hrec := ih (brrIntervalStep r₁ r₂ st b)
      constructor
      · intro lo hlo
        have hstep : ∃ lo1, (brrIntervalStep r₁ r₂ st b).2.1 = some lo1 ∧ lo ≤ lo1 := by
          unfold brrIntervalStep; dsimp only
          split_ifs
          · exact ⟨lo, hlo, le_rfl⟩
          · simp only [maxOpt, hlo]; exact ⟨max lo _, rfl, le_max_left _ _⟩
          · exact ⟨lo, hlo, le_rfl⟩
          · exact ⟨lo, hlo, le_rfl⟩
        rcases hstep with ⟨lo1, hlo1, hle1⟩
        rcases hrec.1 lo1 hlo1 with ⟨lo', hlo', hle'⟩
        exact ⟨lo', hlo', hle1.trans hle'⟩
      · intro hi hhi
        have hstep : ∃ hi1, (brrIntervalStep r₁ r₂ st b).2.2 = some hi1 ∧ hi1 ≤ hi := by
          unfold brrIntervalStep; dsimp only
          split_ifs
          · simp only [minOpt, hhi]; exact ⟨min hi _, rfl, min_le_left _ _⟩
          · exact ⟨hi, hhi, le_rfl⟩
          · exact ⟨hi, hhi, le_rfl⟩
          · exact ⟨hi, hhi, le_rfl⟩
        rcases hstep with ⟨hi1, hhi1, hle1⟩
        rcases hrec.2 hi1 hhi1 with ⟨hi', hhi', hle'⟩
        exact ⟨hi', hhi', hle'.trans hle1⟩
  induction bs generalizing init with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons]
    have hrec := ih (brrIntervalStep r₁ r₂ init b)
    set lp := lineParam r₁ r₂
    set ab := (b 0 - r₁ 0) * lp.2.2.1 + (b 1 - r₁ 1) * lp.2.2.2
    set cb := dualPlaneEval b lp.1 lp.2.1 - dualPlaneEval r₁ lp.1 lp.2.1
    have hdiff : ∀ t : ℝ,
        dualPlaneEval b (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) -
          dualPlaneEval r₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) =
        cb + t * ab := by
      intro t; simp only [cb, ab, dualPlaneEval_eq]; ring
    constructor
    · intro t
      rw [hrec.1 t]
      have hstep_def : brrIntervalStep r₁ r₂ init b =
          if 0 < ab then (init.1, init.2.1, minOpt init.2.2 (-cb / ab))
          else if ab < 0 then (init.1, maxOpt init.2.1 (-cb / ab), init.2.2)
          else if 0 < cb then (false, init.2.1, init.2.2)
          else init := rfl
      have hstep : ((brrIntervalStep r₁ r₂ init b).1 = true ∧
            InClosedOpt (brrIntervalStep r₁ r₂ init b).2.1 (brrIntervalStep r₁ r₂ init b).2.2 t) ↔
          (init.1 = true ∧ InClosedOpt init.2.1 init.2.2 t ∧
            dualPlaneEval b (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤
              dualPlaneEval r₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2)) := by
        rw [hstep_def]
        split_ifs with h1 h2 h3
        · rw [inClosedOpt_minOpt]
          have hiff : t ≤ -cb / ab ↔
              dualPlaneEval b (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤
                dualPlaneEval r₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) := by
            rw [le_div_iff₀ h1,
              show (dualPlaneEval b (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤
                dualPlaneEval r₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2)) ↔
                dualPlaneEval b (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) -
                dualPlaneEval r₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤ 0 from
                  sub_nonpos.symm, hdiff t]
            constructor <;> intro h <;> linarith
          rw [hiff]
        · rw [inClosedOpt_maxOpt]
          have hiff : -cb / ab ≤ t ↔
              dualPlaneEval b (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤
                dualPlaneEval r₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) := by
            rw [div_le_iff_of_neg h2,
              show (dualPlaneEval b (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤
                dualPlaneEval r₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2)) ↔
                dualPlaneEval b (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) -
                dualPlaneEval r₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤ 0 from
                  sub_nonpos.symm, hdiff t]
            constructor <;> intro h <;> linarith
          rw [hiff]
        · have hab0 : ab = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
          have hgt : dualPlaneEval r₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) <
              dualPlaneEval b (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) := by
            have := hdiff t; rw [hab0, mul_zero, add_zero] at this; linarith
          simp [not_le.mpr hgt]
        · have hab0 : ab = 0 := le_antisymm (not_lt.mp h1) (not_lt.mp h2)
          have hle : dualPlaneEval b (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) ≤
              dualPlaneEval r₁ (lp.1 + t * lp.2.2.1) (lp.2.1 + t * lp.2.2.2) := by
            have := hdiff t; rw [hab0, mul_zero, add_zero] at this; linarith [not_lt.mp h3]
          simp [hle]
      rw [← and_assoc, hstep]; simp only [List.mem_cons, forall_eq_or_imp]; tauto
    · intro b' hb'
      rcases List.mem_cons.mp hb' with rfl | hb'_tl
      · constructor
        · intro hpos
          have hhi1 : ∃ hi1, (brrIntervalStep r₁ r₂ init b').2.2 = some hi1 ∧ hi1 ≤ -cb / ab := by
            unfold brrIntervalStep
            dsimp only [lp, ab, cb] at *
            simp only [hpos, ↓reduceIte, minOpt]
            cases init.2.2 with
            | none => exact ⟨-cb / ab, rfl, le_rfl⟩
            | some a => exact ⟨min a (-cb / ab), rfl, min_le_right _ _⟩
          rcases hhi1 with ⟨hi1, hhi1, hle1⟩
          rcases (hmono bs _).2 hi1 hhi1 with ⟨hi', hhi', hle'⟩
          exact ⟨hi', hhi', hle'.trans hle1⟩
        · intro hneg
          have hlo1 : ∃ lo1, (brrIntervalStep r₁ r₂ init b').2.1 = some lo1 ∧ -cb / ab ≤ lo1 := by
            unfold brrIntervalStep
            dsimp only [lp, ab, cb] at *
            simp only [not_lt.mpr hneg.le, hneg, ↓reduceIte, maxOpt]
            cases init.2.1 with
            | none => exact ⟨-cb / ab, rfl, le_rfl⟩
            | some a => exact ⟨max a (-cb / ab), rfl, le_max_right _ _⟩
          rcases hlo1 with ⟨lo1, hlo1, hle1⟩
          rcases (hmono bs _).1 lo1 hlo1 with ⟨lo', hlo', hle'⟩
          exact ⟨lo', hlo', hle1.trans hle'⟩
      · exact hrec.2 b' hb'_tl

/-- Emit at most `2 * |R|²` BRR endpoint candidates in `O(|R|² * |B|)` ticks. -/
public noncomputable def brrCandidatesT (R B : List Point3) : TimeM ℕ (List (ℝ × ℝ)) := by
  classical
  exact flatMapT (fun r₁ ↦
    flatMapT (fun r₂ ↦
      if r₁ 0 ≠ r₂ 0 ∨ r₁ 1 ≠ r₂ 1 then do
        let res ← foldlT (fun acc b ↦ stepT 1 (brrIntervalStep r₁ r₂ acc b)) (true, none, none) B
        TimeM.tick 1
        let lp := lineParam r₁ r₂
        let ptsLo : List (ℝ × ℝ) := match res.2.1 with
          | some t => [(lp.1 + t * lp.2.2.1, lp.2.1 + t * lp.2.2.2)]
          | none => []
        let ptsHi : List (ℝ × ℝ) := match res.2.2 with
          | some t => [(lp.1 + t * lp.2.2.1, lp.2.1 + t * lp.2.2.2)]
          | none => []
        pure (ptsLo ++ ptsHi)
      else stepT 1 []) R) R

public theorem brrCandidatesT_len_and_time (R B : List Point3) :
    (brrCandidatesT R B).ret.length ≤ 2 * R.length ^ 2 ∧
    (brrCandidatesT R B).time ≤ 10 * (R.length + B.length) ^ 3 + 10 := by
  classical
  unfold brrCandidatesT
  let cellFn : Point3 → Point3 → TimeM ℕ (List (ℝ × ℝ)) := fun r₁ r₂ ↦
    if r₁ 0 ≠ r₂ 0 ∨ r₁ 1 ≠ r₂ 1 then do
      let res ← foldlT (fun acc b ↦ stepT 1 (brrIntervalStep r₁ r₂ acc b)) (true, none, none) B
      TimeM.tick 1
      let lp := lineParam r₁ r₂
      let ptsLo : List (ℝ × ℝ) := match res.2.1 with
        | some t => [(lp.1 + t * lp.2.2.1, lp.2.1 + t * lp.2.2.2)] | none => []
      let ptsHi : List (ℝ × ℝ) := match res.2.2 with
        | some t => [(lp.1 + t * lp.2.2.1, lp.2.1 + t * lp.2.2.2)] | none => []
      pure (ptsLo ++ ptsHi)
    else stepT 1 []
  have hcell_l : ∀ r₁ r₂, (cellFn r₁ r₂).ret.length ≤ 2 := by
    intro r₁ r₂
    dsimp only [cellFn]
    split_ifs
    · simp only [TimeM.ret_bind, TimeM.ret_pure, List.length_append]
      set res := (foldlT (fun acc b ↦ stepT 1 (brrIntervalStep r₁ r₂ acc b))
        (true, none, none) B).ret
      cases res.2.1 <;> cases res.2.2 <;> simp
    · simp
  have hcell_t : ∀ r₁ r₂, (cellFn r₁ r₂).time ≤ 2 * B.length + 3 := by
    intro r₁ r₂
    dsimp only [cellFn]
    split_ifs
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      have hf := time_foldlT_le (fun acc b ↦ stepT 1 (brrIntervalStep r₁ r₂ acc b)) 1
        (fun _ _ ↦ by simp [time_stepT]) (true, none, none) B
      omega
    · simp
  have hinner_l : ∀ r₁, (flatMapT (cellFn r₁) R).ret.length ≤ 2 * R.length := by
    intro r₁; rw [ret_flatMapT]
    have h := length_flatMap_le R _ 2 (hcell_l r₁)
    nlinarith
  have hinner_t : ∀ r₁, (flatMapT (cellFn r₁) R).time ≤ R.length * (2 * B.length + 6) + 1 := by
    intro r₁
    have h := time_flatMapT_le (cellFn r₁) (2 * B.length + 3) 2 (hcell_t r₁) (hcell_l r₁) R
    nlinarith
  change (flatMapT (fun r₁ ↦ flatMapT (cellFn r₁) R) R).ret.length ≤ _ ∧
    (flatMapT (fun r₁ ↦ flatMapT (cellFn r₁) R) R).time ≤ _
  constructor
  · rw [ret_flatMapT]
    have h := length_flatMap_le R _ (2 * R.length) hinner_l
    nlinarith
  · have houter := time_flatMapT_le (fun r₁ ↦ flatMapT (cellFn r₁) R)
      (R.length * (2 * B.length + 6) + 1) (2 * R.length) hinner_t hinner_l R
    set n := R.length + B.length
    have hR : R.length ≤ n := Nat.le_add_right _ _
    have hB : B.length ≤ n := Nat.le_add_left _ _
    have hR2 : R.length * R.length ≤ n ^ 2 := by nlinarith
    have hR2B : R.length * (R.length * B.length) ≤ n ^ 3 := by
      calc R.length * (R.length * B.length) = (R.length * R.length) * B.length := by ring
        _ ≤ n ^ 2 * n := Nat.mul_le_mul hR2 hB
        _ = n ^ 3 := by ring
    have hexp : R.length * (R.length * (2 * B.length + 6) + 1 + 2 * R.length + 1) + 1 =
        2 * (R.length * (R.length * B.length)) + 8 * (R.length * R.length) +
        2 * R.length + 1 := by ring
    have hbound : 2 * n ^ 3 + 8 * n ^ 2 + 2 * n + 1 ≤ 10 * n ^ 3 + 10 := by
      rcases eq_or_ne n 0 with hn | hne
      · rw [hn]; omega
      · rcases eq_or_ne n 1 with hn1 | hne1
        · rw [hn1]; omega
        · have hge2 : 2 ≤ n := by omega
          have hn2_3 : 2 * n ^ 2 ≤ n ^ 3 := by
            calc 2 * n ^ 2 ≤ n * n ^ 2 := Nat.mul_le_mul_right _ hge2
              _ = n ^ 3 := by ring
          have hn1_3 : n ≤ n ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) n
          omega
    omega

/-- Membership helper for `brrCandidatesT`: if `r₁, r₂ ∈ R` have distinct `(x, y)` projections
and `t` is the lower or upper endpoint of the folded BRR interval on `lineParam r₁ r₂`, then
the corresponding point `(x, y)` belongs to `(brrCandidatesT R B).ret`. -/
public theorem mem_brrCandidatesT_of_lo_hi {R B : List Point3} {r₁ r₂ : Point3}
    (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R) (hne : r₁ 0 ≠ r₂ 0 ∨ r₁ 1 ≠ r₂ 1) {t : ℝ}
    (ht : (B.foldl (brrIntervalStep r₁ r₂) (true, none, none)).2.1 = some t ∨
          (B.foldl (brrIntervalStep r₁ r₂) (true, none, none)).2.2 = some t) :
    let lp := lineParam r₁ r₂
    (lp.1 + t * lp.2.2.1, lp.2.1 + t * lp.2.2.2) ∈ (brrCandidatesT R B).ret := by
  classical
  unfold brrCandidatesT
  rw [ret_flatMapT, List.mem_flatMap]
  refine ⟨r₁, hr₁, ?_⟩
  rw [ret_flatMapT, List.mem_flatMap]
  refine ⟨r₂, hr₂, ?_⟩
  simp only [hne, ↓reduceIte, TimeM.ret_bind, TimeM.ret_pure,
    ret_foldlT, ret_stepT, List.mem_append]
  rcases ht with hlo | hhi
  · left
    change _ ∈ match (B.foldl (brrIntervalStep r₁ r₂) (true, none, none)).2.1 with
      | some s => [((lineParam r₁ r₂).1 + s * (lineParam r₁ r₂).2.2.1,
        (lineParam r₁ r₂).2.1 + s * (lineParam r₁ r₂).2.2.2)]
      | none => []
    rw [hlo]; exact List.mem_singleton_self _
  · right
    change _ ∈ match (B.foldl (brrIntervalStep r₁ r₂) (true, none, none)).2.2 with
      | some s => [((lineParam r₁ r₂).1 + s * (lineParam r₁ r₂).2.2.1,
        (lineParam r₁ r₂).2.1 + s * (lineParam r₁ r₂).2.2.2)]
      | none => []
    rw [hhi]; exact List.mem_singleton_self _

end Papers.arxiv_2607_19754
