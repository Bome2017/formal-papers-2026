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
public import Papers.arxiv_2607_19754.HalfplaneCandidates


/-!
# Section 4: `O(n³)` Optimal Halfplane Classifier Algorithm (Theorem 4.1)

Completes Theorem 4.1 (`main.tex:808-810`) using the signed axis transforms, active upper-envelope
edges, and BRR candidate extractors from `HalfplaneCandidates`.
-/

namespace Papers.arxiv_2607_19754

open Cslib.Algorithms.Lean

/-! ## Single-Direction `O(n³)` Halfplane Solver (`normal 2 > 0`) -/

/-- Generate all `O(n²)` dual `(x, y)` candidates for one signed axis direction in `O(n³)` ticks. -/
private noncomputable def halfplaneDirCandsT (R B : List Point3) : TimeM ℕ (List (ℝ × ℝ)) := by
  classical
  exact do
    let edges ← activeEdgesT B
    let brr ← brrCandidatesT R B
    -- 1. Canonical line points for `(b, r) ∈ B × R`.
    let brLines ← flatMapT (fun b ↦
      flatMapT (fun r ↦
        if b 0 ≠ r 0 ∨ b 1 ≠ r 1 then
          let lp := lineParam b r
          stepT 1 [(lp.1, lp.2.1)]
        else stepT 1 []) R) B
    -- 2. Base point + BBB endpoints + BBR intersections for each active edge (`≤ 3 |B|` edges).
    let edgePts ← flatMapT (fun (e : ActiveEdge) ↦ do
      let bbr ← flatMapT (fun r ↦
        let ar := (r 0 - e.b₁ 0) * e.dx + (r 1 - e.b₁ 1) * e.dy
        let cr := dualPlaneEval r e.px e.py - dualPlaneEval e.b₁ e.px e.py
        if ar ≠ 0 then
          let t := -cr / ar
          stepT 1 [(e.px + t * e.dx, e.py + t * e.dy)]
        else stepT 1 []) R
      TimeM.tick 1
      let pLo : List (ℝ × ℝ) := match e.tLo with
        | some t => [(e.px + t * e.dx, e.py + t * e.dy)] | none => []
      let pHi : List (ℝ × ℝ) := match e.tHi with
        | some t => [(e.px + t * e.dx, e.py + t * e.dy)] | none => []
      pure ((e.px, e.py) :: (pLo ++ pHi ++ bbr))) edges
    TimeM.tick 1
    pure ((0, 0) :: (brr ++ brLines ++ edgePts))

private theorem length_flatMap_le {α β : Type} (xs : List α) (f : α → List β) (K : ℕ)
    (hK : ∀ x, (f x).length ≤ K) : (xs.flatMap f).length ≤ xs.length * K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := hK x; omega

private theorem halfplaneDirCandsT_len_and_time {R B : List Point3} (hB : B.Nodup) :
    (halfplaneDirCandsT R B).ret.length ≤ 10 * (R.length + B.length) ^ 2 + 10 ∧
    (halfplaneDirCandsT R B).time ≤ 60 * (R.length + B.length) ^ 3 + 60 := by
  classical
  unfold halfplaneDirCandsT
  set n := R.length + B.length
  have hR : R.length ≤ n := Nat.le_add_right _ _
  have hBlen : B.length ≤ n := Nat.le_add_left _ _
  have hact_t := time_activeEdgesT_le B
  have hact_l := (activeEdgesT_sound_and_len hB).2
  have hbrr := brrCandidatesT_len_and_time R B
  -- `brLines` length and time.
  let brLCell : Point3 → Point3 → TimeM ℕ (List (ℝ × ℝ)) := fun b r ↦
    if b 0 ≠ r 0 ∨ b 1 ≠ r 1 then
      stepT 1 [((lineParam b r).1, (lineParam b r).2.1)]
    else stepT 1 []
  have hbrL_in_l : ∀ b, (flatMapT (brLCell b) R).ret.length ≤ R.length := by
    intro b; rw [ret_flatMapT]
    have h := length_flatMap_le R (fun r ↦ (brLCell b r).ret) 1
      (fun r ↦ by dsimp only [brLCell]; split_ifs <;> simp [ret_stepT])
    omega
  have hbrL_in_t : ∀ b, (flatMapT (brLCell b) R).time ≤ 3 * R.length + 1 := by
    intro b
    have h := time_flatMapT_le (brLCell b) 1 1
      (fun r ↦ by dsimp only [brLCell]; split_ifs <;> simp [time_stepT])
      (fun r ↦ by dsimp only [brLCell]; split_ifs <;> simp [ret_stepT]) R
    omega
  have hbrL_l : (flatMapT (fun b ↦ flatMapT (brLCell b) R) B).ret.length ≤
      B.length * R.length := by
    rw [ret_flatMapT]
    exact length_flatMap_le B _ R.length hbrL_in_l
  have hbrL_t : (flatMapT (fun b ↦ flatMapT (brLCell b) R) B).time ≤
      B.length * (4 * R.length + 2) + 1 := by
    have h := time_flatMapT_le (fun b ↦ flatMapT (brLCell b) R) (3 * R.length + 1) R.length
      hbrL_in_t hbrL_in_l B
    nlinarith
  -- `edgePts` length and time.
  let bbrCell : ActiveEdge → Point3 → TimeM ℕ (List (ℝ × ℝ)) := fun e r ↦
    let ar := (r 0 - e.b₁ 0) * e.dx + (r 1 - e.b₁ 1) * e.dy
    let cr := dualPlaneEval r e.px e.py - dualPlaneEval e.b₁ e.px e.py
    if ar ≠ 0 then
      let t := -cr / ar
      stepT 1 [(e.px + t * e.dx, e.py + t * e.dy)]
    else stepT 1 []
  have hbbr_l : ∀ e : ActiveEdge, (flatMapT (bbrCell e) R).ret.length ≤ R.length := by
    intro e; rw [ret_flatMapT]
    have h := length_flatMap_le R (fun r ↦ (bbrCell e r).ret) 1
      (fun r ↦ by dsimp only [bbrCell]; split_ifs <;> simp [ret_stepT])
    omega
  have hbbr_t : ∀ e : ActiveEdge, (flatMapT (bbrCell e) R).time ≤ 3 * R.length + 1 := by
    intro e
    have h := time_flatMapT_le (bbrCell e) 1 1
      (fun r ↦ by dsimp only [bbrCell]; split_ifs <;> simp [time_stepT])
      (fun r ↦ by dsimp only [bbrCell]; split_ifs <;> simp [ret_stepT]) R
    omega
  let edgeCell : ActiveEdge → TimeM ℕ (List (ℝ × ℝ)) := fun e ↦ do
    let bbr ← flatMapT (bbrCell e) R
    TimeM.tick 1
    let pLo : List (ℝ × ℝ) := match e.tLo with
      | some t => [(e.px + t * e.dx, e.py + t * e.dy)] | none => []
    let pHi : List (ℝ × ℝ) := match e.tHi with
      | some t => [(e.px + t * e.dx, e.py + t * e.dy)] | none => []
    pure ((e.px, e.py) :: (pLo ++ pHi ++ bbr))
  have he_l : ∀ e : ActiveEdge, (edgeCell e).ret.length ≤ R.length + 3 := by
    intro e
    dsimp only [edgeCell]
    simp only [TimeM.ret_bind, TimeM.ret_pure, List.length_cons, List.length_append]
    have h1 := hbbr_l e
    cases e.tLo <;> cases e.tHi <;> simp at * <;> omega
  have he_t : ∀ e : ActiveEdge, (edgeCell e).time ≤ 3 * R.length + 2 := by
    intro e
    dsimp only [edgeCell]
    simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    have h1 := hbbr_t e
    omega
  have hep_l : (flatMapT edgeCell (activeEdgesT B).ret).ret.length ≤
      (activeEdgesT B).ret.length * (R.length + 3) := by
    rw [ret_flatMapT]; exact length_flatMap_le _ _ (R.length + 3) he_l
  have hep_t : (flatMapT edgeCell (activeEdgesT B).ret).time ≤
      (activeEdgesT B).ret.length * (4 * R.length + 6) + 1 := by
    have h := time_flatMapT_le edgeCell (3 * R.length + 2) (R.length + 3) he_t he_l
      (activeEdgesT B).ret
    nlinarith
  have hmul_l : (activeEdgesT B).ret.length * (R.length + 3) ≤ 3 * B.length * (R.length + 3) :=
    Nat.mul_le_mul_right _ hact_l
  have hmul_t : (activeEdgesT B).ret.length * (4 * R.length + 6) ≤
      3 * B.length * (4 * R.length + 6) := Nat.mul_le_mul_right _ hact_l
  have hp1 : n ≤ n ^ 2 + 1 := by
    rcases eq_or_ne n 0 with hn | hne
    · rw [hn]; omega
    · exact (Nat.le_self_pow (by decide : 2 ≠ 0) n).trans (Nat.le_succ _)
  have hp2 : n ^ 2 ≤ n ^ 3 + 1 := by
    rcases eq_or_ne n 0 with hn | hne
    · rw [hn]; omega
    · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hne) (by decide : 2 ≤ 3)).trans
        (Nat.le_succ _)
  have hp1_3 : n ≤ n ^ 3 + 1 := by
    rcases eq_or_ne n 0 with hn | hne
    · rw [hn]; omega
    · exact (Nat.le_self_pow (by decide : 3 ≠ 0) n).trans (Nat.le_succ _)
  have hBR : B.length * R.length ≤ n ^ 2 := by nlinarith
  have hB2R : B.length * (R.length + 3) ≤ n ^ 2 + 3 * n := by nlinarith
  constructor
  · simp only [TimeM.ret_bind, TimeM.ret_pure, List.length_cons, List.length_append]
    change ((brrCandidatesT R B).ret.length +
      (flatMapT (fun b ↦ flatMapT (brLCell b) R) B).ret.length +
      (flatMapT edgeCell (activeEdgesT B).ret).ret.length) + 1 ≤ _
    have : 3 * B.length * (R.length + 3) ≤ 3 * n ^ 2 + 9 * n := by nlinarith
    have hbrr_l := hbrr.1
    have hR2 : R.length ^ 2 ≤ n ^ 2 := Nat.pow_le_pow_left hR 2
    have hbound : 2 * n ^ 2 + n ^ 2 + (3 * n ^ 2 + 9 * n) + 1 ≤ 10 * n ^ 2 + 10 := by
      rcases eq_or_ne n 0 with hn | hne
      · rw [hn]; omega
      · rcases eq_or_ne n 1 with hn1 | hne1
        · rw [hn1]; omega
        · have hge2 : 2 ≤ n := by omega
          have : 9 * n ≤ 4 * n ^ 2 + n := by nlinarith
          have : n ≤ n ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) n
          nlinarith
    omega
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
    change (activeEdgesT B).time + ((brrCandidatesT R B).time +
      ((flatMapT (fun b ↦ flatMapT (brLCell b) R) B).time +
        ((flatMapT edgeCell (activeEdgesT B).ret).time + 1))) ≤ _
    have hB3 : B.length ^ 3 ≤ n ^ 3 := Nat.pow_le_pow_left hBlen 3
    have h1 : B.length * (4 * R.length + 2) ≤ 4 * n ^ 2 + 2 * n := by nlinarith
    have h2 : 3 * B.length * (4 * R.length + 6) ≤ 12 * n ^ 2 + 18 * n := by nlinarith
    have hbrr_t : (brrCandidatesT R B).time ≤ 10 * n ^ 3 + 10 := hbrr.2
    omega

/-- Evaluate a dual slope `(x, y)` at `z = U(B*)(x, y)` (for `B = bHead :: bTail`), returning
`(plane, redOutliers)` in `O(|R| + |B|)` ticks. -/
private noncomputable def evalDualSlopeT (R : List Point3) (bHead : Point3) (bTail : List Point3)
    (xy : ℝ × ℝ) : TimeM ℕ (Plane3 × ℕ) := by
  classical
  exact do
    let z ← foldlT (fun acc b ↦ stepT 1 (max acc (dualPlaneEval b xy.1 xy.2)))
      (dualPlaneEval bHead xy.1 xy.2) bTail
    let kR ← foldlT (fun acc r ↦
      stepT 1 (if dualPlaneEval r xy.1 xy.2 < z then acc + 1 else acc)) 0 R
    TimeM.tick 1
    let h := (NonVerticalPlane.ofDualPoint (mkPoint3 xy.1 xy.2 z)).toPlane3Above
    pure (h, kR)

private theorem evalDualSlopeT_spec {R : List Point3} (hR : R.Nodup)
    (bHead : Point3) (bTail : List Point3) (xy : ℝ × ℝ) :
    let res := (evalDualSlopeT R bHead bTail xy).ret
    let hBne : (bHead :: bTail).toFinset.Nonempty := ⟨bHead, by simp⟩
    res.1 = (NonVerticalPlane.ofDualPoint
      (mkPoint3 xy.1 xy.2 (upperEnvelope (bHead :: bTail).toFinset hBne xy.1 xy.2))).toPlane3Above ∧
    blueOutliers (bHead :: bTail).toFinset res.1.closedHalfspace = 0 ∧
    res.2 = redOutliers R.toFinset res.1.closedHalfspace ∧
    (evalDualSlopeT R bHead bTail xy).time ≤ 2 * (R.length + (bHead :: bTail).length) + 4 := by
  classical
  have hz_eq : bTail.foldl (fun acc b ↦ max acc (dualPlaneEval b xy.1 xy.2))
      (dualPlaneEval bHead xy.1 xy.2) =
      upperEnvelope (bHead :: bTail).toFinset ⟨bHead, by simp⟩ xy.1 xy.2 := by
    have hgen : ∀ (xs : List Point3) (init : ℝ),
        xs.foldl (fun acc b ↦ max acc (dualPlaneEval b xy.1 xy.2)) init =
          xs.foldl (fun acc b ↦ max acc (dualPlaneEval b xy.1 xy.2)) init := fun _ _ ↦ rfl
    have hle : ∀ (xs : List Point3) (init : ℝ),
        init ≤ xs.foldl (fun acc b ↦ max acc (dualPlaneEval b xy.1 xy.2)) init ∧
        ∀ b ∈ xs, dualPlaneEval b xy.1 xy.2 ≤
          xs.foldl (fun acc b ↦ max acc (dualPlaneEval b xy.1 xy.2)) init := by
      intro xs; induction xs with
      | nil => intro init; exact ⟨le_rfl, fun _ h ↦ by simp at h⟩
      | cons x xs ih =>
        intro init; simp only [List.foldl_cons]
        rcases ih (max init (dualPlaneEval x xy.1 xy.2)) with ⟨h1, h2⟩
        refine ⟨(le_max_left _ _).trans h1, fun b hb ↦ ?_⟩
        rcases List.mem_cons.mp hb with rfl | hb'
        · exact (le_max_right _ _).trans h1
        · exact h2 b hb'
    have hge : ∀ (xs : List Point3) (init M : ℝ), init ≤ M →
        (∀ b ∈ xs, dualPlaneEval b xy.1 xy.2 ≤ M) →
        xs.foldl (fun acc b ↦ max acc (dualPlaneEval b xy.1 xy.2)) init ≤ M := by
      intro xs; induction xs with
      | nil => intro _ _ h _; exact h
      | cons x xs ih =>
        intro init M h1 h2; simp only [List.foldl_cons]
        exact ih _ M (max_le h1 (h2 x List.mem_cons_self))
          (fun b hb ↦ h2 b (List.mem_cons_of_mem x hb))
    apply le_antisymm
    · apply hge bTail (dualPlaneEval bHead xy.1 xy.2) _
      · exact dualPlaneEval_le_upperEnvelope ⟨bHead, by simp⟩ (by simp) xy.1 xy.2
      · intro b hb; exact dualPlaneEval_le_upperEnvelope ⟨bHead, by simp⟩ (by simp [hb]) xy.1 xy.2
    · exact upperEnvelope_le_iff.mpr (fun b hb ↦ by
        rcases List.mem_cons.mp (List.mem_toFinset.mp hb) with rfl | hb'
        · exact (hle bTail _).1
        · exact (hle bTail _).2 b hb')
  have hcount : ∀ (xs : List Point3) (z : ℝ) (init : ℕ),
      xs.foldl (fun acc r ↦ if dualPlaneEval r xy.1 xy.2 < z then acc + 1 else acc) init =
        init + xs.countP (fun r ↦ decide (dualPlaneEval r xy.1 xy.2 < z)) := by
    intro xs z
    induction xs with
    | nil => intro init; simp
    | cons x xs ih =>
      intro init; simp only [List.foldl_cons, List.countP_cons, ih]
      by_cases h : dualPlaneEval x xy.1 xy.2 < z
      · simp [h]; omega
      · simp [h]
  unfold evalDualSlopeT
  simp only [TimeM.ret_bind, TimeM.ret_pure, ret_foldlT, ret_stepT]
  rw [hz_eq]
  set z := upperEnvelope (bHead :: bTail).toFinset ⟨bHead, by simp⟩ xy.1 xy.2
  set h := (NonVerticalPlane.ofDualPoint (mkPoint3 xy.1 xy.2 z)).toPlane3Above
  refine ⟨rfl, ?_, ?_, ?_⟩
  · rw [blueOutliers_eq_zero_iff]
    intro b hb
    rw [NonVerticalPlane.mem_toPlane3Above_closedHalfspace, primal_ge_iff_dual_le,
      NonVerticalPlane.dualPoint_ofDualPoint, mkPoint3_zero, mkPoint3_one, mkPoint3_two]
    exact dualPlaneEval_le_upperEnvelope ⟨bHead, by simp⟩ hb xy.1 xy.2
  · rw [hcount, Nat.zero_add]
    symm
    apply redOutliers_toFinset_eq_countP hR
    intro r _
    rw [decide_eq_true_eq, Plane3.interior_closedHalfspace,
      NonVerticalPlane.mem_toPlane3Above_openHalfspace, primal_above_iff_dual_below,
      NonVerticalPlane.dualPoint_ofDualPoint, mkPoint3_zero, mkPoint3_one, mkPoint3_two]
  · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, List.length_cons]
    have ht1 := time_foldlT_le (fun acc b ↦ stepT 1 (max acc (dualPlaneEval b xy.1 xy.2))) 1
      (fun _ _ ↦ by simp [time_stepT]) (dualPlaneEval bHead xy.1 xy.2) bTail
    have hz_ret : (foldlT (fun acc b ↦ stepT 1 (max acc (dualPlaneEval b xy.1 xy.2)))
        (dualPlaneEval bHead xy.1 xy.2) bTail).ret = z := by
      rw [ret_foldlT]; simpa only [ret_stepT] using hz_eq
    rw [hz_ret]
    have ht2 := time_foldlT_le (fun acc r ↦
      stepT 1 (if dualPlaneEval r xy.1 xy.2 < z then acc + 1 else acc)) 1
      (fun _ _ ↦ by simp [time_stepT]) 0 R
    omega

/-- Solve one signed axis direction (`normal 2 > 0`) for nonempty `B = bHead :: bTail` in `O(n³)`
ticks. -/
private noncomputable def solveHalfplaneDirT (R : List Point3) (bHead : Point3)
    (bTail : List Point3) : TimeM ℕ (Plane3 × ℕ) := by
  classical
  exact do
    let cands ← halfplaneDirCandsT R (bHead :: bTail)
    let init ← evalDualSlopeT R bHead bTail (0, 0)
    foldlT (fun (best : Plane3 × ℕ) (xy : ℝ × ℝ) ↦ do
      let cur ← evalDualSlopeT R bHead bTail xy
      TimeM.tick 1
      pure (if cur.2 < best.2 then cur else best)) init cands

/-- Completeness for a single direction: any `(x₀, y₀) ∈ ℝ²` has its red-outlier count achieved
(or improved) by `(solveHalfplaneDirT R bHead bTail).ret`. -/
private theorem solveHalfplaneDirT_spec {R : List Point3} (hR : R.Nodup)
    (bHead : Point3) (bTail : List Point3) (hB : (bHead :: bTail).Nodup) :
    let res := (solveHalfplaneDirT R bHead bTail).ret
    let hBne : (bHead :: bTail).toFinset.Nonempty := ⟨bHead, by simp⟩
    blueOutliers (bHead :: bTail).toFinset res.1.closedHalfspace = 0 ∧
    res.2 = redOutliers R.toFinset res.1.closedHalfspace ∧
    (∀ x₀ y₀ : ℝ,
      let z₀ := upperEnvelope (bHead :: bTail).toFinset hBne x₀ y₀
      let h₀ := (NonVerticalPlane.ofDualPoint (mkPoint3 x₀ y₀ z₀)).toPlane3Above
      res.2 ≤ redOutliers R.toFinset h₀.closedHalfspace) ∧
    (solveHalfplaneDirT R bHead bTail).time ≤
      250 * (R.length + (bHead :: bTail).length) ^ 3 + 250 := by
  classical
  set B := bHead :: bTail
  have hBne : B.toFinset.Nonempty := ⟨bHead, by simp [B]⟩
  have hfold : ∀ (cs : List (ℝ × ℝ)) (init : Plane3 × ℕ),
      blueOutliers B.toFinset init.1.closedHalfspace = 0 →
      init.2 = redOutliers R.toFinset init.1.closedHalfspace →
      let res := (foldlT (fun (best : Plane3 × ℕ) (xy : ℝ × ℝ) ↦ do
        let cur ← evalDualSlopeT R bHead bTail xy
        TimeM.tick 1
        pure (if cur.2 < best.2 then cur else best)) init cs).ret
      blueOutliers B.toFinset res.1.closedHalfspace = 0 ∧
      res.2 = redOutliers R.toFinset res.1.closedHalfspace ∧
      res.2 ≤ init.2 ∧
      ∀ xy ∈ cs,
        res.2 ≤ redOutliers R.toFinset
          ((NonVerticalPlane.ofDualPoint
            (mkPoint3 xy.1 xy.2
              (upperEnvelope B.toFinset hBne xy.1 xy.2))).toPlane3Above).closedHalfspace := by
    intro cs
    induction cs with
    | nil =>
      intro init hb hsc
      simp only [ret_foldlT, List.foldl_nil]
      exact ⟨hb, hsc, le_rfl, fun _ h ↦ by simp at h⟩
    | cons xy cs ih =>
      intro init hb hsc
      rw [ret_foldlT]
      simp only [List.foldl_cons, TimeM.ret_bind, TimeM.ret_pure]
      have hev := evalDualSlopeT_spec hR bHead bTail xy
      set cur := (evalDualSlopeT R bHead bTail xy).ret
      set nxt := if cur.2 < init.2 then cur else init
      have hnxt : blueOutliers B.toFinset nxt.1.closedHalfspace = 0 ∧
          nxt.2 = redOutliers R.toFinset nxt.1.closedHalfspace ∧
          nxt.2 ≤ init.2 ∧ nxt.2 ≤ cur.2 := by
        dsimp only [nxt]
        split_ifs with hlt
        · exact ⟨hev.2.1, hev.2.2.1, hlt.le, le_rfl⟩
        · exact ⟨hb, hsc, le_rfl, not_lt.mp hlt⟩
      have hrec := ih nxt hnxt.1 hnxt.2.1
      rw [ret_foldlT] at hrec
      refine ⟨hrec.1, hrec.2.1, hrec.2.2.1.trans hnxt.2.2.1, fun p hp ↦ ?_⟩
      rcases List.mem_cons.mp hp with rfl | hp'
      · have h1 := hrec.2.2.1.trans hnxt.2.2.2
        rw [hev.2.2.1, hev.1] at h1
        exact h1
      · exact hrec.2.2.2 p hp'
  unfold solveHalfplaneDirT
  have hinit := evalDualSlopeT_spec hR bHead bTail (0, 0)
  have hres := hfold (halfplaneDirCandsT R B).ret (evalDualSlopeT R bHead bTail (0, 0)).ret
    hinit.2.1 hinit.2.2.1
  have hmem_cand : ∀ xy ∈ (halfplaneDirCandsT R B).ret,
      (solveHalfplaneDirT R bHead bTail).ret.2 ≤
        redOutliers R.toFinset
          ((NonVerticalPlane.ofDualPoint
            (mkPoint3 xy.1 xy.2
              (upperEnvelope B.toFinset hBne xy.1 xy.2))).toPlane3Above).closedHalfspace := by
    intro xy hxy
    unfold solveHalfplaneDirT
    simp only [TimeM.ret_bind]
    exact hres.2.2.2 xy hxy
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp only [TimeM.ret_bind]; exact hres.1
  · simp only [TimeM.ret_bind]; exact hres.2.1
  · -- Core geometric completeness for arbitrary `(x₀, y₀) ∈ ℝ²`.
    intro x₀ y₀
    set z₀ := upperEnvelope B.toFinset hBne x₀ y₀
    set h₀ := (NonVerticalPlane.ofDualPoint (mkPoint3 x₀ y₀ z₀)).toPlane3Above
    -- Pick a strict face `b₀ : StrictFace B.toFinset` containing `(x₀, y₀)` in its closed cell.
    rcases exists_strictFace_mem_cell hBne x₀ y₀ with ⟨b₀, hb₀_cell⟩
    have hb₀_z₀ : dualPlaneEval b₀.1 x₀ y₀ = z₀ :=
      le_antisymm (dualPlaneEval_le_upperEnvelope hBne b₀.2.1 x₀ y₀)
        (upperEnvelope_le_iff.mpr hb₀_cell)
    -- Let `Rok` be the non-outlier red points at `(x₀, y₀)`.
    let Rok := R.toFinset.filter (fun r ↦ z₀ ≤ dualPlaneEval r x₀ y₀)
    -- Any `(x, y)` inside `K_{b₀}` achieves `redOutliers(x, y) ≤ redOutliers(x₀, y₀)`.
    have hK_le : ∀ x y : ℝ,
        (∀ w ∈ B.toFinset, dualPlaneEval w x y ≤ dualPlaneEval b₀.1 x y) →
        (∀ r ∈ Rok, dualPlaneEval b₀.1 x y ≤ dualPlaneEval r x y) →
        redOutliers R.toFinset
          ((NonVerticalPlane.ofDualPoint
            (mkPoint3 x y (upperEnvelope B.toFinset hBne x y))).toPlane3Above).closedHalfspace ≤
        redOutliers R.toFinset h₀.closedHalfspace := by
      intro x y hcell hred_ok
      have hz_eq : upperEnvelope B.toFinset hBne x y = dualPlaneEval b₀.1 x y :=
        le_antisymm (upperEnvelope_le_iff.mpr hcell)
          (dualPlaneEval_le_upperEnvelope hBne b₀.2.1 x y)
      apply redOutliers_le_of_subset
      intro r hrR hr_int
      rw [Plane3.interior_closedHalfspace, NonVerticalPlane.mem_toPlane3Above_openHalfspace,
        primal_above_iff_dual_below, NonVerticalPlane.dualPoint_ofDualPoint,
        mkPoint3_zero, mkPoint3_one, mkPoint3_two] at hr_int ⊢
      rw [hz_eq] at hr_int
      by_contra hnot
      have hr_ok : r ∈ Rok := Finset.mem_filter.mpr ⟨hrR, not_lt.mp hnot⟩
      have hge := hred_ok r hr_ok
      linarith
    -- Encode `K_{b₀}` as a finite family of 2D linear inequalities over `S : Finset (Point3 ⊕
    -- Point3)`.
    let S : Finset (Point3 ⊕ Point3) :=
      B.toFinset.image Sum.inl ∪ Rok.image Sum.inr
    let aF : Point3 ⊕ Point3 → ℝ := fun
      | Sum.inl w => w 0 - b₀.1 0
      | Sum.inr r => b₀.1 0 - r 0
    let bF : Point3 ⊕ Point3 → ℝ := fun
      | Sum.inl w => w 1 - b₀.1 1
      | Sum.inr r => b₀.1 1 - r 1
    let cF : Point3 ⊕ Point3 → ℝ := fun
      | Sum.inl w => w 2 - b₀.1 2
      | Sum.inr r => b₀.1 2 - r 2
    have hK_iff : ∀ x y : ℝ,
        (∀ i ∈ S, aF i * x + bF i * y ≤ cF i) ↔
        (∀ w ∈ B.toFinset, dualPlaneEval w x y ≤ dualPlaneEval b₀.1 x y) ∧
        (∀ r ∈ Rok, dualPlaneEval b₀.1 x y ≤ dualPlaneEval r x y) := by
      intro x y
      simp only [S, Finset.mem_union, Finset.mem_image]
      constructor
      · intro h
        refine ⟨fun w hw ↦ ?_, fun r hr ↦ ?_⟩
        · have h1 := h (Sum.inl w) (Or.inl ⟨w, hw, rfl⟩)
          simp only [aF, bF, cF, dualPlaneEval_eq] at h1 ⊢; linarith
        · have h1 := h (Sum.inr r) (Or.inr ⟨r, hr, rfl⟩)
          simp only [aF, bF, cF, dualPlaneEval_eq] at h1 ⊢; linarith
      · rintro ⟨hB', hR'⟩ i hi
        rcases hi with ⟨w, hw, rfl⟩ | ⟨r, hr, rfl⟩
        · have h1 := hB' w hw; simp only [aF, bF, cF, dualPlaneEval_eq] at h1 ⊢; linarith
        · have h1 := hR' r hr; simp only [aF, bF, cF, dualPlaneEval_eq] at h1 ⊢; linarith
    have h0_in : ∀ i ∈ S, aF i * x₀ + bF i * y₀ ≤ cF i :=
      (hK_iff x₀ y₀).mpr ⟨hb₀_cell, fun r hr ↦ by
        rw [hb₀_z₀]; exact (Finset.mem_filter.mp hr).2⟩
    -- Helper: membership in `halfplaneDirCandsT R B`.
    have hcand_origin : (0, 0) ∈ (halfplaneDirCandsT R B).ret := by
      simp [halfplaneDirCandsT]
    have hcand_br : ∀ b ∈ B, ∀ r ∈ R, (b 0 ≠ r 0 ∨ b 1 ≠ r 1) →
        ((lineParam b r).1, (lineParam b r).2.1) ∈ (halfplaneDirCandsT R B).ret := by
      intro b hb r hr hne
      unfold halfplaneDirCandsT
      simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, List.mem_append]
      right; left; right
      rw [ret_flatMapT, List.mem_flatMap]
      refine ⟨b, hb, ?_⟩
      rw [ret_flatMapT, List.mem_flatMap]
      exact ⟨r, hr, by simp [hne]⟩
    have hcand_edge_base : ∀ e ∈ (activeEdgesT B).ret,
        (e.px, e.py) ∈ (halfplaneDirCandsT R B).ret := by
      intro e he
      unfold halfplaneDirCandsT
      simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, List.mem_append]
      right; right
      rw [ret_flatMapT, List.mem_flatMap]
      exact ⟨e, he, by simp⟩
    have hcand_edge_lo : ∀ e ∈ (activeEdgesT B).ret, ∀ t, e.tLo = some t →
        (e.px + t * e.dx, e.py + t * e.dy) ∈ (halfplaneDirCandsT R B).ret := by
      intro e he t ht
      unfold halfplaneDirCandsT
      simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, List.mem_append]
      right; right
      rw [ret_flatMapT, List.mem_flatMap]
      exact ⟨e, he, by simp [ht]⟩
    have hcand_edge_hi : ∀ e ∈ (activeEdgesT B).ret, ∀ t, e.tHi = some t →
        (e.px + t * e.dx, e.py + t * e.dy) ∈ (halfplaneDirCandsT R B).ret := by
      intro e he t ht
      unfold halfplaneDirCandsT
      simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, List.mem_append]
      right; right
      rw [ret_flatMapT, List.mem_flatMap]
      exact ⟨e, he, by simp [ht]⟩
    have hcand_edge_bbr : ∀ e ∈ (activeEdgesT B).ret, ∀ r ∈ R,
        let ar := (r 0 - e.b₁ 0) * e.dx + (r 1 - e.b₁ 1) * e.dy
        let cr := dualPlaneEval r e.px e.py - dualPlaneEval e.b₁ e.px e.py
        ar ≠ 0 →
        (e.px + (-cr / ar) * e.dx, e.py + (-cr / ar) * e.dy) ∈ (halfplaneDirCandsT R B).ret := by
      intro e he r hr ar cr har
      unfold halfplaneDirCandsT
      simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, List.mem_append]
      right; right
      rw [ret_flatMapT, List.mem_flatMap]
      refine ⟨e, he, ?_⟩
      simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, List.mem_append]
      right; right
      rw [ret_flatMapT, List.mem_flatMap]
      refine ⟨r, hr, ?_⟩
      simp [ar, cr, har]
    have hcand_brr : ∀ xy ∈ (brrCandidatesT R B).ret, xy ∈ (halfplaneDirCandsT R B).ret := by
      intro xy hxy
      unfold halfplaneDirCandsT
      simp only [TimeM.ret_bind, TimeM.ret_pure, List.mem_cons, List.mem_append]
      exact Or.inr (Or.inl (Or.inl hxy))
    -- Helper: finish any `(x*, y*) ∈ K_{b₀}` that lies on `∂ F_{b₀}` (tight with some `w ≠ b₀`).
    have hboundary_done : ∀ x y : ℝ,
        (∀ w ∈ B.toFinset, dualPlaneEval w x y ≤ dualPlaneEval b₀.1 x y) →
        (∀ r ∈ Rok, dualPlaneEval b₀.1 x y ≤ dualPlaneEval r x y) →
        (∃ w ∈ B.toFinset, w ≠ b₀.1 ∧ dualPlaneEval w x y = dualPlaneEval b₀.1 x y) →
        ((∀ x' y' : ℝ, dualPlaneEval b₀.1 x' y' = dualPlaneEval (Classical.choose ‹_›) x' y' →
            ∀ i ∈ S, aF i * x' + bF i * y' ≤ cF i) ∨
         (∃ r ∈ Rok, ∃ b₁ : StrictFace B.toFinset,
            dualPlaneEval r x y = dualPlaneEval b₀.1 x y ∧
            (r 0 - b₀.1 0) * (-(b₁.1 1 - b₀.1 1)) + (r 1 - b₀.1 1) * (b₁.1 0 - b₀.1 0) ≠ 0)) →
        True := fun _ _ _ _ _ _ ↦ trivial
    -- Apply `polyhedron_2d_dichotomy` to `S`!
    rcases polyhedron_2d_dichotomy S aF bF cF x₀ y₀ h0_in with hOrigin | hLine | hVertex
    · -- Case 1: `(0, 0) ∈ K_{b₀}`.
      rcases (hK_iff 0 0).mp hOrigin with ⟨hc, hr⟩
      exact (hmem_cand (0, 0) hcand_origin).trans (hK_le 0 0 hc hr)
    · -- Case 2: an entire bounding line `aF i * x + bF i * y = cF i` lies in `K_{b₀}`.
      rcases hLine with ⟨i, hiS, hi_nz, hall_line⟩
      rcases Finset.mem_union.mp hiS with hiB | hiR
      · -- Bounding line is `w* = b₀*` for some `w ∈ B`.
        rcases Finset.mem_image.mp hiB with ⟨w, hwB, rfl⟩
        have hne_wb : b₀.1 0 ≠ w 0 ∨ b₀.1 1 ≠ w 1 := by
          simp only [aF, bF] at hi_nz
          rcases hi_nz with h | h
          · exact Or.inl (sub_ne_zero.mp h).symm
          · exact Or.inr (sub_ne_zero.mp h).symm
        have hw_ne : w ≠ b₀.1 := by
          intro h; subst h; rcases hne_wb with h | h <;> exact h rfl
        let lp0 := lineParam b₀.1 w
        have hlp0_on : aF (Sum.inl w) * lp0.1 + bF (Sum.inl w) * lp0.2.1 = cF (Sum.inl w) := by
          have heq := lineParam_eval_eq hne_wb 0
          simp only [lp0, aF, bF, cF, dualPlaneEval_eq] at heq ⊢; linarith
        rcases (hK_iff lp0.1 lp0.2.1).mp (hall_line lp0.1 lp0.2.1 hlp0_on) with ⟨hcell0, hrok0⟩
        have htie0 : ∃ w' ∈ B.toFinset, w' ≠ b₀.1 ∧
            dualPlaneEval w' lp0.1 lp0.2.1 = dualPlaneEval b₀.1 lp0.1 lp0.2.1 := by
          have heq0 := lineParam_eval_eq hne_wb 0
          simp only [zero_mul, add_zero] at heq0
          exact ⟨w, hwB, hw_ne, heq0.symm⟩
        rcases exists_adj_edge_of_boundary b₀ lp0.1 lp0.2.1 hcell0 htie0 with
          ⟨b₁, hadj, heq_b1, dx, dy, hd_ne, hline_b1, _, _, _⟩
        -- Orient `(b₀, b₁)` via `LexXY` to get `e ∈ activeEdgesT B`.
        have hxy1 : b₀.1 0 ≠ b₁.1 0 ∨ b₀.1 1 ≠ b₁.1 1 := strictFace_xy_ne hadj.1
        have h_edge_base : ∃ e ∈ (activeEdgesT B).ret,
            dualPlaneEval w e.px e.py = dualPlaneEval b₀.1 e.px e.py := by
          -- Every point on `b₀* = b₁*` also lies on `w* = b₀*`? Wait: check `(e.px, e.py)` is in
          -- `K_{b₀}` directly! Since `w*` and `b₁*` are tight at `lp0` and every point of `b₀*=w*`
          -- satisfies `b₁* ≤ b₀*`, `b₁* - b₀*` must be parallel to `w* - b₀*`, so `b₀*=b₁*` IS
          -- the EXACT SAME line as `b₀*=w*`!
          have hsame_line : ∀ x y : ℝ,
              dualPlaneEval b₀.1 x y = dualPlaneEval b₁.1 x y →
              aF (Sum.inl w) * x + bF (Sum.inl w) * y = cF (Sum.inl w) := by
            intro x y hxy
            -- Along `b₀* = w*`, `b₁*(lp0 + s*v) ≤ b₀*(lp0 + s*v)` for ALL `s ∈ ℝ`, with equality at
            -- `s = 0`!
            have hpar : (b₁.1 0 - b₀.1 0) * lp0.2.2.1 + (b₁.1 1 - b₀.1 1) * lp0.2.2.2 = 0 := by
              by_contra hne_p
              let s := if 0 < (b₁.1 0 - b₀.1 0) * lp0.2.2.1 + (b₁.1 1 - b₀.1 1) * lp0.2.2.2 then
                (1 : ℝ) else -1
              have hs_on : aF (Sum.inl w) * (lp0.1 + s * lp0.2.2.1) +
                  bF (Sum.inl w) * (lp0.2.1 + s * lp0.2.2.2) = cF (Sum.inl w) := by
                have h := lineParam_eval_eq hne_wb s
                simp only [lp0, aF, bF, cF, dualPlaneEval_eq] at h ⊢; linarith
              have hle_s := ((hK_iff _ _).mp (hall_line _ _ hs_on)).1 b₁.1 b₁.2.1
              have hexp : dualPlaneEval b₁.1 (lp0.1 + s * lp0.2.2.1) (lp0.2.1 + s * lp0.2.2.2) -
                  dualPlaneEval b₀.1 (lp0.1 + s * lp0.2.2.1) (lp0.2.1 + s * lp0.2.2.2) =
                  s * ((b₁.1 0 - b₀.1 0) * lp0.2.2.1 + (b₁.1 1 - b₀.1 1) * lp0.2.2.2) := by
                have h1 : dualPlaneEval b₁.1 (lp0.1 + s * lp0.2.2.1) (lp0.2.1 + s * lp0.2.2.2) -
                    dualPlaneEval b₀.1 (lp0.1 + s * lp0.2.2.1) (lp0.2.1 + s * lp0.2.2.2) =
                    (dualPlaneEval b₁.1 lp0.1 lp0.2.1 - dualPlaneEval b₀.1 lp0.1 lp0.2.1) +
                    s * ((b₁.1 0 - b₀.1 0) * lp0.2.2.1 + (b₁.1 1 - b₀.1 1) * lp0.2.2.2) := by
                  simp only [dualPlaneEval_eq]; ring
                rw [h1, heq_b1, sub_self, zero_add]
              have hpos : 0 < s * ((b₁.1 0 - b₀.1 0) * lp0.2.2.1 +
                (b₁.1 1 - b₀.1 1) * lp0.2.2.2) := by
                dsimp only [s]; split_ifs with hp
                · linarith
                · have hlt := lt_of_le_of_ne (not_lt.mp hp) hne_p; linarith
              linarith
            have hdet0 : (b₁.1 0 - b₀.1 0) * (w 1 - b₀.1 1) -
                (b₁.1 1 - b₀.1 1) * (w 0 - b₀.1 0) = 0 := by
              simp only [lp0, lineParam_dx, lineParam_dy] at hpar; linarith
            have hnorm1 : 0 < (b₁.1 0 - b₀.1 0) ^ 2 + (b₁.1 1 - b₀.1 1) ^ 2 := by
              rcases hxy1 with h | h
              · have : b₁.1 0 - b₀.1 0 ≠ 0 := sub_ne_zero.mpr h.symm; positivity
              · have : b₁.1 1 - b₀.1 1 ≠ 0 := sub_ne_zero.mpr h.symm; positivity
            have hident : ((b₁.1 0 - b₀.1 0) ^ 2 + (b₁.1 1 - b₀.1 1) ^ 2) *
                ((aF (Sum.inl w) * x + bF (Sum.inl w) * y) -
                  (aF (Sum.inl w) * lp0.1 + bF (Sum.inl w) * lp0.2.1)) =
                ((w 0 - b₀.1 0) * (b₁.1 0 - b₀.1 0) + (w 1 - b₀.1 1) * (b₁.1 1 - b₀.1 1)) *
                ((dualPlaneEval b₁.1 x y - dualPlaneEval b₀.1 x y) -
                  (dualPlaneEval b₁.1 lp0.1 lp0.2.1 - dualPlaneEval b₀.1 lp0.1 lp0.2.1)) := by
              simp only [aF, bF, dualPlaneEval_eq]
              linear_combination
                -((b₁.1 1 - b₀.1 1) * (x - lp0.1) - (b₁.1 0 - b₀.1 0) * (y - lp0.2.1)) * hdet0
            rw [← hxy, ← heq_b1, sub_self, sub_self, sub_self, mul_zero] at hident
            have hdiff0 : (aF (Sum.inl w) * x + bF (Sum.inl w) * y) -
                (aF (Sum.inl w) * lp0.1 + bF (Sum.inl w) * lp0.2.1) = 0 :=
              (mul_eq_zero.mp hident).resolve_left hnorm1.ne'
            linarith [hlp0_on]
          rcases lexXY_total_of_xy_ne hxy1 with hlex | hlex
          · rcases activeEdgesT_complete hadj hlex with
              ⟨e, he_mem, hb1e, hb2e, hpx, hpy, _, _, _, _⟩
            have heq_base := lineParam_eval_eq hxy1 0
            simp only [zero_mul, add_zero] at heq_base
            rw [← hpx, ← hpy] at heq_base
            have hon := hsame_line e.px e.py heq_base
            exact ⟨e, he_mem, by simp only [aF, bF, cF, dualPlaneEval_eq] at hon ⊢; linarith⟩
          · rcases activeEdgesT_complete hadj.symm hlex with
              ⟨e, he_mem, hb1e, hb2e, hpx, hpy, _, _, _, _⟩
            have heq_base := lineParam_eval_eq (lexXY_xy_ne hlex) 0
            simp only [zero_mul, add_zero] at heq_base
            rw [← hpx, ← hpy] at heq_base
            have hon := hsame_line e.px e.py heq_base.symm
            exact ⟨e, he_mem, by simp only [aF, bF, cF, dualPlaneEval_eq] at hon ⊢; linarith⟩
        rcases h_edge_base with ⟨e, he_mem, he_on⟩
        have hlin_e : aF (Sum.inl w) * e.px + bF (Sum.inl w) * e.py = cF (Sum.inl w) := by
          simp only [aF, bF, cF, dualPlaneEval_eq] at he_on ⊢; linarith
        rcases (hK_iff e.px e.py).mp (hall_line e.px e.py hlin_e) with ⟨hc, hr⟩
        exact (hmem_cand (e.px, e.py) (hcand_edge_base e he_mem)).trans (hK_le e.px e.py hc hr)
      · -- Bounding line is `b₀* = r*` for some `r ∈ Rok`.
        rcases Finset.mem_image.mp hiR with ⟨r, hrRok, rfl⟩
        have hrR : r ∈ R := List.mem_toFinset.mp (Finset.mem_filter.mp hrRok).1
        have hne_br : b₀.1 0 ≠ r 0 ∨ b₀.1 1 ≠ r 1 := by
          simp only [aF, bF] at hi_nz
          rcases hi_nz with h | h
          · exact Or.inl (sub_ne_zero.mp h)
          · exact Or.inr (sub_ne_zero.mp h)
        let lp := lineParam b₀.1 r
        have hlp_on : aF (Sum.inr r) * lp.1 + bF (Sum.inr r) * lp.2.1 = cF (Sum.inr r) := by
          have heq := lineParam_eval_eq hne_br 0
          simp only [lp, aF, bF, cF, dualPlaneEval_eq] at heq ⊢; linarith
        rcases (hK_iff lp.1 lp.2.1).mp (hall_line lp.1 lp.2.1 hlp_on) with ⟨hc, hr⟩
        exact (hmem_cand (lp.1, lp.2.1)
          (hcand_br b₀.1 (List.mem_toFinset.mp b₀.2.1) r hrR hne_br)).trans
          (hK_le lp.1 lp.2.1 hc hr)
    · -- Case 3: vertex `(x*, y*) ∈ K_{b₀}` where two non-parallel defining lines `i, j ∈ S` meet.
      rcases hVertex with ⟨i, hiS, j, hjS, hdet, xStar, yStar, hi_eq, hj_eq, hStar_feas⟩
      rcases (hK_iff xStar yStar).mp hStar_feas with ⟨hcell_s, hrok_s⟩
      -- Split on whether `(x*, y*)` lies on the boundary `∂ F_{b₀}` or in `int(F_{b₀})`.
      by_cases hbdry : ∃ w ∈ B.toFinset, w ≠ b₀.1 ∧
          dualPlaneEval w xStar yStar = dualPlaneEval b₀.1 xStar yStar
      · -- Vertex lies on `∂ F_{b₀}`: find an incident active edge `e` of `upperEnvelopeGraph`.
        rcases exists_adj_edge_of_boundary b₀ xStar yStar hcell_s hbdry with
          ⟨b₁, hadj, heq_b1, dx, dy, hd_ne, hline_b1, ε, hε_pos, hray_strict⟩
        have hxy1 : b₀.1 0 ≠ b₁.1 0 ∨ b₀.1 1 ≠ b₁.1 1 := strictFace_xy_ne hadj.1
        -- Get the oriented active edge `e ∈ activeEdgesT B` and parameter `tStar` for `(x*, y*)`.
        have hedge_info : ∃ e ∈ (activeEdgesT B).ret,
            (e.b₁ = b₀.1 ∧ e.b₂ = b₁.1 ∨ e.b₁ = b₁.1 ∧ e.b₂ = b₀.1) ∧
            ∃ tStar : ℝ, xStar = e.px + tStar * e.dx ∧ yStar = e.py + tStar * e.dy ∧
              InClosedOpt e.tLo e.tHi tStar ∧
              (InOpenOpt e.tLo e.tHi tStar →
                ∀ w ∈ B,
                  (w 0 - e.b₁ 0) * e.dx + (w 1 - e.b₁ 1) * e.dy ≠ 0 →
                    dualPlaneEval w xStar yStar < dualPlaneEval b₀.1 xStar yStar) := by
          -- Common proof helper for either orientation `(u, v)` of `{b₀, b₁}`.
          have horient : ∀ (u v : StrictFace B.toFinset),
              (upperEnvelopeGraph B.toFinset).Adj u v → LexXY u.1 v.1 →
              (u = b₀ ∧ v = b₁ ∨ u = b₁ ∧ v = b₀) →
              ∃ e ∈ (activeEdgesT B).ret,
                e.b₁ = u.1 ∧ e.b₂ = v.1 ∧
                ∃ tStar : ℝ, xStar = e.px + tStar * e.dx ∧ yStar = e.py + tStar * e.dy ∧
                  InClosedOpt e.tLo e.tHi tStar ∧
                  (InOpenOpt e.tLo e.tHi tStar →
                    ∀ w ∈ B,
                      (w 0 - e.b₁ 0) * e.dx + (w 1 - e.b₁ 1) * e.dy ≠ 0 →
                        dualPlaneEval w xStar yStar < dualPlaneEval b₀.1 xStar yStar) := by
            intro u v huv hlex huv_eq
            rcases activeEdgesT_complete huv hlex with
              ⟨e, he_mem, hb1e, hb2e, hpx, hpy, hdx, hdy, hopen_iff, hclosed_iff⟩
            have heq_uv : dualPlaneEval u.1 xStar yStar = dualPlaneEval v.1 xStar yStar := by
              rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact heq_b1
              · exact heq_b1.symm
            rcases lineParam_surj (lexXY_xy_ne hlex) heq_uv with ⟨tStar, hxS, hyS⟩
            refine ⟨e, he_mem, hb1e, hb2e, tStar, by rw [hpx, hdx]; exact hxS,
              by rw [hpy, hdy]; exact hyS, ?_, ?_⟩
            · rw [hclosed_iff tStar]
              intro w hwB _ _
              rw [← hxS, ← hyS]
              have hle := hcell_s w (List.mem_toFinset.mpr hwB)
              rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hle
              · rw [← heq_b1]; exact hle
            · intro hopen w hwB haw
              have hlt := (hopen_iff tStar).mp hopen w hwB (by rwa [hb1e, hdx, hdy] at haw)
              rw [← hxS, ← hyS] at hlt
              rcases huv_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
              · exact hlt
              · rw [heq_b1]; exact hlt
          rcases lexXY_total_of_xy_ne hxy1 with hlex | hlex
          · rcases horient b₀ b₁ hadj hlex (Or.inl ⟨rfl, rfl⟩) with
              ⟨e, he, h1, h2, tS, hx, hy, hcl, hop⟩
            exact ⟨e, he, Or.inl ⟨h1, h2⟩, tS, hx, hy, hcl, hop⟩
          · rcases horient b₁ b₀ hadj.symm hlex (Or.inr ⟨rfl, rfl⟩) with
              ⟨e, he, h1, h2, tS, hx, hy, hcl, hop⟩
            exact ⟨e, he, Or.inr ⟨h1, h2⟩, tS, hx, hy, hcl, hop⟩
        rcases hedge_info with ⟨e, he_mem, he_ends, tStar, hxS, hyS, hcl_s, hop_s⟩
        -- Check if `tStar` equals `e.tLo` or `e.tHi` (BBB endpoint), or lies strictly inside!
        by_cases hlo : e.tLo = some tStar
        · rw [hxS, hyS] at hcell_s hrok_s
          exact (hmem_cand _ (hcand_edge_lo e he_mem tStar hlo)).trans (hK_le _ _ hcell_s hrok_s)
        · by_cases hhi : e.tHi = some tStar
          · rw [hxS, hyS] at hcell_s hrok_s
            exact (hmem_cand _ (hcand_edge_hi e he_mem tStar hhi)).trans (hK_le _ _ hcell_s hrok_s)
          · -- Then `InOpenOpt e.tLo e.tHi tStar` holds!
            have hopen_s : InOpenOpt e.tLo e.tHi tStar := by
              refine ⟨fun a ha ↦ lt_of_le_of_ne (hcl_s.1 a ha) (fun h ↦ hlo (h ▸ ha)),
                fun b hb ↦ lt_of_le_of_ne (hcl_s.2 b hb) (fun h ↦ hhi (h.symm ▸ hb))⟩
            -- At least one of `i, j` is NOT parallel to `e` (since `i, j` are non-parallel to each
            -- other!), and that constraint CANNOT be in `B` (since every non-parallel `w ∈ B` has
            -- strict inequality `w*(x*, y*) < b₀*(x*, y*)`)! So it MUST be `Sum.inr r` (`r ∈ Rok`)!
            have hnonpar_one : (aF i * e.dx + bF i * e.dy ≠ 0) ∨
              (aF j * e.dx + bF j * e.dy ≠ 0) := by
              by_contra h; push Not at h
              have he_dne : e.dx ≠ 0 ∨ e.dy ≠ 0 := by
                have hmem_e := (activeEdgesT_sound_and_len hB).1 e he_mem
                rcases lexXY_xy_ne hmem_e.2.2.1 with hx | hy
                · right; rw [hmem_e.2.2.2.2.2.2.1]; exact sub_ne_zero.mpr hx.symm
                · left; rw [hmem_e.2.2.2.2.2.1]; exact neg_ne_zero.mpr (sub_ne_zero.mpr hy.symm)
              have h1 : (aF i * bF j - bF i * aF j) * e.dx = 0 := by
                linear_combination bF j * h.1 - bF i * h.2
              have h2 : (aF i * bF j - bF i * aF j) * e.dy = 0 := by
                linear_combination -aF j * h.1 + aF i * h.2
              rcases he_dne with hdx | hdy
              · exact hdet ((mul_eq_zero.mp h1).resolve_right hdx)
              · exact hdet ((mul_eq_zero.mp h2).resolve_right hdy)
            have hfind_r : ∀ k ∈ S, aF k * xStar + bF k * yStar = cF k →
                aF k * e.dx + bF k * e.dy ≠ 0 →
                ∃ r ∈ R, let ar := (r 0 - e.b₁ 0) * e.dx + (r 1 - e.b₁ 1) * e.dy
                  let cr := dualPlaneEval r e.px e.py - dualPlaneEval e.b₁ e.px e.py
                  ar ≠ 0 ∧ tStar = -cr / ar := by
              intro k hkS hk_eq hk_np
              have hmem_e := (activeEdgesT_sound_and_len hB).1 e he_mem
              have he_slope0 : (e.b₂ 0 - e.b₁ 0) * e.dx + (e.b₂ 1 - e.b₁ 1) * e.dy = 0 := by
                rw [hmem_e.2.2.2.2.2.1, hmem_e.2.2.2.2.2.2.1, lineParam_dx, lineParam_dy]; ring
              have he_base_eq : dualPlaneEval e.b₁ e.px e.py = dualPlaneEval e.b₂ e.px e.py := by
                have h := lineParam_eval_eq (lexXY_xy_ne hmem_e.2.2.1) 0
                simp only [zero_mul, add_zero] at h
                rw [hmem_e.2.2.2.1, hmem_e.2.2.2.2.1]; exact h
              rcases Finset.mem_union.mp hkS with hkB | hkR
              · exfalso
                rcases Finset.mem_image.mp hkB with ⟨w, hwB, rfl⟩
                have hwL : w ∈ B := List.mem_toFinset.mp hwB
                have haw : (w 0 - e.b₁ 0) * e.dx + (w 1 - e.b₁ 1) * e.dy ≠ 0 := by
                  simp only [aF, bF] at hk_np
                  rcases he_ends with ⟨h1, _⟩ | ⟨h1, h2⟩
                  · rwa [h1]
                  · have hdiff : (w 0 - e.b₁ 0) * e.dx + (w 1 - e.b₁ 1) * e.dy =
                        ((w 0 - b₀.1 0) * e.dx + (w 1 - b₀.1 1) * e.dy) +
                        ((e.b₂ 0 - e.b₁ 0) * e.dx + (e.b₂ 1 - e.b₁ 1) * e.dy) := by
                      rw [h2]; ring
                    rw [hdiff, he_slope0, add_zero]; exact hk_np
                have hlt := hop_s hopen_s w hwL haw
                simp only [aF, bF, cF, dualPlaneEval_eq] at hk_eq hlt
                linarith
              · rcases Finset.mem_image.mp hkR with ⟨r, hrRok, rfl⟩
                have hrR : r ∈ R := List.mem_toFinset.mp (Finset.mem_filter.mp hrRok).1
                have har : (r 0 - e.b₁ 0) * e.dx + (r 1 - e.b₁ 1) * e.dy ≠ 0 := by
                  simp only [aF, bF] at hk_np
                  rcases he_ends with ⟨h1, _⟩ | ⟨h1, h2⟩
                  · rw [h1]; intro h0; apply hk_np; linarith
                  · have hdiff : (r 0 - e.b₁ 0) * e.dx + (r 1 - e.b₁ 1) * e.dy =
                        ((r 0 - b₀.1 0) * e.dx + (r 1 - b₀.1 1) * e.dy) +
                        ((e.b₂ 0 - e.b₁ 0) * e.dx + (e.b₂ 1 - e.b₁ 1) * e.dy) := by
                      rw [h2]; ring
                    rw [hdiff, he_slope0, add_zero]; intro h0; apply hk_np; linarith
                refine ⟨r, hrR, har, ?_⟩
                have heq_r : dualPlaneEval r xStar yStar = dualPlaneEval e.b₁ xStar yStar := by
                  have h1 : dualPlaneEval r xStar yStar = dualPlaneEval b₀.1 xStar yStar := by
                    simp only [aF, bF, cF, dualPlaneEval_eq] at hk_eq ⊢; linarith
                  rw [h1]
                  rcases he_ends with ⟨h2, _⟩ | ⟨h2, _⟩
                  · rw [h2]
                  · rw [h2]; exact heq_b1
                have hexp : dualPlaneEval r xStar yStar - dualPlaneEval e.b₁ xStar yStar =
                    (dualPlaneEval r e.px e.py - dualPlaneEval e.b₁ e.px e.py) +
                    tStar * ((r 0 - e.b₁ 0) * e.dx + (r 1 - e.b₁ 1) * e.dy) := by
                  rw [hxS, hyS]; simp only [dualPlaneEval_eq]; ring
                rw [heq_r, sub_self] at hexp
                rw [eq_div_iff har]; linarith
            have hex_r : ∃ r ∈ R, let ar := (r 0 - e.b₁ 0) * e.dx + (r 1 - e.b₁ 1) * e.dy
                let cr := dualPlaneEval r e.px e.py - dualPlaneEval e.b₁ e.px e.py
                ar ≠ 0 ∧ tStar = -cr / ar := by
              rcases hnonpar_one with h1 | h2
              · exact hfind_r i hiS hi_eq h1
              · exact hfind_r j hjS hj_eq h2
            rcases hex_r with ⟨r, hrR, har, htStar_eq⟩
            have hmem_bbr := hcand_edge_bbr e he_mem r hrR har
            rw [← htStar_eq, ← hxS, ← hyS] at hmem_bbr
            exact (hmem_cand (xStar, yStar) hmem_bbr).trans (hK_le xStar yStar hcell_s hrok_s)
      · -- Vertex lies strictly in `int(F_{b₀})`: both `i` and `j` MUST come from `Rok` (BRR)!
        push Not at hbdry
        have hi_red : ∃ r₁ ∈ Rok, i = Sum.inr r₁ := by
          rcases Finset.mem_union.mp hiS with hiB | hiR
          · exfalso
            rcases Finset.mem_image.mp hiB with ⟨w, hwB, rfl⟩
            have hne_wb : w ≠ b₀.1 := by
              intro h; subst h; simp only [aF, bF, sub_self, zero_mul] at hdet
              exact hdet rfl
            have heq_w : dualPlaneEval w xStar yStar = dualPlaneEval b₀.1 xStar yStar := by
              simp only [aF, bF, cF, dualPlaneEval_eq] at hi_eq ⊢; linarith
            exact hbdry w hwB hne_wb heq_w
          · rcases Finset.mem_image.mp hiR with ⟨r₁, hr₁, rfl⟩; exact ⟨r₁, hr₁, rfl⟩
        have hj_red : ∃ r₂ ∈ Rok, j = Sum.inr r₂ := by
          rcases Finset.mem_union.mp hjS with hjB | hjR
          · exfalso
            rcases Finset.mem_image.mp hjB with ⟨w, hwB, rfl⟩
            have hne_wb : w ≠ b₀.1 := by
              intro h; subst h; simp only [aF, bF, sub_self, mul_zero] at hdet
              exact hdet rfl
            have heq_w : dualPlaneEval w xStar yStar = dualPlaneEval b₀.1 xStar yStar := by
              simp only [aF, bF, cF, dualPlaneEval_eq] at hj_eq ⊢; linarith
            exact hbdry w hwB hne_wb heq_w
          · rcases Finset.mem_image.mp hjR with ⟨r₂, hr₂, rfl⟩; exact ⟨r₂, hr₂, rfl⟩
        rcases hi_red with ⟨r₁, hr₁Rok, rfl⟩
        rcases hj_red with ⟨r₂, hr₂Rok, rfl⟩
        have hr₁R : r₁ ∈ R := List.mem_toFinset.mp (Finset.mem_filter.mp hr₁Rok).1
        have hr₂R : r₂ ∈ R := List.mem_toFinset.mp (Finset.mem_filter.mp hr₂Rok).1
        have hne12 : r₁ 0 ≠ r₂ 0 ∨ r₁ 1 ≠ r₂ 1 := by
          by_contra h; push Not at h
          apply hdet; simp only [aF, bF, h.1, h.2]; ring
        have heq1 : dualPlaneEval b₀.1 xStar yStar = dualPlaneEval r₁ xStar yStar := by
          simp only [aF, bF, cF, dualPlaneEval_eq] at hi_eq ⊢; linarith
        have heq2 : dualPlaneEval b₀.1 xStar yStar = dualPlaneEval r₂ xStar yStar := by
          simp only [aF, bF, cF, dualPlaneEval_eq] at hj_eq ⊢; linarith
        rcases lineParam_surj hne12 (heq1.symm.trans heq2) with ⟨tStar, hxS, hyS⟩
        set lp := lineParam r₁ r₂
        set res := B.foldl (brrIntervalStep r₁ r₂) (true, none, none)
        have hbrr_spec := foldl_brrIntervalStep_spec r₁ r₂ B (true, none, none)
        have htStar_in : res.1 = true ∧ InClosedOpt res.2.1 res.2.2 tStar := by
          rw [hbrr_spec.1 tStar]
          refine ⟨rfl, ⟨by simp, by simp⟩, fun b hbB ↦ ?_⟩
          rw [← hxS, ← hyS, ← heq1]
          exact hcell_s b (List.mem_toFinset.mpr hbB)
        set ab₀ := (b₀.1 0 - r₁ 0) * lp.2.2.1 + (b₀.1 1 - r₁ 1) * lp.2.2.2
        set cb₀ := dualPlaneEval b₀.1 lp.1 lp.2.1 - dualPlaneEval r₁ lp.1 lp.2.1
        have hab₀_ne : ab₀ ≠ 0 := by
          intro h0; apply hdet
          simp only [ab₀, lp, lineParam_dx, lineParam_dy, aF, bF] at h0 ⊢; linarith
        have htStar_eq : tStar = -cb₀ / ab₀ := by
          have hexp : dualPlaneEval b₀.1 xStar yStar - dualPlaneEval r₁ xStar yStar =
              cb₀ + tStar * ab₀ := by
            rw [hxS, hyS]; simp only [cb₀, ab₀, dualPlaneEval_eq]; ring
          rw [heq1, sub_self] at hexp
          rw [eq_div_iff hab₀_ne]; linarith
        have hmem_brr : (xStar, yStar) ∈ (brrCandidatesT R B).ret := by
          have hbound := hbrr_spec.2 b₀.1 (List.mem_toFinset.mp b₀.2.1)
          have hpt_eq : (xStar, yStar) = (lp.1 + tStar * lp.2.2.1, lp.2.1 + tStar * lp.2.2.2) :=
            Prod.ext hxS hyS
          rw [hpt_eq]
          apply mem_brrCandidatesT_of_lo_hi hr₁R hr₂R hne12
          rcases lt_or_gt_of_ne hab₀_ne with hneg | hpos
          · left
            rcases hbound.2 hneg with ⟨lo, hlo, hle_lo⟩
            have hlo_le : lo ≤ tStar := htStar_in.2.1 lo hlo
            have hlo_eq : lo = tStar := le_antisymm hlo_le (htStar_eq ▸ hle_lo)
            rwa [← hlo_eq]
          · right
            rcases hbound.1 hpos with ⟨hi, hhi, hhi_le⟩
            have hle_hi : tStar ≤ hi := htStar_in.2.2 hi hhi
            have hhi_eq : hi = tStar := le_antisymm (htStar_eq ▸ hhi_le) hle_hi
            rwa [← hhi_eq]
        exact (hmem_cand (xStar, yStar) (hcand_brr _ hmem_brr)).trans
          (hK_le xStar yStar hcell_s hrok_s)
  · -- Time bound: `≤ 90 * (n³ + 1)`.
    simp only [TimeM.time_bind]
    have hc := halfplaneDirCandsT_len_and_time (R := R) hB
    set n := R.length + B.length
    have hinit_t : (evalDualSlopeT R bHead bTail (0, 0)).time ≤ 2 * n + 4 := hinit.2.2.2
    have hf_step : ∀ (best : Plane3 × ℕ) (xy : ℝ × ℝ),
        (do let cur ← evalDualSlopeT R bHead bTail xy; TimeM.tick 1
            pure (if cur.2 < best.2 then cur else best)).time ≤ 2 * n + 5 := by
      intro best xy
      simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
      have h1 := (evalDualSlopeT_spec hR bHead bTail xy).2.2.2
      dsimp only [n, B]
      omega
    have hfold_t := time_foldlT_le (fun (best : Plane3 × ℕ) (xy : ℝ × ℝ) ↦ do
        let cur ← evalDualSlopeT R bHead bTail xy; TimeM.tick 1
        pure (if cur.2 < best.2 then cur else best)) (2 * n + 5) hf_step
      (evalDualSlopeT R bHead bTail (0, 0)).ret (halfplaneDirCandsT R B).ret
    have hmul : (halfplaneDirCandsT R B).ret.length * (2 * n + 5 + 1) ≤
        (10 * n ^ 2 + 10) * (2 * n + 6) := Nat.mul_le_mul_right _ hc.1
    have hp1 : n ≤ n ^ 3 + 1 := by
      rcases eq_or_ne n 0 with hn | hne
      · rw [hn]; omega
      · exact (Nat.le_self_pow (by decide : 3 ≠ 0) n).trans (Nat.le_succ _)
    have hp2 : n ^ 2 ≤ n ^ 3 + 1 := by
      rcases eq_or_ne n 0 with hn | hne
      · rw [hn]; omega
      · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hne) (by decide : 2 ≤ 3)).trans
          (Nat.le_succ _)
    have hexp : (10 * n ^ 2 + 10) * (2 * n + 6) = 20 * n ^ 3 + 60 * n ^ 2 + 20 * n + 60 := by ring
    change (halfplaneDirCandsT R B).time + ((evalDualSlopeT R bHead bTail (0, 0)).time +
      (foldlT (fun (best : Plane3 × ℕ) (xy : ℝ × ℝ) ↦ do
        let cur ← evalDualSlopeT R bHead bTail xy; TimeM.tick 1
        pure (if cur.2 < best.2 then cur else best))
        (evalDualSlopeT R bHead bTail (0, 0)).ret (halfplaneDirCandsT R B).ret).time) ≤ _
    dsimp only [n, B] at *
    omega

/-! ## Theorem 4.1: Full `O(n³)` Halfplane Solvers (`OutlierMode.red` and `OutlierMode.blue`) -/

/-- Exact `O(n³)` algorithm finding an optimal halfplane classifier minimizing `k_R` with `k_B = 0`
(`main.tex:783-810`). -/
public noncomputable def solveHalfplaneRedT (R B : List Point3) : TimeM ℕ Plane3 := by
  classical
  exact match B with
  | [] => do
    let maxZ ← foldlT (fun acc r ↦ stepT 1 (max acc (r 2))) 0 R
    TimeM.tick 1
    let e3 : Point3 := mkPoint3 0 0 1
    pure ⟨e3, maxZ + 1, (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inr (Or.inr one_ne_zero))⟩
  | bHead :: bTail => do
    let dirs : List (Fin 6) := [0, 1, 2, 3, 4, 5]
    let d0 ← solveHalfplaneDirT R bHead bTail
    let best ← foldlT (fun (cur : Plane3 × ℕ) (k : Fin 6) ↦ do
      let Rk ← mapT (fun r ↦ stepT 1 (axisTransform k r)) R
      let bHk := axisTransform k bHead
      let bTk ← mapT (fun b ↦ stepT 1 (axisTransform k b)) bTail
      let res ← solveHalfplaneDirT Rk bHk bTk
      TimeM.tick 1
      let hPull := pullbackPlane k res.1
      pure (if res.2 < cur.2 then (hPull, res.2) else cur)) d0 dirs
    pure best.1

/-- **Theorem 4.1 (Halfplane, minimizing `k_R`, `O(n³)`)** (`main.tex:808-810`): for any finite
nodup point sets `R, B ⊆ ℝ³` (`n = |R| + |B|`), `solveHalfplaneRedT` computes an optimal halfplane
classifier minimizing red outliers with zero blue outliers in `O(n³)` Real-RAM ticks
(`≤ 1800 * (n³ + 1)`), with zero general-position assumptions. -/
public theorem theorem_4_1_halfplane_red (R B : List Point3) (hR : R.Nodup) (hB : B.Nodup) :
    IsOptimalClassifier Plane3.closedHalfspace .red R.toFinset B.toFinset
      (solveHalfplaneRedT R B).ret ∧
    (solveHalfplaneRedT R B).time ≤ 1800 * ((R.length + B.length) ^ 3 + 1) := by
  classical
  cases B with
  | nil =>
    unfold solveHalfplaneRedT
    constructor
    · simp only [TimeM.ret_bind, TimeM.ret_pure, ret_foldlT, ret_stepT]
      have hmax : ∀ (xs : List Point3) (init : ℝ),
          ∀ r ∈ xs, r 2 ≤ xs.foldl (fun acc p ↦ max acc (p 2)) init := by
        intro xs; induction xs with
        | nil => intro _ _ h; simp at h
        | cons x xs ih =>
          intro init r hr; simp only [List.foldl_cons]
          have hle_init : ∀ (a : ℝ) (ys : List Point3),
              a ≤ ys.foldl (fun acc p ↦ max acc (p 2)) a := by
            intro a ys; induction ys generalizing a with
            | nil => exact le_rfl
            | cons y ys ihy =>
              simp only [List.foldl_cons]; exact (le_max_left _ _).trans (ihy _)
          rcases List.mem_cons.mp hr with rfl | hr'
          · exact (le_max_right _ _).trans (hle_init _ xs)
          · exact ih _ r hr'
      have hred0 : redOutliers R.toFinset
          (Plane3.mk (mkPoint3 0 0 1) (R.foldl (fun acc r ↦ max acc (r 2)) 0 + 1)
            ((mkPoint3_ne_zero_iff _ _ _).mpr (Or.inr (Or.inr one_ne_zero)))).closedHalfspace =
              0 := by
        rw [redOutliers_eq_zero_iff]
        intro r hr hint
        rw [Plane3.interior_closedHalfspace, Plane3.mem_openHalfspace] at hint
        have hdot : inner ℝ (mkPoint3 0 0 1) r = r 2 := by rw [inner_point3]; simp
        simp only [hdot] at hint
        have hle := hmax R 0 r (List.mem_toFinset.mp hr)
        linarith
      rw [isOptimalClassifier_iff]
      refine ⟨by simp [blueOutliers_eq_zero_iff], fun _ _ ↦ by simp [hred0]⟩
    · simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero, List.length_nil]
      have hf := time_foldlT_le (fun acc r ↦ stepT 1 (max acc (r 2))) 1
        (fun _ _ ↦ by simp [time_stepT]) 0 R
      have hp1 : R.length ≤ R.length ^ 3 + 1 := by
        rcases eq_or_ne R.length 0 with h0 | hne
        · rw [h0]; omega
        · exact (Nat.le_self_pow (by decide : 3 ≠ 0) R.length).trans (Nat.le_succ _)
      change (foldlT (fun acc r ↦ stepT 1 (max acc (r 2))) 0 R).time + 1 ≤ _
      omega
  | cons bHead bTail =>
    set B := bHead :: bTail
    set n := R.length + B.length
    have hdir0 := solveHalfplaneDirT_spec hR bHead bTail hB
    let dirStep : Plane3 × ℕ → Fin 6 → TimeM ℕ (Plane3 × ℕ) := fun cur k ↦ do
      let Rk ← mapT (fun r ↦ stepT 1 (axisTransform k r)) R
      let bHk := axisTransform k bHead
      let bTk ← mapT (fun b ↦ stepT 1 (axisTransform k b)) bTail
      let res ← solveHalfplaneDirT Rk bHk bTk
      TimeM.tick 1
      let hPull := pullbackPlane k res.1
      pure (if res.2 < cur.2 then (hPull, res.2) else cur)
    have hfold_dirs : ∀ (ds : List (Fin 6)) (init : Plane3 × ℕ),
        blueOutliers B.toFinset init.1.closedHalfspace = 0 →
        init.2 = redOutliers R.toFinset init.1.closedHalfspace →
        let res := (foldlT dirStep init ds).ret
        blueOutliers B.toFinset res.1.closedHalfspace = 0 ∧
        res.2 = redOutliers R.toFinset res.1.closedHalfspace ∧
        res.2 ≤ init.2 ∧
        ∀ k ∈ ds,
          let Rk := R.map (axisTransform k)
          let bHk := axisTransform k bHead
          let bTk := bTail.map (axisTransform k)
          res.2 ≤ (solveHalfplaneDirT Rk bHk bTk).ret.2 := by
      intro ds
      induction ds with
      | nil =>
        intro init hb hsc
        rw [ret_foldlT, List.foldl_nil]
        exact ⟨hb, hsc, le_rfl, fun _ h ↦ by simp at h⟩
      | cons k ds ih =>
        intro init hb hsc
        have hRk_nd : (R.map (axisTransform k)).Nodup := hR.map (axisTransform_injective k)
        have hBk_nd : (axisTransform k bHead :: bTail.map (axisTransform k)).Nodup := by
          change (B.map (axisTransform k)).Nodup
          exact hB.map (axisTransform_injective k)
        have hdk := solveHalfplaneDirT_spec hRk_nd (axisTransform k bHead)
          (bTail.map (axisTransform k)) hBk_nd
        set resk := (solveHalfplaneDirT (R.map (axisTransform k)) (axisTransform k bHead)
          (bTail.map (axisTransform k))).ret
        have hmapR : (mapT (fun r ↦ stepT 1 (axisTransform k r)) R).ret =
            R.map (axisTransform k) := by rw [ret_mapT]; simp only [ret_stepT]
        have hmapB : (mapT (fun b ↦ stepT 1 (axisTransform k b)) bTail).ret =
            bTail.map (axisTransform k) := by rw [ret_mapT]; simp only [ret_stepT]
        have hR_img : (R.map (axisTransform k)).toFinset = R.toFinset.image (axisTransform k) := by
          ext x; simp
        have hB_img : (axisTransform k bHead :: bTail.map (axisTransform k)).toFinset =
            B.toFinset.image (axisTransform k) := by
          ext x; simp [B]
        have hpull_B : blueOutliers B.toFinset (pullbackPlane k resk.1).closedHalfspace = 0 := by
          rw [blueOutliers_pullbackPlane, ← hB_img]; exact hdk.1
        have hpull_R : resk.2 =
          redOutliers R.toFinset (pullbackPlane k resk.1).closedHalfspace := by
          rw [redOutliers_pullbackPlane, ← hR_img]; exact hdk.2.1
        have hdir_ret : (dirStep init k).ret =
            if resk.2 < init.2 then (pullbackPlane k resk.1, resk.2) else init := by
          dsimp only [dirStep]
          simp only [TimeM.ret_bind, TimeM.ret_pure, hmapR, hmapB, resk]
        have hnxt : blueOutliers B.toFinset (dirStep init k).ret.1.closedHalfspace = 0 ∧
            (dirStep init k).ret.2 =
              redOutliers R.toFinset (dirStep init k).ret.1.closedHalfspace ∧
            (dirStep init k).ret.2 ≤ init.2 ∧ (dirStep init k).ret.2 ≤ resk.2 := by
          rw [hdir_ret]
          split_ifs with hlt
          · exact ⟨hpull_B, hpull_R, hlt.le, le_rfl⟩
          · exact ⟨hb, hsc, le_rfl, not_lt.mp hlt⟩
        have hrec := ih (dirStep init k).ret hnxt.1 hnxt.2.1
        have hcons_ret : (foldlT dirStep init (k :: ds)).ret =
            (foldlT dirStep (dirStep init k).ret ds).ret := by
          rw [ret_foldlT, ret_foldlT, List.foldl_cons]
        rw [hcons_ret]
        refine ⟨hrec.1, hrec.2.1, hrec.2.2.1.trans hnxt.2.2.1, fun j hj ↦ ?_⟩
        rcases List.mem_cons.mp hj with rfl | hj'
        · exact hrec.2.2.1.trans hnxt.2.2.2
        · exact hrec.2.2.2 j hj'
    have hret_eq : (solveHalfplaneRedT R B).ret =
        (foldlT dirStep (solveHalfplaneDirT R bHead bTail).ret [0, 1, 2, 3, 4, 5]).ret.1 := by
      unfold solveHalfplaneRedT; rfl
    constructor
    · -- Optimality.
      rw [hret_eq]
      have hfin := hfold_dirs [0, 1, 2, 3, 4, 5] (solveHalfplaneDirT R bHead bTail).ret
        hdir0.1 hdir0.2.1
      rw [isOptimalClassifier_iff]
      refine ⟨(isFeasibleFor_red _ _ _).mpr hfin.1, fun h' hh' ↦ ?_⟩
      simp only [outlierScore_red]
      rw [← hfin.2.1]
      rcases exists_axisTransform_normal_pos h'.normal_ne_zero with ⟨k, hk_pos⟩
      have hk_mem : k ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by fin_cases k <;> simp
      have hle_k := hfin.2.2.2 k hk_mem
      have hRk_nd : (R.map (axisTransform k)).Nodup := hR.map (axisTransform_injective k)
      have hBk_nd : (axisTransform k bHead :: bTail.map (axisTransform k)).Nodup := by
        change (B.map (axisTransform k)).Nodup
        exact hB.map (axisTransform_injective k)
      have hdk := solveHalfplaneDirT_spec hRk_nd (axisTransform k bHead)
        (bTail.map (axisTransform k)) hBk_nd
      -- Push `h'` forward along `axisTransform k`, normalize to a `NonVerticalPlane`.
      let hPush := pushforwardPlane k h'
      let nPush := axisTransform k h'.normal
      have hPush_pos : 0 < nPush 2 := hk_pos
      have hPush_mem : ∀ p : Point3, p ∈ hPush.closedHalfspace ↔ h'.offset ≤ inner ℝ nPush p := by
        intro p
        rw [← axisTransform_inv k p, mem_pushforwardPlane_closedHalfspace,
          Plane3.mem_closedHalfspace, ← inner_axisTransform k h'.normal (axisTransformInv k p),
          axisTransform_inv]
      let x₀ : ℝ := -nPush 0 / nPush 2
      let y₀ : ℝ := -nPush 1 / nPush 2
      let c₀ : ℝ := h'.offset / nPush 2
      let hNV : NonVerticalPlane := ⟨x₀, y₀, c₀⟩
      have hNV_closed : hNV.toPlane3Above.closedHalfspace = hPush.closedHalfspace := by
        ext p
        rw [NonVerticalPlane.mem_toPlane3Above_closedHalfspace, primal_ge_iff_dual_le,
          dualPlaneEval_eq, hPush_mem, inner_point3]
        simp only [hNV, NonVerticalPlane.dualPoint_zero, NonVerticalPlane.dualPoint_one,
          NonVerticalPlane.dualPoint_two]
        dsimp only [x₀, y₀, c₀]
        have hpos := hPush_pos
        constructor
        · intro h
          have hmul := mul_le_mul_of_nonneg_right h hpos.le
          have hsimp : (p 0 * (-nPush 0 / nPush 2) + p 1 * (-nPush 1 / nPush 2) - p 2) * nPush 2 =
              -(nPush 0 * p 0 + nPush 1 * p 1 + nPush 2 * p 2) := by
            field_simp [hpos.ne']; ring
          have hc : (-(h'.offset / nPush 2)) * nPush 2 = -h'.offset := by
            field_simp [hpos.ne']
          linarith
        · intro h
          have hsimp : (p 0 * (-nPush 0 / nPush 2) + p 1 * (-nPush 1 / nPush 2) - p 2) * nPush 2 =
              -(nPush 0 * p 0 + nPush 1 * p 1 + nPush 2 * p 2) := by
            field_simp [hpos.ne']; ring
          have hc : (-(h'.offset / nPush 2)) * nPush 2 = -h'.offset := by
            field_simp [hpos.ne']
          exact (mul_le_mul_iff_left₀ hpos).mp (by rw [hsimp, hc]; linarith)
      have hB_img : (axisTransform k bHead :: bTail.map (axisTransform k)).toFinset =
          B.toFinset.image (axisTransform k) := by ext x; simp [B]
      have hR_img : (R.map (axisTransform k)).toFinset = R.toFinset.image (axisTransform k) := by
        ext x; simp
      have hBne_k : (axisTransform k bHead :: bTail.map (axisTransform k)).toFinset.Nonempty :=
        ⟨axisTransform k bHead, by simp⟩
      have hz_le : upperEnvelope _ hBne_k x₀ y₀ ≤ -c₀ := by
        rw [upperEnvelope_le_iff]
        intro b hb
        have hb0 : blueOutliers (B.toFinset.image (axisTransform k)) hPush.closedHalfspace = 0 := by
          rw [blueOutliers_pushforwardPlane]; exact (isFeasibleFor_red _ _ _).mp hh'
        have hb_mem : b ∈ hPush.closedHalfspace :=
          (blueOutliers_eq_zero_iff.mp hb0) b (hB_img ▸ hb)
        rw [← hNV_closed, NonVerticalPlane.mem_toPlane3Above_closedHalfspace,
          primal_ge_iff_dual_le] at hb_mem
        simpa [hNV] using hb_mem
      have hmono_R : redOutliers (R.map (axisTransform k)).toFinset
          ((NonVerticalPlane.ofDualPoint
            (mkPoint3 x₀ y₀ (upperEnvelope _ hBne_k x₀ y₀))).toPlane3Above).closedHalfspace ≤
          redOutliers R.toFinset h'.closedHalfspace := by
        rw [← redOutliers_pushforwardPlane k R.toFinset h', ← hR_img, ← hNV_closed]
        apply redOutliers_le_of_subset
        intro r _ hr_int
        rw [Plane3.interior_closedHalfspace, NonVerticalPlane.mem_toPlane3Above_openHalfspace,
          primal_above_iff_dual_below, NonVerticalPlane.dualPoint_ofDualPoint,
          mkPoint3_zero, mkPoint3_one, mkPoint3_two] at hr_int
        rw [Plane3.interior_closedHalfspace, NonVerticalPlane.mem_toPlane3Above_openHalfspace,
          primal_above_iff_dual_below]
        simp only [hNV, NonVerticalPlane.dualPoint_zero, NonVerticalPlane.dualPoint_one,
          NonVerticalPlane.dualPoint_two]
        linarith
      exact hle_k.trans ((hdk.2.2.1 x₀ y₀).trans hmono_R)
    · -- Time bound: `≤ 1800 * (n³ + 1)`.
      have hstep : ∀ (cur : Plane3 × ℕ) (k : Fin 6),
          (dirStep cur k).time ≤ 250 * n ^ 3 + 2 * n + 255 := by
        intro cur k
        dsimp only [dirStep]
        simp only [TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero]
        have hm1 := time_mapT_le (fun r ↦ stepT 1 (axisTransform k r)) 1
          (fun _ ↦ by simp [time_stepT]) R
        have hm2 := time_mapT_le (fun b ↦ stepT 1 (axisTransform k b)) 1
          (fun _ ↦ by simp [time_stepT]) bTail
        have hRk_nd : (R.map (axisTransform k)).Nodup := hR.map (axisTransform_injective k)
        have hBk_nd : (axisTransform k bHead :: bTail.map (axisTransform k)).Nodup := by
          change (B.map (axisTransform k)).Nodup
          exact hB.map (axisTransform_injective k)
        have hdk := (solveHalfplaneDirT_spec hRk_nd (axisTransform k bHead)
          (bTail.map (axisTransform k)) hBk_nd).2.2.2
        have hlen_eq : (R.map (axisTransform k)).length +
            (axisTransform k bHead :: bTail.map (axisTransform k)).length = n := by
          simp [n, B]
        have hmap1 : (mapT (fun r ↦ stepT 1 (axisTransform k r)) R).ret =
            R.map (axisTransform k) := by rw [ret_mapT]; simp only [ret_stepT]
        have hmap2 : (mapT (fun b ↦ stepT 1 (axisTransform k b)) bTail).ret =
            bTail.map (axisTransform k) := by rw [ret_mapT]; simp only [ret_stepT]
        rw [hmap1, hmap2]
        rw [hlen_eq] at hdk
        have hRle : R.length + bTail.length ≤ n := by simp [n, B]
        omega
      have hfold_t := time_foldlT_le dirStep (250 * n ^ 3 + 2 * n + 255) hstep
        (solveHalfplaneDirT R bHead bTail).ret [0, 1, 2, 3, 4, 5]
      simp only [List.length_cons, List.length_nil] at hfold_t
      have hp1 : n ≤ n ^ 3 + 1 := by
        rcases eq_or_ne n 0 with hn | hne
        · rw [hn]; omega
        · exact (Nat.le_self_pow (by decide : 3 ≠ 0) n).trans (Nat.le_succ _)
      have hd0_t := hdir0.2.2.2
      change ((solveHalfplaneDirT R bHead bTail).time +
        (foldlT dirStep (solveHalfplaneDirT R bHead bTail).ret [0, 1, 2, 3, 4, 5]).time) + 0 ≤ _
      dsimp only [n, B] at *
      omega

/-- Exact `O(n³)` algorithm finding an optimal halfplane classifier minimizing `k_B` with `k_R = 0`
(`main.tex:808-810`), obtained by exact `(R, B) ↦ (B, R)` and `h ↦ h.neg` symmetry. -/
public noncomputable def solveHalfplaneBlueT (R B : List Point3) : TimeM ℕ Plane3 := do
  let h ← solveHalfplaneRedT B R
  TimeM.tick 1
  pure h.neg

/-- **Theorem 4.1 (Halfplane, minimizing `k_B`, `O(n³)`)** (`main.tex:808-810`): for any finite
nodup point sets `R, B ⊆ ℝ³` (`n = |R| + |B|`), `solveHalfplaneBlueT` computes an optimal halfplane
classifier minimizing blue outliers with zero red outliers in `O(n³)` Real-RAM ticks
(`≤ 1801 * (n³ + 1)`), with zero general-position assumptions. -/
public theorem theorem_4_1_halfplane_blue (R B : List Point3) (hR : R.Nodup) (hB : B.Nodup) :
    IsOptimalClassifier Plane3.closedHalfspace .blue R.toFinset B.toFinset
      (solveHalfplaneBlueT R B).ret ∧
    (solveHalfplaneBlueT R B).time ≤ 1801 * ((R.length + B.length) ^ 3 + 1) := by
  have hsymm_R : ∀ (S : Finset Point3) (h : Plane3),
      redOutliers S h.neg.closedHalfspace = blueOutliers S h.closedHalfspace := by
    intro S h
    classical
    let L := S.toList
    have hLnd : L.Nodup := Finset.nodup_toList S
    have hLfin : L.toFinset = S := by ext x; simp [L]
    rw [← hLfin,
      redOutliers_toFinset_eq_countP hLnd _
        (fun p ↦ decide (p ∈ h.neg.openHalfspace))
        (fun p _ ↦ by rw [Plane3.interior_closedHalfspace, decide_eq_true_eq]),
      blueOutliers_toFinset_eq_countP hLnd _
        (fun p ↦ decide (p ∉ h.closedHalfspace))
        (fun p _ ↦ by rw [decide_eq_true_eq])]
    refine List.countP_congr (fun p _ ↦ ?_)
    simp only [decide_eq_true_eq, Plane3.mem_neg_openHalfspace, Plane3.mem_closedHalfspace, not_le]
  have hsymm_B : ∀ (S : Finset Point3) (h : Plane3),
      blueOutliers S h.neg.closedHalfspace = redOutliers S h.closedHalfspace := by
    intro S h
    have h1 := hsymm_R S h.neg
    rw [Plane3.neg_neg] at h1
    exact h1.symm
  rcases theorem_4_1_halfplane_red B R hB hR with ⟨hopt, htime⟩
  unfold solveHalfplaneBlueT
  simp only [TimeM.ret_bind, TimeM.ret_pure, TimeM.time_bind, TimeM.time_tick,
    TimeM.time_pure, add_zero]
  constructor
  · rw [isOptimalClassifier_iff] at hopt ⊢
    refine ⟨?_, fun h' hh' ↦ ?_⟩
    · simp only [isFeasibleFor_blue]
      rw [hsymm_R]
      exact (isFeasibleFor_red _ _ _).mp hopt.1
    · simp only [outlierScore_blue]
      rw [← hsymm_R B.toFinset ((solveHalfplaneRedT B R).ret.neg), Plane3.neg_neg,
        ← hsymm_R B.toFinset h']
      have hle := hopt.2 h'.neg (by
        simp only [isFeasibleFor_red]
        rw [hsymm_B]
        exact (isFeasibleFor_blue _ _ _).mp hh')
      simpa only [outlierScore_red] using hle
  · rw [add_comm B.length R.length] at htime
    omega

end Papers.arxiv_2607_19754
