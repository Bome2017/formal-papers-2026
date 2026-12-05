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
public import Papers.arxiv_2607_19754.UpperEnvelopePlanar
public import Papers.arxiv_2607_19754.HalfplaneCandidates
public import Papers.arxiv_2607_19754.IntervalSweep1D
public import Papers.arxiv_2607_19754.ConvexChain2D
public import Papers.arxiv_2607_19754.Poly2DChain

/-!
# Section 5.1: `O(n³ log n)` Slice Classification for Red Outliers (Theorem 5.1)

This module proves Theorem 5.1 (`main.tex:883-885`) of `arXiv:2607.19754`: given finite nodup sets
`R, B ⊆ ℝ³` of total size `n = |R| + |B|`, `solveSliceRedT R B` computes an optimal slice
classifier minimizing `k_R` subject to `k_B = 0` in `O(n³ log n)` Real-RAM ticks, with zero
general-position assumptions.

## Main definitions

- `sweepChainT`: `O(n² log n)` 1D maximum-overlap sweep along a single piecewise-linear boundary
  chain `f : PLChain` against `|R|` pairs of convex polygons `(P_r^+, P_r^-)`.
- `solveSliceRedDirT`: `O(n³ log n)` fixed-orientation solver maximizing correctly classified red
  points over all dual slopes `(x, y) ∈ ℝ²`.
- `pullbackSlice`, `pushforwardSlice`: signed-axis pullback/pushforward for `SliceClassifier`.
- `solveSliceRedT`: top-level 6-orientation `O(n³ log n)` optimal slice solver for red outliers.

## Main results

- `theorem_5_1_slice_red`: optimality and `O(n³ log n)` Real-RAM step bound for Theorem 5.1.
-/

namespace Papers.arxiv_2607_19754

open Cslib.Algorithms.Lean

/-! ## Elementary Arithmetic and List Helpers -/

private theorem length_flatMap_le {α β : Type} (xs : List α) (f : α → List β) (K : ℕ)
    (hK : ∀ x, (f x).length ≤ K) : (xs.flatMap f).length ≤ xs.length * K := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
    have hx := hK x; omega

private theorem clog2_mul12_sq_le (n : ℕ) :
    Nat.clog 2 (12 * n ^ 2) ≤ 2 * Nat.clog 2 (n + 2) + 4 := by
  set k := Nat.clog 2 (n + 2)
  have hk : n + 2 ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have h1 : 12 * n ^ 2 ≤ 16 * (n + 2) ^ 2 := by nlinarith
  have h2 : (n + 2) ^ 2 ≤ (2 ^ k) ^ 2 := Nat.pow_le_pow_left hk 2
  have h3 : 16 * (2 ^ k) ^ 2 = 2 ^ (2 * k + 4) := by
    rw [← pow_mul, pow_add, show (2 : ℕ) ^ 4 = 16 by decide, mul_comm 2 k, mul_comm 16]
  calc 12 * n ^ 2 ≤ 16 * (n + 2) ^ 2 := h1
    _ ≤ 16 * (2 ^ k) ^ 2 := Nat.mul_le_mul_left 16 h2
    _ = 2 ^ (2 * k + 4) := h3

private theorem clog2_four_le (n : ℕ) :
    Nat.clog 2 (4 * n) ≤ Nat.clog 2 (n + 2) + 2 := by
  set k := Nat.clog 2 (n + 2)
  have hk : n + 2 ≤ 2 ^ k := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
  rw [Nat.clog_le_iff_le_pow (by decide : 1 < 2)]
  have h3 : 4 * 2 ^ k = 2 ^ (k + 2) := by
    rw [pow_add, show (2 : ℕ) ^ 2 = 4 by decide, mul_comm]
  calc 4 * n ≤ 4 * (n + 2) := by omega
    _ ≤ 4 * 2 ^ k := Nat.mul_le_mul_left 4 hk
    _ = 2 ^ (k + 2) := h3

private theorem clog2_pos_add_two (n : ℕ) : 1 ≤ Nat.clog 2 (n + 2) := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (n + 2)
  by_contra h0
  have heq : Nat.clog 2 (n + 2) = 0 := by omega
  rw [heq, pow_zero] at h
  omega

/-- Number of red points in `R` outside the open slice interior at dual slope `(x, y)`. -/
public noncomputable def goodRedCount (R B : List Point3) (x y : ℝ) : ℕ := by
  classical
  exact R.countP (fun r ↦
    decide ((∀ b ∈ B, dualPlaneEval b x y ≤ dualPlaneEval r x y) ∨
            (∀ b ∈ B, dualPlaneEval r x y ≤ dualPlaneEval b x y)))

/-- Number of polygon pairs `(P_r^+, P_r^-)` in `polys` covering `(x, y)`. -/
public noncomputable def polyPairHitCount (polys : List (Poly2D × Poly2D)) (x y : ℝ) : ℕ := by
  classical
  exact polys.countP (fun pp ↦ decide (pp.1.mem x y ∨ pp.2.mem x y))

private theorem polyPairHitCount_nil (x y : ℝ) : polyPairHitCount [] x y = 0 := by
  unfold polyPairHitCount; rfl

private theorem polyPairHitCount_cons_of_mem (pp : Poly2D × Poly2D) (tl : List (Poly2D × Poly2D))
    {x y : ℝ} (h : pp.1.mem x y ∨ pp.2.mem x y) :
    polyPairHitCount (pp :: tl) x y = polyPairHitCount tl x y + 1 := by
  unfold polyPairHitCount; simp [h]

private theorem polyPairHitCount_cons_of_not_mem (pp : Poly2D × Poly2D)
    (tl : List (Poly2D × Poly2D)) {x y : ℝ} (h : ¬ (pp.1.mem x y ∨ pp.2.mem x y)) :
    polyPairHitCount (pp :: tl) x y = polyPairHitCount tl x y := by
  unfold polyPairHitCount; simp [h]

/-! ## `O(n² log n)` Sweep Along a Piecewise-Linear Chain -/

private noncomputable def sweepChainLoopT (f : PLChain) :
    List (Poly2D × Poly2D) → TimeM ℕ (List ClosedInterval)
  | [] => stepT 1 []
  | pp :: tl => do
    TimeM.tick 1
    let i1 ← chainVsPolyIntervalsT f pp.1
    let i2 ← chainVsPolyIntervalsT f pp.2
    let m ← mergeLeLoT i1 i2
    let ys ← coalesceIntervalsT m
    let rest ← sweepChainLoopT f tl
    TimeM.tick ys.length
    pure (ys ++ rest)

/-- Sweep a piecewise-linear chain `f : PLChain` against a list of polygon pairs `(P_r^+, P_r^-)`
in `O(|polys| * k * log(|polys| * k))` ticks, returning `(x*, maxDepth)`. -/
public noncomputable def sweepChainT (polys : List (Poly2D × Poly2D)) (f : PLChain) :
    TimeM ℕ (ℝ × ℕ) := do
  let allIs ← sweepChainLoopT f polys
  maxOverlapSweepT allIs

public theorem sweepChainT_spec (polys : List (Poly2D × Poly2D)) (f : PLChain) (k : ℕ)
    (hf : f.ContinuousValid) (hflen : f.rest.length + 1 ≤ k)
    (hpolys : ∀ pp ∈ polys, pp.1.Valid k ∧ pp.2.Valid k) :
    let res := (sweepChainT polys f).ret
    res.2 ≤ polyPairHitCount polys res.1 (f.evalAt res.1) ∧
    (∀ x : ℝ, polyPairHitCount polys x (f.evalAt x) ≤ res.2) ∧
    (sweepChainT polys f).time ≤
      (12 * polys.length * k) * Nat.clog 2 (12 * polys.length * k) +
      190 * polys.length * k + 35 * polys.length + 12 := by
  classical
  let perP : (Poly2D × Poly2D) → TimeM ℕ (List ClosedInterval) := fun pp ↦ do
    let i1 ← chainVsPolyIntervalsT f pp.1
    let i2 ← chainVsPolyIntervalsT f pp.2
    let m ← mergeLeLoT i1 i2
    coalesceIntervalsT m
  have hperP : ∀ pp ∈ polys,
      let xs := (perP pp).ret
      xs.length ≤ 6 * k ∧
      (∀ I ∈ xs, I.nonemptyBool = true) ∧
      xs.Pairwise StrictLeftOf ∧
      (∀ x : ℝ, (∃ I ∈ xs, I.mem x) ↔ pp.1.mem x (f.evalAt x) ∨ pp.2.mem x (f.evalAt x)) ∧
      (perP pp).time ≤ 90 * k + 25 := by
    intro pp hpp
    have hv := hpolys pp hpp
    have hc1 := chainVsPolyIntervalsT_spec f pp.1 k hf hflen hv.1
    have hc2 := chainVsPolyIntervalsT_spec f pp.2 k hf hflen hv.2
    set i1 := (chainVsPolyIntervalsT f pp.1).ret
    set i2 := (chainVsPolyIntervalsT f pp.2).ret
    have hm := mergeLeLoT_spec i1 i2 hc1.2.2.1 hc2.2.2.1
    set m := (mergeLeLoT i1 i2).ret
    have hm_ne : ∀ I ∈ m, I.nonemptyBool = true := by
      intro I hI
      rcases (hm.2.2.2 I).mp hI with h1 | h2
      · exact hc1.2.1 I h1
      · exact hc2.2.1 I h2
    have hcoal := coalesceIntervalsT_spec m hm_ne hm.2.2.1
    have hret_p : (perP pp).ret = (coalesceIntervalsT m).ret := by
      dsimp only [perP]; simp [i1, i2, m]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [hret_p]; omega
    · rw [hret_p]; exact hcoal.2.1
    · rw [hret_p]; exact hcoal.2.2.1
    · intro x
      rw [hret_p, hcoal.2.2.2.1 x]
      constructor
      · rintro ⟨I, hIm, hxI⟩
        rcases (hm.2.2.2 I).mp hIm with h1 | h2
        · exact Or.inl ((hc1.2.2.2.1 x).mp ⟨I, h1, hxI⟩)
        · exact Or.inr ((hc2.2.2.2.1 x).mp ⟨I, h2, hxI⟩)
      · rintro (h1 | h2)
        · rcases (hc1.2.2.2.1 x).mpr h1 with ⟨I, hI1, hxI⟩
          exact ⟨I, (hm.2.2.2 I).mpr (Or.inl hI1), hxI⟩
        · rcases (hc2.2.2.2.1 x).mpr h2 with ⟨I, hI2, hxI⟩
          exact ⟨I, (hm.2.2.2 I).mpr (Or.inr hI2), hxI⟩
    · dsimp only [perP]
      simp only [TimeM.time_bind]
      change (chainVsPolyIntervalsT f pp.1).time + ((chainVsPolyIntervalsT f pp.2).time +
        ((mergeLeLoT i1 i2).time + (coalesceIntervalsT m).time)) ≤ 90 * k + 25
      omega
  have hloop : ∀ xs : List (Poly2D × Poly2D), (∀ pp ∈ xs, pp ∈ polys) →
      (sweepChainLoopT f xs).ret = xs.flatMap (fun pp ↦ (perP pp).ret) ∧
      (sweepChainLoopT f xs).time ≤ xs.length * (96 * k + 26) + 1 := by
    intro xs hsub
    induction xs with
    | nil => simp [sweepChainLoopT, ret_stepT, time_stepT]
    | cons pp tl ih =>
      have hpp := hperP pp (hsub pp List.mem_cons_self)
      have htl := ih (fun q hq ↦ hsub q (List.mem_cons_of_mem pp hq))
      constructor
      · simp only [sweepChainLoopT, TimeM.ret_bind, TimeM.ret_pure, htl.1, List.flatMap_cons]
        rfl
      · simp only [sweepChainLoopT, TimeM.time_bind, TimeM.time_tick, TimeM.time_pure, add_zero,
          List.length_cons]
        have hper_t : (chainVsPolyIntervalsT f pp.1).time +
            ((chainVsPolyIntervalsT f pp.2).time +
              ((mergeLeLoT (chainVsPolyIntervalsT f pp.1).ret
                (chainVsPolyIntervalsT f pp.2).ret).time +
              (coalesceIntervalsT (mergeLeLoT (chainVsPolyIntervalsT f pp.1).ret
                (chainVsPolyIntervalsT f pp.2).ret).ret).time)) ≤ 90 * k + 25 := by
          simpa only [perP, TimeM.time_bind] using hpp.2.2.2.2
        have hys_len : (coalesceIntervalsT (mergeLeLoT (chainVsPolyIntervalsT f pp.1).ret
            (chainVsPolyIntervalsT f pp.2).ret).ret).ret.length ≤ 6 * k := by
          simpa only [perP, TimeM.ret_bind] using hpp.1
        have htl_t := htl.2
        have hmul : (tl.length + 1) * (96 * k + 26) = tl.length * (96 * k + 26) + (96 * k + 26) :=
          by ring
        omega
  have hloop_all := hloop polys (fun _ hpp ↦ hpp)
  set allIs := (sweepChainLoopT f polys).ret
  have hall_eq : allIs = polys.flatMap (fun pp ↦ (perP pp).ret) := hloop_all.1
  have hall_len : allIs.length ≤ 6 * polys.length * k := by
    rw [hall_eq]
    suffices h : ∀ xs : List (Poly2D × Poly2D), (∀ pp ∈ xs, (perP pp).ret.length ≤ 6 * k) →
        (xs.flatMap (fun pp ↦ (perP pp).ret)).length ≤ xs.length * (6 * k) by
      have h1 := h polys (fun pp hpp ↦ (hperP pp hpp).1)
      have hmul : polys.length * (6 * k) = 6 * polys.length * k := by ring
      omega
    intro xs hxs
    induction xs with
    | nil => simp
    | cons a tl ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, Nat.add_mul, Nat.one_mul]
      have ha := hxs a List.mem_cons_self
      have htl := ih (fun pp hpp ↦ hxs pp (List.mem_cons_of_mem a hpp))
      omega
  have hall_ne : ∀ I ∈ allIs, I.nonemptyBool = true := by
    intro I hI; rw [hall_eq, List.mem_flatMap] at hI
    rcases hI with ⟨pp, hpp, hIpp⟩; exact (hperP pp hpp).2.1 I hIpp
  have hdepth_eq : ∀ x : ℝ, intervalDepth allIs x = polyPairHitCount polys x (f.evalAt x) := by
    intro x
    rw [hall_eq]
    suffices h : ∀ xs : List (Poly2D × Poly2D), (∀ pp ∈ xs, pp ∈ polys) →
        intervalDepth (xs.flatMap (fun pp ↦ (perP pp).ret)) x =
        polyPairHitCount xs x (f.evalAt x) from
      h polys (fun _ hpp ↦ hpp)
    intro xs hsub
    induction xs with
    | nil => simp [intervalDepth_nil, polyPairHitCount_nil]
    | cons pp tl ih =>
      have hpp := hperP pp (hsub pp List.mem_cons_self)
      simp only [List.flatMap_cons, intervalDepth_append,
        ih (fun q hq ↦ hsub q (List.mem_cons_of_mem pp hq))]
      by_cases hc : pp.1.mem x (f.evalAt x) ∨ pp.2.mem x (f.evalAt x)
      · have h1 := intervalDepth_eq_one_of_pairwise_strictLeftOf hpp.2.2.1
          ((hpp.2.2.2.1 x).mpr hc)
        rw [polyPairHitCount_cons_of_mem pp tl hc, h1, add_comm]
      · have h0 := intervalDepth_eq_zero_of_not_mem (fun h ↦ hc ((hpp.2.2.2.1 x).mp h))
        rw [polyPairHitCount_cons_of_not_mem pp tl hc, h0, zero_add]
  have hsweep := maxOverlapSweepT_spec allIs hall_ne
  have hret_eq : (sweepChainT polys f).ret = (maxOverlapSweepT allIs).ret := by
    unfold sweepChainT; simp [allIs]
  refine ⟨?_, ?_, ?_⟩
  · rw [hret_eq, ← hdepth_eq]; exact hsweep.1
  · intro x; rw [hret_eq, ← hdepth_eq]; exact hsweep.2.1 x
  · unfold sweepChainT
    simp only [TimeM.time_bind]
    have ht_flat : (sweepChainLoopT f polys).time ≤ polys.length * (96 * k + 26) + 1 := hloop_all.2
    have ht2 := hsweep.2.2
    have h2len : 2 * allIs.length ≤ 12 * polys.length * k := by
      have h6 : 2 * (6 * polys.length * k) = 12 * polys.length * k := by ring
      omega
    have hclog : (2 * allIs.length) * Nat.clog 2 (2 * allIs.length) ≤
        (12 * polys.length * k) * Nat.clog 2 (12 * polys.length * k) :=
      Nat.mul_le_mul h2len (Nat.clog_mono_right 2 h2len)
    have hclog' : 2 * allIs.length * Nat.clog 2 (2 * allIs.length) ≤
        (12 * polys.length * k) * Nat.clog 2 (12 * polys.length * k) := by
      simpa [Nat.mul_assoc] using hclog
    have hmul1 : polys.length * (96 * k + 26) = 96 * polys.length * k + 26 * polys.length := by ring
    have h14 : 14 * allIs.length ≤ 84 * polys.length * k := by
      have h84 : 14 * (6 * polys.length * k) = 84 * polys.length * k := by ring
      omega
    have h190 : 96 * polys.length * k + 84 * polys.length * k ≤ 190 * polys.length * k := by
      nlinarith
    change (sweepChainLoopT f polys).time + (maxOverlapSweepT allIs).time ≤ _
    omega

/-! ## Polygon Pair Construction for Red Points -/

private noncomputable def redHalfspaces (isPlus : Bool) (r : Point3) (B : List Point3) :
    List (ℝ × ℝ × ℝ) :=
  B.map (fun b ↦ if isPlus then (b 0 - r 0, b 1 - r 1, b 2 - r 2)
    else (r 0 - b 0, r 1 - b 1, r 2 - b 2))

private noncomputable def polyPairOfRedT (B : List Point3) (r : Point3) :
    TimeM ℕ (Poly2D × Poly2D) := do
  let hsP ← mapT (fun b ↦ stepT 1 (b 0 - r 0, b 1 - r 1, b 2 - r 2)) B
  let hsN ← mapT (fun b ↦ stepT 1 (r 0 - b 0, r 1 - b 1, r 2 - b 2)) B
  let pP ← buildPoly2DT hsP
  let pN ← buildPoly2DT hsN
  pure (pP, pN)

private theorem polyPairOfRedT_spec (B : List Point3) (r : Point3) :
    let pp := (polyPairOfRedT B r).ret
    pp.1 = (buildPoly2DT (redHalfspaces true r B)).ret ∧
    pp.2 = (buildPoly2DT (redHalfspaces false r B)).ret ∧
    pp.1.Valid B.length ∧ pp.2.Valid B.length ∧
    (∀ x y : ℝ, pp.1.mem x y ↔ ∀ b ∈ B, dualPlaneEval b x y ≤ dualPlaneEval r x y) ∧
    (∀ x y : ℝ, pp.2.mem x y ↔ ∀ b ∈ B, dualPlaneEval r x y ≤ dualPlaneEval b x y) ∧
    (polyPairOfRedT B r).time ≤ 4 * B.length * Nat.clog 2 B.length + 52 * B.length + 62 := by
  have hhsP : (mapT (fun b ↦ stepT 1 (b 0 - r 0, b 1 - r 1, b 2 - r 2)) B).ret =
      redHalfspaces true r B := by
    rw [ret_mapT]; simp only [ret_stepT, redHalfspaces, ↓reduceIte]
  have hhsN : (mapT (fun b ↦ stepT 1 (r 0 - b 0, r 1 - b 1, r 2 - b 2)) B).ret =
      redHalfspaces false r B := by
    rw [ret_mapT]; simp only [ret_stepT, redHalfspaces, Bool.false_eq_true, ↓reduceIte]
  have hlenP : (redHalfspaces true r B).length = B.length := by simp [redHalfspaces]
  have hlenN : (redHalfspaces false r B).length = B.length := by simp [redHalfspaces]
  have hbP := buildPoly2DT_spec (redHalfspaces true r B)
  have hbN := buildPoly2DT_spec (redHalfspaces false r B)
  rw [hlenP] at hbP; rw [hlenN] at hbN
  have hret_eq : (polyPairOfRedT B r).ret =
      ((buildPoly2DT (redHalfspaces true r B)).ret, (buildPoly2DT (redHalfspaces false r B)).ret) :=
    by unfold polyPairOfRedT; simp only [TimeM.ret_bind, TimeM.ret_pure, hhsP, hhsN]
  refine ⟨by rw [hret_eq], by rw [hret_eq], by rw [hret_eq]; exact hbP.1,
    by rw [hret_eq]; exact hbN.1, ?_, ?_, ?_⟩
  · intro x y; rw [hret_eq, hbP.2.1 x y]
    simp only [redHalfspaces, ↓reduceIte, List.mem_map, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂, dualPlaneEval_eq]
    constructor <;> intro h b hb <;> linarith [h b hb]
  · intro x y; rw [hret_eq, hbN.2.1 x y]
    simp only [redHalfspaces, Bool.false_eq_true, ↓reduceIte, List.mem_map, forall_exists_index,
      and_imp, forall_apply_eq_imp_iff₂, dualPlaneEval_eq]
    constructor <;> intro h b hb <;> linarith [h b hb]
  · unfold polyPairOfRedT
    simp only [TimeM.time_bind, TimeM.time_pure, add_zero, hhsP, hhsN]
    have ht1 := time_mapT_le (fun b ↦ stepT 1 (b 0 - r 0, b 1 - r 1, b 2 - r 2)) 1
      (fun _ ↦ by simp [time_stepT]) B
    have ht2 := time_mapT_le (fun b ↦ stepT 1 (r 0 - b 0, r 1 - b 1, r 2 - b 2)) 1
      (fun _ ↦ by simp [time_stepT]) B
    have hbp_t := hbP.2.2.2
    have hbn_t := hbN.2.2.2
    have h4 : 4 * B.length * Nat.clog 2 B.length = 2 * ((2 * B.length) * Nat.clog 2 B.length) := by
      ring
    omega

/-! ## `O(n³ log n)` Fixed-Orientation Dual Solver -/

private def optToList {α : Type} : Option α → List α
  | none => []
  | some x => [x]

private theorem mem_optToList {α : Type} {o : Option α} {x : α} :
    x ∈ optToList o ↔ o = some x := by
  cases o <;> simp [optToList, eq_comm]

private noncomputable def foldMaxVertT (R B : List Point3) (init : (ℝ × ℝ) × ℕ)
    (xs : List ℝ) : TimeM ℕ ((ℝ × ℝ) × ℕ) :=
  foldlT (fun (best : (ℝ × ℝ) × ℕ) (x₀ : ℝ) ↦ do
    let res ← sweepVerticalLineT R B x₀
    TimeM.tick 1
    if best.2 < res.2 then pure ((x₀, res.1), res.2) else pure best) init xs

private noncomputable def foldMaxChainT (polys : List (Poly2D × Poly2D)) :
    (ℝ × ℝ) × ℕ → List PLChain → TimeM ℕ ((ℝ × ℝ) × ℕ)
  | init, [] => stepT 1 init
  | init, ch :: tl => do
    TimeM.tick 1
    let res ← sweepChainT polys ch
    TimeM.tick 1
    let nxt := if init.2 < res.2 then ((res.1, ch.evalAt res.1), res.2) else init
    foldMaxChainT polys nxt tl

/-- Fixed-orientation `O(n³ log n)` dual solver returning `((x*, y*), maxGoodRed)` maximizing
`goodRedCount R B x y` over all `(x, y) ∈ ℝ²`. -/
public noncomputable def solveSliceRedDirT (R B : List Point3) : TimeM ℕ ((ℝ × ℝ) × ℕ) := do
  let polys ← mapT (polyPairOfRedT B) R
  let extraXs ← flatMapT (fun pp : Poly2D × Poly2D ↦
    stepT 1 (optToList pp.1.xRange.lo ++ optToList pp.1.xRange.hi ++
      optToList pp.2.xRange.lo ++ optToList pp.2.xRange.hi)) polys
  let xs : List ℝ := 0 :: extraXs
  let best1 ← foldMaxVertT R B ((0, 0), 0) xs
  let chains ← flatMapT (fun pp : Poly2D × Poly2D ↦
    stepT 1 (optToList pp.1.lower ++ optToList pp.1.upper ++
      optToList pp.2.lower ++ optToList pp.2.upper)) polys
  foldMaxChainT polys best1 chains

private theorem foldMaxVertT_spec (R B : List Point3) (xs : List ℝ)
    (init : (ℝ × ℝ) × ℕ) (hinit : init.2 ≤ goodRedCount R B init.1.1 init.1.2) :
    let res := (foldMaxVertT R B init xs).ret
    init.2 ≤ res.2 ∧
    res.2 ≤ goodRedCount R B res.1.1 res.1.2 ∧
    (∀ x₀ ∈ xs, ∀ y : ℝ, goodRedCount R B x₀ y ≤ res.2) ∧
    (foldMaxVertT R B init xs).time ≤
      xs.length * (4 * R.length * Nat.clog 2 (4 * R.length) +
        4 * R.length * B.length + 45 * R.length + 14) + 1 := by
  classical
  have hstep_ret : ∀ (best : (ℝ × ℝ) × ℕ) (x₀ : ℝ),
      let res := (sweepVerticalLineT R B x₀).ret
      let nxt := (do
        let r ← sweepVerticalLineT R B x₀
        TimeM.tick 1
        if best.2 < r.2 then pure ((x₀, r.1), r.2) else pure best).ret
      nxt = if best.2 < res.2 then ((x₀, res.1), res.2) else best := by
    intro best x₀; simp only [TimeM.ret_bind]; split_ifs <;> simp
  have hstep_t : ∀ (best : (ℝ × ℝ) × ℕ) (x₀ : ℝ),
      (do
        let r ← sweepVerticalLineT R B x₀
        TimeM.tick 1
        if best.2 < r.2 then pure ((x₀, r.1), r.2) else pure best).time ≤
      4 * R.length * Nat.clog 2 (4 * R.length) + 4 * R.length * B.length + 45 * R.length + 13 := by
    intro best x₀
    simp only [TimeM.time_bind, TimeM.time_tick]
    have hs := (sweepVerticalLineT_spec R B x₀).2.2
    have hif : (if best.2 < (sweepVerticalLineT R B x₀).ret.2 then
      (pure ((x₀, (sweepVerticalLineT R B x₀).ret.1), (sweepVerticalLineT R B x₀).ret.2) :
        TimeM ℕ ((ℝ × ℝ) × ℕ))
      else pure best).time = 0 := by split_ifs <;> simp
    rw [hif]; omega
  have hret_all : ∀ (ys : List ℝ) (st : (ℝ × ℝ) × ℕ),
      st.2 ≤ goodRedCount R B st.1.1 st.1.2 →
      let r := (foldMaxVertT R B st ys).ret
      st.2 ≤ r.2 ∧ r.2 ≤ goodRedCount R B r.1.1 r.1.2 ∧
      ∀ x₀ ∈ ys, ∀ y : ℝ, goodRedCount R B x₀ y ≤ r.2 := by
    intro ys; induction ys with
    | nil =>
      intro st hst; simp only [foldMaxVertT, ret_foldlT, List.foldl_nil]
      exact ⟨le_rfl, hst, fun _ h _ ↦ by simp at h⟩
    | cons x₀ tl ih =>
      intro st hst
      have hsw := sweepVerticalLineT_spec R B x₀
      let nxt := if st.2 < (sweepVerticalLineT R B x₀).ret.2 then
        ((x₀, (sweepVerticalLineT R B x₀).ret.1), (sweepVerticalLineT R B x₀).ret.2) else st
      have hnxt_ok : nxt.2 ≤ goodRedCount R B nxt.1.1 nxt.1.2 := by
        dsimp only [nxt]; split_ifs
        · exact hsw.1
        · exact hst
      have hnxt_ge : st.2 ≤ nxt.2 := by dsimp only [nxt]; split_ifs with h <;> omega
      have hnxt_x0 : ∀ y : ℝ, goodRedCount R B x₀ y ≤ nxt.2 := by
        intro y; have hy := hsw.2.1 y
        dsimp only [nxt]; split_ifs with h
        · exact hy
        · exact hy.trans (not_lt.mp h)
      have hrec := ih nxt hnxt_ok
      have heq : (foldMaxVertT R B st (x₀ :: tl)).ret = (foldMaxVertT R B nxt tl).ret := by
        unfold foldMaxVertT; simp only [ret_foldlT, List.foldl_cons, hstep_ret]; rfl
      rw [heq]
      refine ⟨hnxt_ge.trans hrec.1, hrec.2.1, fun x hx y ↦ ?_⟩
      rcases List.mem_cons.mp hx with rfl | htl
      · exact (hnxt_x0 y).trans hrec.1
      · exact hrec.2.2 x htl y
  have hmain := hret_all xs init hinit
  refine ⟨hmain.1, hmain.2.1, hmain.2.2, ?_⟩
  · unfold foldMaxVertT
    exact time_foldlT_le _ _ hstep_t init xs

private theorem foldMaxChainT_spec (R B : List Point3) (polys : List (Poly2D × Poly2D))
    (k : ℕ) (hpolys : ∀ pp ∈ polys, pp.1.Valid k ∧ pp.2.Valid k)
    (hcnt_eq : ∀ x y : ℝ, polyPairHitCount polys x y = goodRedCount R B x y)
    (chains : List PLChain)
    (hchains : ∀ ch ∈ chains, ch.ContinuousValid ∧ ch.rest.length + 1 ≤ k)
    (init : (ℝ × ℝ) × ℕ) (hinit : init.2 ≤ goodRedCount R B init.1.1 init.1.2) :
    let res := (foldMaxChainT polys init chains).ret
    init.2 ≤ res.2 ∧
    res.2 ≤ goodRedCount R B res.1.1 res.1.2 ∧
    (∀ ch ∈ chains, ∀ x : ℝ, goodRedCount R B x (ch.evalAt x) ≤ res.2) ∧
    (foldMaxChainT polys init chains).time ≤
      chains.length * ((12 * polys.length * k) * Nat.clog 2 (12 * polys.length * k) +
        190 * polys.length * k + 35 * polys.length + 14) + 1 := by
  classical
  induction chains generalizing init with
  | nil =>
    simp only [foldMaxChainT, ret_stepT, time_stepT, List.length_nil, zero_mul, zero_add]
    exact ⟨le_rfl, hinit, fun _ h _ ↦ by simp at h, le_rfl⟩
  | cons ch tl ih =>
    have hch := hchains ch List.mem_cons_self
    have hsw := sweepChainT_spec polys ch k hch.1 hch.2 hpolys
    let nxt := if init.2 < (sweepChainT polys ch).ret.2 then
      (((sweepChainT polys ch).ret.1, ch.evalAt (sweepChainT polys ch).ret.1),
        (sweepChainT polys ch).ret.2) else init
    have hnxt_ok : nxt.2 ≤ goodRedCount R B nxt.1.1 nxt.1.2 := by
      dsimp only [nxt]; split_ifs
      · rw [← hcnt_eq]; exact hsw.1
      · exact hinit
    have hnxt_ge : init.2 ≤ nxt.2 := by dsimp only [nxt]; split_ifs with h <;> omega
    have hnxt_ch : ∀ x : ℝ, goodRedCount R B x (ch.evalAt x) ≤ nxt.2 := by
      intro x; have hx := hsw.2.1 x; rw [hcnt_eq] at hx
      dsimp only [nxt]; split_ifs with h
      · exact hx
      · exact hx.trans (not_lt.mp h)
    have hrec := ih (fun c hc ↦ hchains c (List.mem_cons_of_mem ch hc)) nxt hnxt_ok
    have heq_ret : (foldMaxChainT polys init (ch :: tl)).ret =
        (foldMaxChainT polys nxt tl).ret := by
      simp only [foldMaxChainT, TimeM.ret_bind]; rfl
    have htime_cons : (foldMaxChainT polys init (ch :: tl)).time =
        1 + (sweepChainT polys ch).time + 1 + (foldMaxChainT polys nxt tl).time := by
      simp only [foldMaxChainT, TimeM.time_bind, TimeM.time_tick]; ring
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [heq_ret]; exact hnxt_ge.trans hrec.1
    · rw [heq_ret]; exact hrec.2.1
    · rw [heq_ret]; intro c hc x
      rcases List.mem_cons.mp hc with rfl | htl
      · exact (hnxt_ch x).trans hrec.1
      · exact hrec.2.2.1 c htl x
    · rw [htime_cons]
      have h1 := hsw.2.2
      have h2 := hrec.2.2.2
      simp only [List.length_cons]
      set C := (12 * polys.length * k) * Nat.clog 2 (12 * polys.length * k) +
        190 * polys.length * k + 35 * polys.length + 14
      have hmul : (tl.length + 1) * C = tl.length * C + C := by ring
      omega

public theorem solveSliceRedDirT_spec (R B : List Point3) :
    let res := (solveSliceRedDirT R B).ret
    res.2 ≤ goodRedCount R B res.1.1 res.1.2 ∧
    (∀ x y : ℝ, goodRedCount R B x y ≤ res.2) ∧
    (solveSliceRedDirT R B).time ≤
      2000 * ((R.length + B.length) ^ 3 * Nat.clog 2 (R.length + B.length + 2) + 1) := by
  classical
  set n := R.length + B.length
  set polys := (mapT (polyPairOfRedT B) R).ret
  have hpolys_eq : polys = R.map (fun r ↦ (polyPairOfRedT B r).ret) := ret_mapT _ R
  have hpolys_len : polys.length = R.length := by rw [hpolys_eq, List.length_map]
  have hpolys_valid : ∀ pp ∈ polys, pp.1.Valid B.length ∧ pp.2.Valid B.length := by
    intro pp hpp; rw [hpolys_eq, List.mem_map] at hpp
    rcases hpp with ⟨r, _, rfl⟩
    exact ⟨(polyPairOfRedT_spec B r).2.2.1, (polyPairOfRedT_spec B r).2.2.2.1⟩
  have hcnt_eq : ∀ x y : ℝ, polyPairHitCount polys x y = goodRedCount R B x y := by
    intro x y
    rw [hpolys_eq]; unfold polyPairHitCount goodRedCount
    rw [List.countP_map]
    refine List.countP_congr (fun r _ ↦ ?_)
    have hs := polyPairOfRedT_spec B r
    simp only [Function.comp_apply]
    by_cases h : (∀ b ∈ B, dualPlaneEval b x y ≤ dualPlaneEval r x y) ∨
        (∀ b ∈ B, dualPlaneEval r x y ≤ dualPlaneEval b x y)
    · have h' : (polyPairOfRedT B r).ret.1.mem x y ∨ (polyPairOfRedT B r).ret.2.mem x y := by
        rwa [hs.2.2.2.2.1 x y, hs.2.2.2.2.2.1 x y]
      simp [h, h']
    · have h' : ¬ ((polyPairOfRedT B r).ret.1.mem x y ∨ (polyPairOfRedT B r).ret.2.mem x y) := by
        rwa [hs.2.2.2.2.1 x y, hs.2.2.2.2.2.1 x y]
      simp [h, h']
  set extraXs := (flatMapT (fun pp : Poly2D × Poly2D ↦
    stepT 1 (optToList pp.1.xRange.lo ++ optToList pp.1.xRange.hi ++
      optToList pp.2.xRange.lo ++ optToList pp.2.xRange.hi)) polys).ret
  have hextraXs_eq : extraXs = polys.flatMap (fun pp ↦
      optToList pp.1.xRange.lo ++ optToList pp.1.xRange.hi ++
      optToList pp.2.xRange.lo ++ optToList pp.2.xRange.hi) := by
    dsimp only [extraXs]; rw [ret_flatMapT]; simp only [ret_stepT]
  set xs := (0 : ℝ) :: extraXs
  have hxs_len : xs.length ≤ 4 * R.length + 1 := by
    simp only [xs, List.length_cons, hextraXs_eq]
    have h1 := length_flatMap_le polys (fun pp ↦
      optToList pp.1.xRange.lo ++ optToList pp.1.xRange.hi ++
      optToList pp.2.xRange.lo ++ optToList pp.2.xRange.hi) 4
      (fun pp ↦ by
        simp only [List.length_append]
        cases pp.1.xRange.lo <;> cases pp.1.xRange.hi <;>
          cases pp.2.xRange.lo <;> cases pp.2.xRange.hi <;> simp [optToList])
    rw [hpolys_len] at h1; omega
  set chains := (flatMapT (fun pp : Poly2D × Poly2D ↦
    stepT 1 (optToList pp.1.lower ++ optToList pp.1.upper ++
      optToList pp.2.lower ++ optToList pp.2.upper)) polys).ret
  have hchains_eq : chains = polys.flatMap (fun pp ↦
      optToList pp.1.lower ++ optToList pp.1.upper ++
      optToList pp.2.lower ++ optToList pp.2.upper) := by
    dsimp only [chains]; rw [ret_flatMapT]; simp only [ret_stepT]
  have hchains_len : chains.length ≤ 4 * R.length := by
    rw [hchains_eq]
    have h1 := length_flatMap_le polys (fun pp ↦
      optToList pp.1.lower ++ optToList pp.1.upper ++
      optToList pp.2.lower ++ optToList pp.2.upper) 4
      (fun pp ↦ by
        simp only [List.length_append]
        cases pp.1.lower <;> cases pp.1.upper <;>
          cases pp.2.lower <;> cases pp.2.upper <;> simp [optToList])
    rw [hpolys_len] at h1; omega
  have hchains_valid : ∀ ch ∈ chains, ch.ContinuousValid ∧ ch.rest.length + 1 ≤ B.length := by
    intro ch hch; rw [hchains_eq, List.mem_flatMap] at hch
    rcases hch with ⟨pp, hpp, hch_pp⟩
    have hv := hpolys_valid pp hpp
    simp only [List.mem_append, mem_optToList] at hch_pp
    rcases hch_pp with ((h1 | h2) | h3) | h4
    · exact hv.1.1 ch h1
    · exact hv.1.2 ch h2
    · exact hv.2.1 ch h3
    · exact hv.2.2 ch h4
  have hfv := foldMaxVertT_spec R B xs ((0, 0), 0) (Nat.zero_le _)
  set best1 := (foldMaxVertT R B ((0, 0), 0) xs).ret
  have hfc := foldMaxChainT_spec R B polys B.length hpolys_valid hcnt_eq chains hchains_valid
    best1 hfv.2.1
  have hret_eq : (solveSliceRedDirT R B).ret = (foldMaxChainT polys best1 chains).ret := by
    unfold solveSliceRedDirT; rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hret_eq]; exact hfc.2.1
  · intro x₀ y₀
    rw [hret_eq]
    -- Build the 2D polyhedron `K` enforcing all red-point conditions active at `(x₀, y₀)`.
    let Rpos : Finset Point3 := R.toFinset.filter
      (fun r ↦ ∀ b ∈ B, dualPlaneEval b x₀ y₀ ≤ dualPlaneEval r x₀ y₀)
    let Rneg : Finset Point3 := R.toFinset.filter
      (fun r ↦ ∀ b ∈ B, dualPlaneEval r x₀ y₀ ≤ dualPlaneEval b x₀ y₀)
    let S : Finset ((Point3 × Point3) ⊕ (Point3 × Point3)) :=
      (Rpos ×ˢ B.toFinset).image Sum.inl ∪ (Rneg ×ˢ B.toFinset).image Sum.inr
    let aF : (Point3 × Point3) ⊕ (Point3 × Point3) → ℝ := fun
      | Sum.inl (r, b) => b 0 - r 0
      | Sum.inr (r, b) => r 0 - b 0
    let bF : (Point3 × Point3) ⊕ (Point3 × Point3) → ℝ := fun
      | Sum.inl (r, b) => b 1 - r 1
      | Sum.inr (r, b) => r 1 - b 1
    let cF : (Point3 × Point3) ⊕ (Point3 × Point3) → ℝ := fun
      | Sum.inl (r, b) => b 2 - r 2
      | Sum.inr (r, b) => r 2 - b 2
    have h0_feas : ∀ s ∈ S, aF s * x₀ + bF s * y₀ ≤ cF s := by
      intro s hs
      rcases Finset.mem_union.mp hs with hL | hR'
      · rcases Finset.mem_image.mp hL with ⟨⟨r, b⟩, hrb, rfl⟩
        rcases Finset.mem_product.mp hrb with ⟨hrP, hbB⟩
        have hle := (Finset.mem_filter.mp hrP).2 b (List.mem_toFinset.mp hbB)
        simp only [dualPlaneEval_eq] at hle; dsimp only [aF, bF, cF]; linarith
      · rcases Finset.mem_image.mp hR' with ⟨⟨r, b⟩, hrb, rfl⟩
        rcases Finset.mem_product.mp hrb with ⟨hrN, hbB⟩
        have hle := (Finset.mem_filter.mp hrN).2 b (List.mem_toFinset.mp hbB)
        simp only [dualPlaneEval_eq] at hle; dsimp only [aF, bF, cF]; linarith
    have hgood_mono : ∀ x y : ℝ, (∀ s ∈ S, aF s * x + bF s * y ≤ cF s) →
        goodRedCount R B x₀ y₀ ≤ goodRedCount R B x y := by
      intro x y hxy
      unfold goodRedCount
      suffices h : ∀ rs : List Point3, (∀ r ∈ rs, r ∈ R) →
          rs.countP (fun r ↦ decide ((∀ b ∈ B, dualPlaneEval b x₀ y₀ ≤ dualPlaneEval r x₀ y₀) ∨
            (∀ b ∈ B, dualPlaneEval r x₀ y₀ ≤ dualPlaneEval b x₀ y₀))) ≤
          rs.countP (fun r ↦ decide ((∀ b ∈ B, dualPlaneEval b x y ≤ dualPlaneEval r x y) ∨
            (∀ b ∈ B, dualPlaneEval r x y ≤ dualPlaneEval b x y))) from h R (fun _ hr ↦ hr)
      intro rs hrs; induction rs with
      | nil => simp
      | cons r tl ih =>
        simp only [List.countP_cons]
        have htl := ih (fun q hq ↦ hrs q (List.mem_cons_of_mem r hq))
        have hrR : r ∈ R := hrs r List.mem_cons_self
        by_cases h0 : (∀ b ∈ B, dualPlaneEval b x₀ y₀ ≤ dualPlaneEval r x₀ y₀) ∨
            (∀ b ∈ B, dualPlaneEval r x₀ y₀ ≤ dualPlaneEval b x₀ y₀)
        · have h1 : (∀ b ∈ B, dualPlaneEval b x y ≤ dualPlaneEval r x y) ∨
              (∀ b ∈ B, dualPlaneEval r x y ≤ dualPlaneEval b x y) := by
            rcases h0 with hp | hn
            · left; intro b hb
              have hmem : Sum.inl (r, b) ∈ S := Finset.mem_union_left _
                (Finset.mem_image_of_mem _ (Finset.mem_product.mpr
                  ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hrR, hp⟩,
                    List.mem_toFinset.mpr hb⟩))
              have hle := hxy _ hmem
              simp only [aF, bF, cF, dualPlaneEval_eq] at hle ⊢; linarith
            · right; intro b hb
              have hmem : Sum.inr (r, b) ∈ S := Finset.mem_union_right _
                (Finset.mem_image_of_mem _ (Finset.mem_product.mpr
                  ⟨Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hrR, hn⟩,
                    List.mem_toFinset.mpr hb⟩))
              have hle := hxy _ hmem
              simp only [aF, bF, cF, dualPlaneEval_eq] at hle ⊢; linarith
          rw [decide_eq_true h0, decide_eq_true h1]; simp only [↓reduceIte]; omega
        · rw [decide_eq_false h0]; simp only [Bool.false_eq_true, ↓reduceIte]; split_ifs <;> omega
    -- Helper: if `(x₁, y₁)` satisfies `S` and lies on a tight non-degenerate constraint of `S`,
    -- then `(x₁, y₁)` lies on either a vertical boundary in `xs` or a chain in `chains`!
    have hhit_boundary : ∀ (x₁ y₁ : ℝ), (∀ s ∈ S, aF s * x₁ + bF s * y₁ ≤ cF s) →
        ∀ s ∈ S, (aF s ≠ 0 ∨ bF s ≠ 0) → aF s * x₁ + bF s * y₁ = cF s →
        goodRedCount R B x₁ y₁ ≤ (foldMaxChainT polys best1 chains).ret.2 := by
      intro x₁ y₁ h1_feas s hs hnz htight
      have hdisp : ∀ (pp : Poly2D × Poly2D) (P : Poly2D), pp ∈ polys → (P = pp.1 ∨ P = pp.2) →
          (P.xRange.lo = some x₁ ∨ P.xRange.hi = some x₁ ∨
            (∃ ch, P.lower = some ch ∧ ch.evalAt x₁ = y₁) ∨
            (∃ ch, P.upper = some ch ∧ ch.evalAt x₁ = y₁)) →
          goodRedCount R B x₁ y₁ ≤ (foldMaxChainT polys best1 chains).ret.2 := by
        intro pp P hpp hP hbd
        rcases hbd with hlo | hhi | ⟨ch, hch, hy⟩ | ⟨ch, hch, hy⟩
        · refine (hfv.2.2.1 x₁ (List.mem_cons_of_mem 0 ?_) y₁).trans hfc.1
          rw [hextraXs_eq, List.mem_flatMap]; rcases hP with rfl | rfl <;>
            exact ⟨pp, hpp, by simp [mem_optToList, hlo]⟩
        · refine (hfv.2.2.1 x₁ (List.mem_cons_of_mem 0 ?_) y₁).trans hfc.1
          rw [hextraXs_eq, List.mem_flatMap]; rcases hP with rfl | rfl <;>
            exact ⟨pp, hpp, by simp [mem_optToList, hhi]⟩
        · rw [← hy]; refine hfc.2.2.1 ch ?_ x₁
          rw [hchains_eq, List.mem_flatMap]; rcases hP with rfl | rfl <;>
            exact ⟨pp, hpp, by simp [mem_optToList, hch]⟩
        · rw [← hy]; refine hfc.2.2.1 ch ?_ x₁
          rw [hchains_eq, List.mem_flatMap]; rcases hP with rfl | rfl <;>
            exact ⟨pp, hpp, by simp [mem_optToList, hch]⟩
      rcases Finset.mem_union.mp hs with hL | hR'
      · rcases Finset.mem_image.mp hL with ⟨⟨r, b⟩, hrb, rfl⟩
        rcases Finset.mem_product.mp hrb with ⟨hrP, hbB⟩
        have hrR : r ∈ R := List.mem_toFinset.mp (Finset.mem_filter.mp hrP).1
        have hpp_mem : (polyPairOfRedT B r).ret ∈ polys := by
          rw [hpolys_eq]; exact List.mem_map_of_mem hrR
        have hspec := polyPairOfRedT_spec B r
        have hmem_p : (buildPoly2DT (redHalfspaces true r B)).ret.mem x₁ y₁ := by
          rw [← hspec.1, hspec.2.2.2.2.1 x₁ y₁]
          intro b' hb'
          have hle := h1_feas (Sum.inl (r, b')) (Finset.mem_union_left _ (Finset.mem_image_of_mem _
            (Finset.mem_product.mpr ⟨hrP, List.mem_toFinset.mpr hb'⟩)))
          simp only [aF, bF, cF, dualPlaneEval_eq] at hle ⊢; linarith
        have hh_mem : (b 0 - r 0, b 1 - r 1, b 2 - r 2) ∈ redHalfspaces true r B := by
          simp only [redHalfspaces, ↓reduceIte, List.mem_map]
          exact ⟨b, List.mem_toFinset.mp hbB, rfl⟩
        have hbd := poly2D_boundary_of_tight hmem_p hh_mem hnz htight
        rw [← hspec.1] at hbd
        exact hdisp _ _ hpp_mem (Or.inl rfl) hbd
      · rcases Finset.mem_image.mp hR' with ⟨⟨r, b⟩, hrb, rfl⟩
        rcases Finset.mem_product.mp hrb with ⟨hrN, hbB⟩
        have hrR : r ∈ R := List.mem_toFinset.mp (Finset.mem_filter.mp hrN).1
        have hpp_mem : (polyPairOfRedT B r).ret ∈ polys := by
          rw [hpolys_eq]; exact List.mem_map_of_mem hrR
        have hspec := polyPairOfRedT_spec B r
        have hmem_p : (buildPoly2DT (redHalfspaces false r B)).ret.mem x₁ y₁ := by
          rw [← hspec.2.1, hspec.2.2.2.2.2.1 x₁ y₁]
          intro b' hb'
          have hle := h1_feas (Sum.inr (r, b')) (Finset.mem_union_right _ (Finset.mem_image_of_mem _
            (Finset.mem_product.mpr ⟨hrN, List.mem_toFinset.mpr hb'⟩)))
          simp only [aF, bF, cF, dualPlaneEval_eq] at hle ⊢; linarith
        have hh_mem : (r 0 - b 0, r 1 - b 1, r 2 - b 2) ∈ redHalfspaces false r B := by
          simp only [redHalfspaces, Bool.false_eq_true, ↓reduceIte, List.mem_map]
          exact ⟨b, List.mem_toFinset.mp hbB, rfl⟩
        have hbd := poly2D_boundary_of_tight hmem_p hh_mem hnz htight
        rw [← hspec.2.1] at hbd
        exact hdisp _ _ hpp_mem (Or.inr rfl) hbd
    -- Apply `polyhedron_2d_dichotomy`!
    rcases polyhedron_2d_dichotomy S aF bF cF x₀ y₀ h0_feas with htriv | hstrip | hvert
    · exact (hgood_mono 0 0 htriv).trans ((hfv.2.2.1 0 List.mem_cons_self 0).trans hfc.1)
    · rcases hstrip with ⟨s, hs, hnz, hline⟩
      -- Pick any `(x₁, y₁)` on the line `aF s * x₁ + bF s * y₁ = cF s`!
      have hex_pt : ∃ x₁ y₁ : ℝ, aF s * x₁ + bF s * y₁ = cF s := by
        rcases hnz with ha | hb
        · exact ⟨cF s / aF s, 0, by rw [mul_div_cancel₀ _ ha, mul_zero, add_zero]⟩
        · exact ⟨0, cF s / bF s, by rw [mul_zero, zero_add, mul_div_cancel₀ _ hb]⟩
      rcases hex_pt with ⟨x₁, y₁, htight⟩
      have h1_feas := hline x₁ y₁ htight
      exact (hgood_mono x₁ y₁ h1_feas).trans (hhit_boundary x₁ y₁ h1_feas s hs hnz htight)
    · rcases hvert with ⟨s₁, hs₁, s₂, _, hdet, x₁, y₁, htight₁, _, h1_feas⟩
      have hnz₁ : aF s₁ ≠ 0 ∨ bF s₁ ≠ 0 := by
        by_contra h0; push Not at h0; rw [h0.1, h0.2] at hdet; simp at hdet
      exact (hgood_mono x₁ y₁ h1_feas).trans (hhit_boundary x₁ y₁ h1_feas s₁ hs₁ hnz₁ htight₁)
  · -- Time bound: `≤ 1500 * (n^3 * clog 2 (n + 2) + 1)`.
    unfold solveSliceRedDirT
    simp only [TimeM.time_bind]
    have ht_polys := time_mapT_le (polyPairOfRedT B)
      (4 * B.length * Nat.clog 2 B.length + 52 * B.length + 62)
      (fun r ↦ (polyPairOfRedT_spec B r).2.2.2.2.2.2) R
    have ht_xs := time_flatMapT_le (fun pp : Poly2D × Poly2D ↦
      stepT 1 (optToList pp.1.xRange.lo ++ optToList pp.1.xRange.hi ++
        optToList pp.2.xRange.lo ++ optToList pp.2.xRange.hi)) 1 4
      (fun _ ↦ by simp [time_stepT])
      (fun pp ↦ by
        simp only [ret_stepT, List.length_append]
        cases pp.1.xRange.lo <;> cases pp.1.xRange.hi <;>
          cases pp.2.xRange.lo <;> cases pp.2.xRange.hi <;> simp [optToList]) polys
    have ht_ch := time_flatMapT_le (fun pp : Poly2D × Poly2D ↦
      stepT 1 (optToList pp.1.lower ++ optToList pp.1.upper ++
        optToList pp.2.lower ++ optToList pp.2.upper)) 1 4
      (fun _ ↦ by simp [time_stepT])
      (fun pp ↦ by
        simp only [ret_stepT, List.length_append]
        cases pp.1.lower <;> cases pp.1.upper <;>
          cases pp.2.lower <;> cases pp.2.upper <;> simp [optToList]) polys
    have ht_v := hfv.2.2.2
    have ht_c := hfc.2.2.2
    rw [hpolys_len] at ht_xs ht_ch ht_c
    set L := Nat.clog 2 (n + 2)
    have hL1 : 1 ≤ L := clog2_pos_add_two n
    have hRle : R.length ≤ n := Nat.le_add_right _ _
    have hBle : B.length ≤ n := Nat.le_add_left _ _
    have hclogB : Nat.clog 2 B.length ≤ L := Nat.clog_mono_right 2 (by omega)
    have hclog4R : Nat.clog 2 (4 * R.length) ≤ L + 2 :=
      (Nat.clog_mono_right 2 (by omega : 4 * R.length ≤ 4 * n)).trans (clog2_four_le n)
    have hclog12 : Nat.clog 2 (12 * R.length * B.length) ≤ 2 * L + 4 := by
      have hle : 12 * R.length * B.length ≤ 12 * n ^ 2 := by nlinarith
      exact (Nat.clog_mono_right 2 hle).trans (clog2_mul12_sq_le n)
    have hn1 : n ≤ n ^ 3 + 1 := by
      rcases eq_or_ne n 0 with hn | hne
      · rw [hn]; omega
      · exact (Nat.le_self_pow (by decide : 3 ≠ 0) n).trans (Nat.le_succ _)
    have hn2 : n ^ 2 ≤ n ^ 3 + 1 := by
      rcases eq_or_ne n 0 with hn | hne
      · rw [hn]; omega
      · exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hne) (by decide : 2 ≤ 3)).trans
          (Nat.le_succ _)
    have hRB : R.length * B.length ≤ n ^ 2 := by nlinarith
    have hR2 : R.length * R.length ≤ n ^ 2 := by nlinarith
    have hR2B : R.length * (R.length * B.length) ≤ n ^ 3 := by
      calc R.length * (R.length * B.length) = (R.length * R.length) * B.length := by ring
        _ ≤ n ^ 2 * n := Nat.mul_le_mul hR2 hBle
        _ = n ^ 3 := by ring
    have h1_b : (mapT (polyPairOfRedT B) R).time ≤ 4 * (n ^ 2 * L) + 52 * n ^ 2 + 63 * n + 1 := by
      have hmul : R.length * (4 * B.length * Nat.clog 2 B.length + 52 * B.length + 62 + 1) ≤
          R.length * (4 * B.length * L + 52 * B.length + 63) :=
        Nat.mul_le_mul_left _ (by
          have := Nat.mul_le_mul_left (4 * B.length) hclogB; omega)
      have hexp : R.length * (4 * B.length * L + 52 * B.length + 63) =
          4 * ((R.length * B.length) * L) + 52 * (R.length * B.length) + 63 * R.length := by ring
      have hRB_L : (R.length * B.length) * L ≤ n ^ 2 * L := Nat.mul_le_mul_right L hRB
      omega
    have h2_b : xs.length * (4 * R.length * Nat.clog 2 (4 * R.length) +
        4 * R.length * B.length + 45 * R.length + 14) + 1 ≤
        20 * (n ^ 3 * L) + 60 * n ^ 3 + 220 * n ^ 2 + 120 * n + 20 := by
      have hA : 4 * R.length * Nat.clog 2 (4 * R.length) ≤ 4 * R.length * (L + 2) :=
        Nat.mul_le_mul_left _ hclog4R
      have hB' : xs.length * (4 * R.length * Nat.clog 2 (4 * R.length) +
          4 * R.length * B.length + 45 * R.length + 14) ≤
          (4 * R.length + 1) * (4 * R.length * (L + 2) + 4 * R.length * B.length +
            45 * R.length + 14) :=
        Nat.mul_le_mul hxs_len (by omega)
      have hexp : (4 * R.length + 1) * (4 * R.length * (L + 2) + 4 * R.length * B.length +
            45 * R.length + 14) =
          16 * ((R.length * R.length) * L) + 4 * (R.length * L) +
          16 * (R.length * (R.length * B.length)) + 212 * (R.length * R.length) +
          4 * (R.length * B.length) + 109 * R.length + 14 := by ring
      have hR2L : (R.length * R.length) * L ≤ n ^ 3 * L := by
        have h3 : R.length * R.length ≤ n ^ 3 := by
          rcases eq_or_ne n 0 with hn | hne
          · have : R.length = 0 := by omega
            simp [this]
          · exact hR2.trans (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hne) (by decide : 2 ≤ 3))
        exact Nat.mul_le_mul_right L h3
      have hRL3 : R.length * L ≤ n ^ 3 * L := by
        rcases eq_or_ne R.length 0 with hR0 | hRne
        · simp [hR0]
        · exact Nat.mul_le_mul_right L (hRle.trans (Nat.le_self_pow (by decide : 3 ≠ 0) n))
      omega
    have h3_b : chains.length * ((12 * R.length * B.length) *
          Nat.clog 2 (12 * R.length * B.length) +
          190 * R.length * B.length + 35 * R.length + 14) + 1 ≤
        96 * (n ^ 3 * L) + 960 * n ^ 3 + 140 * n ^ 2 + 60 * n + 2 := by
      have hA : (12 * R.length * B.length) * Nat.clog 2 (12 * R.length * B.length) ≤
          (12 * R.length * B.length) * (2 * L + 4) := Nat.mul_le_mul_left _ hclog12
      have hB' : chains.length * ((12 * R.length * B.length) *
            Nat.clog 2 (12 * R.length * B.length) +
            190 * R.length * B.length + 35 * R.length + 14) ≤
          (4 * R.length) * ((12 * R.length * B.length) * (2 * L + 4) +
            190 * R.length * B.length + 35 * R.length + 14) :=
        Nat.mul_le_mul hchains_len (by omega)
      have hexp : (4 * R.length) * ((12 * R.length * B.length) * (2 * L + 4) +
            190 * R.length * B.length + 35 * R.length + 14) =
          96 * ((R.length * (R.length * B.length)) * L) +
          952 * (R.length * (R.length * B.length)) +
          140 * (R.length * R.length) + 56 * R.length := by ring
      have hR2BL : (R.length * (R.length * B.length)) * L ≤ n ^ 3 * L :=
        Nat.mul_le_mul_right L hR2B
      omega
    have hn2L_bound : n ^ 2 * L ≤ n ^ 3 * L + 1 := by
      rcases eq_or_ne n 0 with hn | hne
      · rw [hn]; simp
      · exact (Nat.mul_le_mul_right L (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hne)
          (by decide : 2 ≤ 3))).trans (Nat.le_succ _)
    have hn3_le : n ^ 3 ≤ n ^ 3 * L := Nat.le_mul_of_pos_right _ (by omega)
    change (mapT (polyPairOfRedT B) R).time + ((flatMapT _ polys).time +
      ((foldMaxVertT R B ((0, 0), 0) xs).time + ((flatMapT _ polys).time +
        (foldMaxChainT polys best1 chains).time))) ≤ _
    omega

/-! ## Signed-Axis Pullback for Slices and Top-Level `O(n³ log n)` Algorithm (Theorem 5.1) -/

/-- Pull back a `SliceClassifier` along `axisTransform k`. -/
public def pullbackSlice (k : Fin 6) (s : SliceClassifier) : SliceClassifier where
  normal := axisTransformInv k s.normal
  lo := s.lo
  hi := s.hi
  lo_le_hi := s.lo_le_hi
  normal_ne_zero := fun h0 ↦
    s.normal_ne_zero ((axisTransformInv_injective k) (h0.trans (axisTransformInv_zero k).symm))

/-- Push forward a `SliceClassifier` along `axisTransform k`. -/
public def pushforwardSlice (k : Fin 6) (s : SliceClassifier) : SliceClassifier where
  normal := axisTransform k s.normal
  lo := s.lo
  hi := s.hi
  lo_le_hi := s.lo_le_hi
  normal_ne_zero := fun h0 ↦
    s.normal_ne_zero ((axisTransform_injective k) (h0.trans (axisTransform_zero k).symm))

private theorem mem_pullbackSlice_region (k : Fin 6) (s : SliceClassifier) (p : Point3) :
    p ∈ (pullbackSlice k s).region ↔ axisTransform k p ∈ s.region := by
  simp only [SliceClassifier.mem_region, pullbackSlice]
  rw [← inner_axisTransform k (axisTransformInv k s.normal) p, axisTransform_inv]

private theorem mem_pullbackSlice_interior (k : Fin 6) (s : SliceClassifier) (p : Point3) :
    p ∈ interior (pullbackSlice k s).region ↔ axisTransform k p ∈ interior s.region := by
  simp only [SliceClassifier.mem_interior_region, pullbackSlice]
  rw [← inner_axisTransform k (axisTransformInv k s.normal) p, axisTransform_inv]

private theorem redOutliers_pullbackSlice (k : Fin 6) (R : Finset Point3) (s : SliceClassifier) :
    redOutliers R (pullbackSlice k s).region =
      redOutliers (R.image (axisTransform k)) s.region := by
  classical
  let L := R.toList
  have hLnd : L.Nodup := Finset.nodup_toList R
  have hLfin : L.toFinset = R := by ext x; simp [L]
  have hMnd : (L.map (axisTransform k)).Nodup := hLnd.map (axisTransform_injective k)
  have hMfin : (L.map (axisTransform k)).toFinset = R.image (axisTransform k) := by
    ext y; simp [L]
  rw [← hMfin, ← hLfin,
    redOutliers_toFinset_eq_countP hLnd _
      (fun r ↦ decide (r ∈ interior (pullbackSlice k s).region))
      (fun _ _ ↦ by rw [decide_eq_true_eq]),
    redOutliers_toFinset_eq_countP hMnd _
      (fun y ↦ decide (y ∈ interior s.region))
      (fun _ _ ↦ by rw [decide_eq_true_eq]),
    List.countP_map]
  refine List.countP_congr (fun r _ ↦ ?_)
  simp only [Function.comp_apply, decide_eq_true_eq]
  exact mem_pullbackSlice_interior k s r

private theorem blueOutliers_pullbackSlice (k : Fin 6) (B : Finset Point3) (s : SliceClassifier) :
    blueOutliers B (pullbackSlice k s).region =
      blueOutliers (B.image (axisTransform k)) s.region := by
  classical
  let L := B.toList
  have hLnd : L.Nodup := Finset.nodup_toList B
  have hLfin : L.toFinset = B := by ext x; simp [L]
  have hMnd : (L.map (axisTransform k)).Nodup := hLnd.map (axisTransform_injective k)
  have hMfin : (L.map (axisTransform k)).toFinset = B.image (axisTransform k) := by
    ext y; simp [L]
  rw [← hMfin, ← hLfin,
    blueOutliers_toFinset_eq_countP hLnd _
      (fun b ↦ decide (b ∉ (pullbackSlice k s).region))
      (fun _ _ ↦ by rw [decide_eq_true_eq]),
    blueOutliers_toFinset_eq_countP hMnd _
      (fun y ↦ decide (y ∉ s.region))
      (fun _ _ ↦ by rw [decide_eq_true_eq]),
    List.countP_map]
  refine List.countP_congr (fun b _ ↦ ?_)
  simp only [Function.comp_apply, decide_eq_true_eq, not_iff_not]
  exact mem_pullbackSlice_region k s b

private theorem redOutliers_pushforwardSlice (k : Fin 6) (R : Finset Point3)
    (s : SliceClassifier) :
    redOutliers (R.image (axisTransform k)) (pushforwardSlice k s).region =
      redOutliers R s.region := by
  have h1 : pullbackSlice k (pushforwardSlice k s) = s := by
    cases s with | mk n lo hi hle hn =>
      simp only [pullbackSlice, pushforwardSlice, axisTransformInv_self]
  rw [← redOutliers_pullbackSlice k R (pushforwardSlice k s), h1]

private theorem blueOutliers_pushforwardSlice (k : Fin 6) (B : Finset Point3)
    (s : SliceClassifier) :
    blueOutliers (B.image (axisTransform k)) (pushforwardSlice k s).region =
      blueOutliers B s.region := by
  have h1 : pullbackSlice k (pushforwardSlice k s) = s := by
    cases s with | mk n lo hi hle hn =>
      simp only [pullbackSlice, pushforwardSlice, axisTransformInv_self]
  rw [← blueOutliers_pullbackSlice k B (pushforwardSlice k s), h1]

/-- Build the tight blue-envelope slice `sliceOfDualSegment x y (lowerEnvelope B) (upperEnvelope B)`
for nonempty `B = bHead :: bTail` in `O(|B|)` ticks. -/
private noncomputable def sliceFromDualXYT (bHead : Point3) (bTail : List Point3)
    (xy : ℝ × ℝ) : TimeM ℕ SliceClassifier := do
  let z0 := dualPlaneEval bHead xy.1 xy.2
  let mm ← foldlT (fun (st : ℝ × ℝ) (b : Point3) ↦
    stepT 1 (min st.1 (dualPlaneEval b xy.1 xy.2), max st.2 (dualPlaneEval b xy.1 xy.2)))
    (z0, z0) bTail
  TimeM.tick 1
  if h : mm.1 ≤ mm.2 then
    pure (sliceOfDualSegment xy.1 xy.2 mm.1 mm.2 h)
  else
    pure (sliceOfDualSegment xy.1 xy.2 z0 z0 le_rfl)

private theorem sliceFromDualXYT_spec (bHead : Point3) (bTail : List Point3) (xy : ℝ × ℝ) :
    let B := bHead :: bTail
    have hBne : B.toFinset.Nonempty := ⟨bHead, by simp [B]⟩
    (sliceFromDualXYT bHead bTail xy).ret =
      sliceOfDualSegment xy.1 xy.2 (lowerEnvelope B.toFinset hBne xy.1 xy.2)
        (upperEnvelope B.toFinset hBne xy.1 xy.2)
        (lowerEnvelope_le_upperEnvelope B.toFinset hBne xy.1 xy.2) ∧
    (sliceFromDualXYT bHead bTail xy).time ≤ 2 * bTail.length + 2 := by
  let B := bHead :: bTail
  have hBne : B.toFinset.Nonempty := ⟨bHead, by simp [B]⟩
  have hfold : ∀ (ys : List Point3) (lo hi : ℝ), lo ≤ hi →
      let r := ys.foldl (fun (st : ℝ × ℝ) (b : Point3) ↦
        (min st.1 (dualPlaneEval b xy.1 xy.2), max st.2 (dualPlaneEval b xy.1 xy.2))) (lo, hi)
      r.1 ≤ lo ∧ hi ≤ r.2 ∧
      (∀ b ∈ ys, r.1 ≤ dualPlaneEval b xy.1 xy.2 ∧ dualPlaneEval b xy.1 xy.2 ≤ r.2) ∧
      (r.1 = lo ∨ ∃ b ∈ ys, r.1 = dualPlaneEval b xy.1 xy.2) ∧
      (r.2 = hi ∨ ∃ b ∈ ys, r.2 = dualPlaneEval b xy.1 xy.2) := by
    intro ys; induction ys with
    | nil =>
      intro lo hi _
      exact ⟨le_rfl, le_rfl, fun _ h ↦ by simp at h, Or.inl rfl, Or.inl rfl⟩
    | cons y tl ih =>
      intro lo hi hle
      simp only [List.foldl_cons]
      have hle' : min lo (dualPlaneEval y xy.1 xy.2) ≤ max hi (dualPlaneEval y xy.1 xy.2) :=
        (min_le_left _ _).trans (hle.trans (le_max_left _ _))
      have hrec := ih _ _ hle'
      refine ⟨hrec.1.trans (min_le_left _ _), (le_max_left _ _).trans hrec.2.1, fun b hb ↦ ?_,
        ?_, ?_⟩
      · rcases List.mem_cons.mp hb with rfl | htl
        · exact ⟨hrec.1.trans (min_le_right _ _), (le_max_right _ _).trans hrec.2.1⟩
        · exact hrec.2.2.1 b htl
      · rcases hrec.2.2.2.1 with h1 | ⟨b, hb, h1⟩
        · rcases min_choice lo (dualPlaneEval y xy.1 xy.2) with hm | hm
          · exact Or.inl (h1.trans hm)
          · exact Or.inr ⟨y, List.mem_cons_self, h1.trans hm⟩
        · exact Or.inr ⟨b, List.mem_cons_of_mem y hb, h1⟩
      · rcases hrec.2.2.2.2 with h2 | ⟨b, hb, h2⟩
        · rcases max_choice hi (dualPlaneEval y xy.1 xy.2) with hm | hm
          · exact Or.inl (h2.trans hm)
          · exact Or.inr ⟨y, List.mem_cons_self, h2.trans hm⟩
        · exact Or.inr ⟨b, List.mem_cons_of_mem y hb, h2⟩
  let z0 := dualPlaneEval bHead xy.1 xy.2
  have hf := hfold bTail z0 z0 le_rfl
  set mm := bTail.foldl (fun (st : ℝ × ℝ) (b : Point3) ↦
    (min st.1 (dualPlaneEval b xy.1 xy.2), max st.2 (dualPlaneEval b xy.1 xy.2))) (z0, z0)
  have hmm_lo : mm.1 = lowerEnvelope B.toFinset hBne xy.1 xy.2 := by
    apply le_antisymm
    · rw [le_lowerEnvelope_iff]
      intro b hb
      rcases List.mem_cons.mp (List.mem_toFinset.mp hb) with rfl | htl
      · exact hf.1
      · exact (hf.2.2.1 b htl).1
    · rcases hf.2.2.2.1 with h1 | ⟨b, hb, h1⟩
      · rw [h1]; exact lowerEnvelope_le_dualPlaneEval hBne (by simp [B]) xy.1 xy.2
      · rw [h1]; exact lowerEnvelope_le_dualPlaneEval hBne (by simp [B, hb]) xy.1 xy.2
  have hmm_hi : mm.2 = upperEnvelope B.toFinset hBne xy.1 xy.2 := by
    apply le_antisymm
    · rcases hf.2.2.2.2 with h2 | ⟨b, hb, h2⟩
      · rw [h2]; exact dualPlaneEval_le_upperEnvelope hBne (by simp [B]) xy.1 xy.2
      · rw [h2]; exact dualPlaneEval_le_upperEnvelope hBne (by simp [B, hb]) xy.1 xy.2
    · rw [upperEnvelope_le_iff]
      intro b hb
      rcases List.mem_cons.mp (List.mem_toFinset.mp hb) with rfl | htl
      · exact hf.2.1
      · exact (hf.2.2.1 b htl).2
  have hmm_ret : (foldlT (fun (st : ℝ × ℝ) (b : Point3) ↦
      stepT 1 (min st.1 (dualPlaneEval b xy.1 xy.2), max st.2 (dualPlaneEval b xy.1 xy.2)))
      (dualPlaneEval bHead xy.1 xy.2, dualPlaneEval bHead xy.1 xy.2) bTail).ret = mm := by
    rw [ret_foldlT]; simp only [ret_stepT]; rfl
  refine ⟨?_, ?_⟩
  · unfold sliceFromDualXYT
    dsimp only
    simp only [TimeM.ret_bind, hmm_ret, hmm_lo, hmm_hi,
      lowerEnvelope_le_upperEnvelope B.toFinset hBne xy.1 xy.2, ↓reduceDIte, TimeM.ret_pure]
    rfl
  · unfold sliceFromDualXYT
    dsimp only
    simp only [TimeM.time_bind, TimeM.time_tick]
    have ht := time_foldlT_le (fun (st : ℝ × ℝ) (b : Point3) ↦
      stepT 1 (min st.1 (dualPlaneEval b xy.1 xy.2), max st.2 (dualPlaneEval b xy.1 xy.2))) 1
      (fun _ _ ↦ by simp [time_stepT])
      (dualPlaneEval bHead xy.1 xy.2, dualPlaneEval bHead xy.1 xy.2) bTail
    have hif : ∀ (P : Prop) [Decidable P] (a : P → SliceClassifier) (b : ¬ P → SliceClassifier),
        (if h : P then (pure (a h) : TimeM ℕ SliceClassifier) else pure (b h)).time = 0 :=
      fun P _ a b ↦ by split_ifs <;> simp
    rw [hif]; omega

private theorem redOutliers_add_goodRedCount {R B : List Point3} (hR : R.Nodup)
    (hBne : B.toFinset.Nonempty) (x y : ℝ) :
    redOutliers R.toFinset
      (sliceOfDualSegment x y (lowerEnvelope B.toFinset hBne x y)
        (upperEnvelope B.toFinset hBne x y)
        (lowerEnvelope_le_upperEnvelope B.toFinset hBne x y)).region +
      goodRedCount R B x y = R.length := by
  classical
  have hred := redOutliers_toFinset_eq_countP hR
    (sliceOfDualSegment x y (lowerEnvelope B.toFinset hBne x y)
      (upperEnvelope B.toFinset hBne x y)
      (lowerEnvelope_le_upperEnvelope B.toFinset hBne x y)).region
    (fun r ↦ decide (lowerEnvelope B.toFinset hBne x y < dualPlaneEval r x y ∧
      dualPlaneEval r x y < upperEnvelope B.toFinset hBne x y))
    (fun r _ ↦ by rw [decide_eq_true_eq, mem_interior_sliceOfDualSegment_iff])
  rw [hred]; unfold goodRedCount
  have hcomp : ∀ r : Point3,
      (lowerEnvelope B.toFinset hBne x y < dualPlaneEval r x y ∧
        dualPlaneEval r x y < upperEnvelope B.toFinset hBne x y) ↔
      ¬ ((∀ b ∈ B, dualPlaneEval b x y ≤ dualPlaneEval r x y) ∨
         (∀ b ∈ B, dualPlaneEval r x y ≤ dualPlaneEval b x y)) := by
    intro r
    have h1 : (∀ b ∈ B, dualPlaneEval b x y ≤ dualPlaneEval r x y) ↔
        upperEnvelope B.toFinset hBne x y ≤ dualPlaneEval r x y := by
      rw [upperEnvelope_le_iff]
      exact ⟨fun h b hb ↦ h b (List.mem_toFinset.mp hb),
             fun h b hb ↦ h b (List.mem_toFinset.mpr hb)⟩
    have h2 : (∀ b ∈ B, dualPlaneEval r x y ≤ dualPlaneEval b x y) ↔
        dualPlaneEval r x y ≤ lowerEnvelope B.toFinset hBne x y := by
      rw [le_lowerEnvelope_iff]
      exact ⟨fun h b hb ↦ h b (List.mem_toFinset.mp hb),
             fun h b hb ↦ h b (List.mem_toFinset.mpr hb)⟩
    rw [h1, h2, not_or, not_le, not_le, and_comm]
  have hcongr : R.countP (fun r ↦ decide (lowerEnvelope B.toFinset hBne x y < dualPlaneEval r x y ∧
      dualPlaneEval r x y < upperEnvelope B.toFinset hBne x y)) =
      R.countP (fun r ↦ !decide ((∀ b ∈ B, dualPlaneEval b x y ≤ dualPlaneEval r x y) ∨
        (∀ b ∈ B, dualPlaneEval r x y ≤ dualPlaneEval b x y))) := by
    refine List.countP_congr (fun r _ ↦ ?_)
    by_cases hc : (∀ b ∈ B, dualPlaneEval b x y ≤ dualPlaneEval r x y) ∨
        (∀ b ∈ B, dualPlaneEval r x y ≤ dualPlaneEval b x y)
    · have hnot : ¬ (lowerEnvelope B.toFinset hBne x y < dualPlaneEval r x y ∧
          dualPlaneEval r x y < upperEnvelope B.toFinset hBne x y) := by
        rw [hcomp]; exact not_not.mpr hc
      simp [hc, hnot]
    · have hyes : lowerEnvelope B.toFinset hBne x y < dualPlaneEval r x y ∧
          dualPlaneEval r x y < upperEnvelope B.toFinset hBne x y := (hcomp r).mpr hc
      simp [hc, hyes]
  rw [hcongr]
  have hsum := List.length_eq_countP_add_countP
    (fun r ↦ decide ((∀ b ∈ B, dualPlaneEval b x y ≤ dualPlaneEval r x y) ∨
      (∀ b ∈ B, dualPlaneEval r x y ≤ dualPlaneEval b x y))) (l := R)
  rw [add_comm]
  exact hsum.symm

private noncomputable def solveSliceRedDirStep (R : List Point3) (bHead : Point3)
    (bTail : List Point3) (cur : SliceClassifier × ℕ) (k : Fin 6) :
    TimeM ℕ (SliceClassifier × ℕ) := do
  let Rk ← mapT (fun r ↦ stepT 1 (axisTransform k r)) R
  let bHk := axisTransform k bHead
  let bTk ← mapT (fun b ↦ stepT 1 (axisTransform k b)) bTail
  let dk ← solveSliceRedDirT Rk (bHk :: bTk)
  let sk ← sliceFromDualXYT bHk bTk dk.1
  TimeM.tick 1
  let sPull := pullbackSlice k sk
  if cur.2 < dk.2 then pure (sPull, dk.2) else pure cur

/-- Top-level `O(n³ log n)` algorithm finding an optimal slice classifier minimizing `k_R`
subject to `k_B = 0` (`main.tex:883-885`), looping over all 6 signed-axis orientations. -/
public noncomputable def solveSliceRedT (R B : List Point3) : TimeM ℕ SliceClassifier :=
  match B with
  | [] =>
    let e3 : Point3 := mkPoint3 0 0 1
    stepT 1 ⟨e3, 0, 0, le_rfl, (mkPoint3_ne_zero_iff _ _ _).mpr (Or.inr (Or.inr one_ne_zero))⟩
  | bHead :: bTail => do
    let d0 ← solveSliceRedDirT R (bHead :: bTail)
    let s0 ← sliceFromDualXYT bHead bTail d0.1
    let best ← foldlT (solveSliceRedDirStep R bHead bTail) (s0, d0.2) [0, 1, 2, 3, 4, 5]
    pure best.1

private theorem solveSliceRedT_orient_spec (R : List Point3) (hR : R.Nodup)
    (bHead : Point3) (bTail : List Point3) (k : Fin 6) :
    let B := bHead :: bTail
    let Rk := R.map (axisTransform k)
    let Bk := B.map (axisTransform k)
    have hBkne : Bk.toFinset.Nonempty := ⟨axisTransform k bHead, by simp [Bk, B]⟩
    let dk := (solveSliceRedDirT Rk Bk).ret
    let sk := sliceOfDualSegment dk.1.1 dk.1.2
      (lowerEnvelope Bk.toFinset hBkne dk.1.1 dk.1.2)
      (upperEnvelope Bk.toFinset hBkne dk.1.1 dk.1.2)
      (lowerEnvelope_le_upperEnvelope Bk.toFinset hBkne dk.1.1 dk.1.2)
    blueOutliers B.toFinset (pullbackSlice k sk).region = 0 ∧
    redOutliers R.toFinset (pullbackSlice k sk).region + dk.2 ≤ R.length ∧
    (∀ x y : ℝ, goodRedCount Rk Bk x y ≤ dk.2) := by
  classical
  dsimp only
  let B := bHead :: bTail
  let Rk := R.map (axisTransform k)
  let Bk := B.map (axisTransform k)
  have hBkne : Bk.toFinset.Nonempty := ⟨axisTransform k bHead, by simp [Bk, B]⟩
  have hRk_nd : Rk.Nodup := hR.map (axisTransform_injective k)
  have hdk := solveSliceRedDirT_spec Rk Bk
  let dk := (solveSliceRedDirT Rk Bk).ret
  let sk := sliceOfDualSegment dk.1.1 dk.1.2
    (lowerEnvelope Bk.toFinset hBkne dk.1.1 dk.1.2)
    (upperEnvelope Bk.toFinset hBkne dk.1.1 dk.1.2)
    (lowerEnvelope_le_upperEnvelope Bk.toFinset hBkne dk.1.1 dk.1.2)
  have hRimg : R.toFinset.image (axisTransform k) = Rk.toFinset := by ext y; simp [Rk]
  have hBimg : B.toFinset.image (axisTransform k) = Bk.toFinset := by ext y; simp [Bk]
  have hB0 : blueOutliers B.toFinset (pullbackSlice k sk).region = 0 := by
    rw [blueOutliers_pullbackSlice, hBimg, blueOutliers_eq_zero_iff]
    intro b hb
    rw [mem_sliceOfDualSegment_iff]
    exact ⟨lowerEnvelope_le_dualPlaneEval hBkne hb _ _,
           dualPlaneEval_le_upperEnvelope hBkne hb _ _⟩
  have hR_sum : redOutliers Rk.toFinset sk.region + goodRedCount Rk Bk dk.1.1 dk.1.2 =
      Rk.length := redOutliers_add_goodRedCount hRk_nd hBkne dk.1.1 dk.1.2
  have hR_eq : redOutliers R.toFinset (pullbackSlice k sk).region =
      redOutliers Rk.toFinset sk.region := by
    rw [redOutliers_pullbackSlice, hRimg]
  have hRlen : Rk.length = R.length := List.length_map _
  have hdk1 : dk.2 ≤ goodRedCount Rk Bk dk.1.1 dk.1.2 := hdk.1
  have hRle : redOutliers R.toFinset (pullbackSlice k sk).region + dk.2 ≤ R.length := by omega
  exact ⟨hB0, hRle, hdk.2.1⟩

private theorem sliceOfDualSegment_map_cons_eq (k : Fin 6) (bHead : Point3)
    (bTail : List Point3) (xy : ℝ × ℝ) :
    have h1 : (axisTransform k bHead :: bTail.map (axisTransform k)).toFinset.Nonempty :=
      ⟨axisTransform k bHead, by simp⟩
    have h2 : ((bHead :: bTail).map (axisTransform k)).toFinset.Nonempty :=
      ⟨axisTransform k bHead, by simp⟩
    sliceOfDualSegment xy.1 xy.2
        (lowerEnvelope (axisTransform k bHead :: bTail.map (axisTransform k)).toFinset h1 xy.1 xy.2)
        (upperEnvelope (axisTransform k bHead :: bTail.map (axisTransform k)).toFinset h1 xy.1 xy.2)
        (lowerEnvelope_le_upperEnvelope _ h1 xy.1 xy.2) =
      sliceOfDualSegment xy.1 xy.2
        (lowerEnvelope ((bHead :: bTail).map (axisTransform k)).toFinset h2 xy.1 xy.2)
        (upperEnvelope ((bHead :: bTail).map (axisTransform k)).toFinset h2 xy.1 xy.2)
        (lowerEnvelope_le_upperEnvelope _ h2 xy.1 xy.2) := rfl

private theorem bind_dirStep_ret {α β : Type} (mR : TimeM ℕ α) (mB : TimeM ℕ β)
    (fDir : α → β → TimeM ℕ ((ℝ × ℝ) × ℕ))
    (fSlice : β → ℝ × ℝ → TimeM ℕ SliceClassifier)
    (pull : SliceClassifier → SliceClassifier) (cur : SliceClassifier × ℕ) :
    (do
      let Rk ← mR
      let bTk ← mB
      let dk ← fDir Rk bTk
      let sk ← fSlice bTk dk.1
      TimeM.tick 1
      let sPull := pull sk
      if cur.2 < dk.2 then pure (sPull, dk.2) else pure cur).ret =
      let dk := (fDir mR.ret mB.ret).ret
      if cur.2 < dk.2 then (pull (fSlice mB.ret dk.1).ret, dk.2) else cur := by
  simp only [TimeM.ret_bind]
  split_ifs <;> simp only [TimeM.ret_pure]

private theorem solveSliceRedDirStep_ret (R : List Point3) (bHead : Point3)
    (bTail : List Point3) (cur : SliceClassifier × ℕ) (k : Fin 6) :
    let dk := (solveSliceRedDirT (R.map (axisTransform k))
      ((bHead :: bTail).map (axisTransform k))).ret
    (solveSliceRedDirStep R bHead bTail cur k).ret =
      if cur.2 < dk.2 then
        (pullbackSlice k (sliceFromDualXYT (axisTransform k bHead)
          (bTail.map (axisTransform k)) dk.1).ret, dk.2)
      else cur := by
  have h1 := bind_dirStep_ret
    (mapT (fun r ↦ stepT 1 (axisTransform k r)) R)
    (mapT (fun b ↦ stepT 1 (axisTransform k b)) bTail)
    (fun Rk bTk ↦ solveSliceRedDirT Rk (axisTransform k bHead :: bTk))
    (fun bTk xy ↦ sliceFromDualXYT (axisTransform k bHead) bTk xy)
    (pullbackSlice k) cur
  have hmapR : (mapT (fun r ↦ stepT 1 (axisTransform k r)) R).ret =
      R.map (axisTransform k) := by rw [ret_mapT]; simp only [ret_stepT]
  have hmapB : (mapT (fun b ↦ stepT 1 (axisTransform k b)) bTail).ret =
      bTail.map (axisTransform k) := by rw [ret_mapT]; simp only [ret_stepT]
  rw [hmapR, hmapB, ← List.map_cons] at h1
  exact h1

private theorem solveSliceRedT_fold_spec (R : List Point3) (hR : R.Nodup)
    (bHead : Point3) (bTail : List Point3) (ks : List (Fin 6)) (cur : SliceClassifier × ℕ)
    (hB0 : blueOutliers (bHead :: bTail).toFinset cur.1.region = 0)
    (hRle : redOutliers R.toFinset cur.1.region + cur.2 ≤ R.length) :
    let B := bHead :: bTail
    let res := (foldlT (solveSliceRedDirStep R bHead bTail) cur ks).ret
    blueOutliers B.toFinset res.1.region = 0 ∧
    redOutliers R.toFinset res.1.region + res.2 ≤ R.length ∧
    cur.2 ≤ res.2 ∧
    ∀ k ∈ ks, ∀ x y : ℝ, goodRedCount (R.map (axisTransform k)) (B.map (axisTransform k))
      x y ≤ res.2 := by
  induction ks generalizing cur with
  | nil =>
    simp only [ret_foldlT, List.foldl_nil]
    exact ⟨hB0, hRle, le_rfl, fun _ h _ _ ↦ by simp at h⟩
  | cons k tl ih =>
    let B := bHead :: bTail
    set dk := (solveSliceRedDirT (R.map (axisTransform k)) (B.map (axisTransform k))).ret
    have hdir_ret : (solveSliceRedDirStep R bHead bTail cur k).ret =
        if cur.2 < dk.2 then (pullbackSlice k (sliceFromDualXYT (axisTransform k bHead)
          (bTail.map (axisTransform k)) dk.1).ret, dk.2) else cur :=
      solveSliceRedDirStep_ret R bHead bTail cur k
    have hsk_eq :
        (sliceFromDualXYT (axisTransform k bHead) (bTail.map (axisTransform k)) dk.1).ret =
        sliceOfDualSegment dk.1.1 dk.1.2
          (lowerEnvelope (B.map (axisTransform k)).toFinset
            ⟨axisTransform k bHead, by simp [B]⟩ dk.1.1 dk.1.2)
          (upperEnvelope (B.map (axisTransform k)).toFinset
            ⟨axisTransform k bHead, by simp [B]⟩ dk.1.1 dk.1.2)
          (lowerEnvelope_le_upperEnvelope _ ⟨axisTransform k bHead, by simp [B]⟩ dk.1.1 dk.1.2) :=
      (sliceFromDualXYT_spec (axisTransform k bHead) (bTail.map (axisTransform k)) dk.1).1.trans
        (sliceOfDualSegment_map_cons_eq k bHead bTail dk.1)
    have hok := solveSliceRedT_orient_spec R hR bHead bTail k
    have hnxt_B0 : blueOutliers B.toFinset
        (solveSliceRedDirStep R bHead bTail cur k).ret.1.region = 0 := by
      rw [hdir_ret]; split_ifs
      · dsimp only; rw [hsk_eq]; exact hok.1
      · exact hB0
    have hnxt_R : redOutliers R.toFinset
        (solveSliceRedDirStep R bHead bTail cur k).ret.1.region +
        (solveSliceRedDirStep R bHead bTail cur k).ret.2 ≤ R.length := by
      rw [hdir_ret]; split_ifs
      · dsimp only; rw [hsk_eq]; exact hok.2.1
      · exact hRle
    have hnxt_ge : cur.2 ≤ (solveSliceRedDirStep R bHead bTail cur k).ret.2 := by
      rw [hdir_ret]; split_ifs with h <;> omega
    have hnxt_k : ∀ x y : ℝ, goodRedCount (R.map (axisTransform k)) (B.map (axisTransform k))
        x y ≤ (solveSliceRedDirStep R bHead bTail cur k).ret.2 := by
      intro x y; have hg := hok.2.2 x y
      rw [hdir_ret]; split_ifs with h
      · exact hg
      · exact hg.trans (not_lt.mp h)
    have hrec := ih (solveSliceRedDirStep R bHead bTail cur k).ret hnxt_B0 hnxt_R
    have hcons_ret : (foldlT (solveSliceRedDirStep R bHead bTail) cur (k :: tl)).ret =
        (foldlT (solveSliceRedDirStep R bHead bTail)
          (solveSliceRedDirStep R bHead bTail cur k).ret tl).ret := by
      simp only [ret_foldlT, List.foldl_cons]
    dsimp only
    rw [hcons_ret]
    refine ⟨hrec.1, hrec.2.1, hnxt_ge.trans hrec.2.2.1, fun k' hk' x y ↦ ?_⟩
    rcases List.mem_cons.mp hk' with rfl | htl
    · exact (hnxt_k x y).trans hrec.2.2.1
    · exact hrec.2.2.2 k' htl x y

private theorem solveSliceRedT_opt_cons (R : List Point3) (hR : R.Nodup)
    (bHead : Point3) (bTail : List Point3) :
    IsOptimalClassifier SliceClassifier.region .red R.toFinset (bHead :: bTail).toFinset
      (solveSliceRedT R (bHead :: bTail)).ret := by
  classical
  let B := bHead :: bTail
  have hBne : B.toFinset.Nonempty := ⟨bHead, by simp [B]⟩
  have hd0 := solveSliceRedDirT_spec R B
  have hs0 := sliceFromDualXYT_spec bHead bTail (solveSliceRedDirT R B).ret.1
  set s0 := (sliceFromDualXYT bHead bTail (solveSliceRedDirT R B).ret.1).ret
  set c0 := (solveSliceRedDirT R B).ret.2
  have hs0_B0 : blueOutliers B.toFinset s0.region = 0 := by
    rw [show s0 = _ from hs0.1, blueOutliers_eq_zero_iff]
    intro b hb; rw [mem_sliceOfDualSegment_iff]
    exact ⟨lowerEnvelope_le_dualPlaneEval hBne hb _ _,
           dualPlaneEval_le_upperEnvelope hBne hb _ _⟩
  have hs0_R : redOutliers R.toFinset s0.region + c0 ≤ R.length := by
    have hs0_eq : s0 = sliceOfDualSegment (solveSliceRedDirT R B).ret.1.1
        (solveSliceRedDirT R B).ret.1.2
        (lowerEnvelope B.toFinset hBne (solveSliceRedDirT R B).ret.1.1
          (solveSliceRedDirT R B).ret.1.2)
        (upperEnvelope B.toFinset hBne (solveSliceRedDirT R B).ret.1.1
          (solveSliceRedDirT R B).ret.1.2)
        (lowerEnvelope_le_upperEnvelope B.toFinset hBne (solveSliceRedDirT R B).ret.1.1
          (solveSliceRedDirT R B).ret.1.2) := hs0.1
    rw [hs0_eq]
    have hsum := redOutliers_add_goodRedCount hR hBne
      (solveSliceRedDirT R B).ret.1.1 (solveSliceRedDirT R B).ret.1.2
    have hle : c0 ≤ goodRedCount R B (solveSliceRedDirT R B).ret.1.1
        (solveSliceRedDirT R B).ret.1.2 := hd0.1
    omega
  have hfin := solveSliceRedT_fold_spec R hR bHead bTail [0, 1, 2, 3, 4, 5] (s0, c0) hs0_B0 hs0_R
  have hret_eq : (solveSliceRedT R (bHead :: bTail)).ret =
      (foldlT (solveSliceRedDirStep R bHead bTail) (s0, c0) [0, 1, 2, 3, 4, 5]).ret.1 := by
    unfold solveSliceRedT
    simp only [TimeM.ret_bind, TimeM.ret_pure, s0, c0, B]
  rw [hret_eq, isOptimalClassifier_iff]
  refine ⟨by rw [isFeasibleFor_red]; exact hfin.1, fun s' hs' ↦ ?_⟩
  simp only [isFeasibleFor_red] at hs'
  simp only [outlierScore_red]
  rcases exists_axisTransform_normal_pos s'.normal_ne_zero with ⟨k, hk_pos⟩
  have hk_mem : k ∈ ([0, 1, 2, 3, 4, 5] : List (Fin 6)) := by fin_cases k <;> decide
  let Rk := R.map (axisTransform k)
  let Bk := B.map (axisTransform k)
  have hRk_nd : Rk.Nodup := hR.map (axisTransform_injective k)
  have hBkne : Bk.toFinset.Nonempty := ⟨axisTransform k bHead, by simp [Bk, B]⟩
  have hRimg : R.toFinset.image (axisTransform k) = Rk.toFinset := by ext y; simp [Rk]
  have hBimg : B.toFinset.image (axisTransform k) = Bk.toFinset := by ext y; simp [Bk]
  let sPush := pushforwardSlice k s'
  have hnz : 0 < sPush.normal 2 := hk_pos
  let a := -sPush.normal 0 / sPush.normal 2
  let b := -sPush.normal 1 / sPush.normal 2
  let z_lo := -sPush.hi / sPush.normal 2
  let z_hi := -sPush.lo / sPush.normal 2
  have hz_le : z_lo ≤ z_hi :=
    div_le_div_of_nonneg_right (neg_le_neg sPush.lo_le_hi) hnz.le
  let sDual := sliceOfDualSegment a b z_lo z_hi hz_le
  have hsDual_reg : sDual.region = sPush.region := by
    ext p
    rw [mem_sliceOfDualSegment_iff, SliceClassifier.mem_region, dualPlaneEval_eq, inner_point3]
    dsimp only [a, b, z_lo, z_hi]
    have hlin : (p 0 * (-sPush.normal 0 / sPush.normal 2) +
        p 1 * (-sPush.normal 1 / sPush.normal 2) - p 2) * sPush.normal 2 =
        -(sPush.normal 0 * p 0 + sPush.normal 1 * p 1 + sPush.normal 2 * p 2) := by
      field_simp [hnz.ne']; ring
    have hc1 : (-sPush.hi / sPush.normal 2) * sPush.normal 2 = -sPush.hi :=
      div_mul_cancel₀ _ hnz.ne'
    have hc2 : (-sPush.lo / sPush.normal 2) * sPush.normal 2 = -sPush.lo :=
      div_mul_cancel₀ _ hnz.ne'
    constructor
    · rintro ⟨h1, h2⟩
      have h1' := mul_le_mul_of_nonneg_right h1 hnz.le
      have h2' := mul_le_mul_of_nonneg_right h2 hnz.le
      rw [hc1, hlin] at h1'; rw [hc2, hlin] at h2'
      exact ⟨by linarith, by linarith⟩
    · rintro ⟨h1, h2⟩
      exact ⟨le_of_mul_le_mul_right (by rw [hc1, hlin]; linarith) hnz,
             le_of_mul_le_mul_right (by rw [hc2, hlin]; linarith) hnz⟩
  have hB_in : ∀ p ∈ Bk.toFinset, p ∈ sDual.region := by
    have hb0 : blueOutliers Bk.toFinset sPush.region = 0 := by
      rw [← hBimg, blueOutliers_pushforwardSlice]; exact hs'
    intro p hp; rw [hsDual_reg]; exact (blueOutliers_eq_zero_iff.mp hb0) p hp
  have hlo_le : z_lo ≤ lowerEnvelope Bk.toFinset hBkne a b := by
    rw [le_lowerEnvelope_iff]
    intro p hp; exact ((mem_sliceOfDualSegment_iff hz_le p).mp (hB_in p hp)).1
  have hhi_le : upperEnvelope Bk.toFinset hBkne a b ≤ z_hi := by
    rw [upperEnvelope_le_iff]
    intro p hp; exact ((mem_sliceOfDualSegment_iff hz_le p).mp (hB_in p hp)).2
  let sEnv := sliceOfDualSegment a b (lowerEnvelope Bk.toFinset hBkne a b)
    (upperEnvelope Bk.toFinset hBkne a b) (lowerEnvelope_le_upperEnvelope Bk.toFinset hBkne a b)
  have hmono_R : redOutliers Rk.toFinset sEnv.region ≤ redOutliers R.toFinset s'.region := by
    rw [← redOutliers_pushforwardSlice k R.toFinset s', hRimg, ← hsDual_reg]
    apply redOutliers_le_of_subset
    intro r _ hr
    rw [mem_interior_sliceOfDualSegment_iff] at hr ⊢
    exact ⟨lt_of_le_of_lt hlo_le hr.1, lt_of_lt_of_le hr.2 hhi_le⟩
  have hsum_k : redOutliers Rk.toFinset sEnv.region + goodRedCount Rk Bk a b = Rk.length :=
    redOutliers_add_goodRedCount hRk_nd hBkne a b
  have hRlen : Rk.length = R.length := List.length_map _
  have hle_good : goodRedCount Rk Bk a b ≤
      (foldlT (solveSliceRedDirStep R bHead bTail) (s0, c0) [0, 1, 2, 3, 4, 5]).ret.2 :=
    hfin.2.2.2 k hk_mem a b
  have hres_sum := hfin.2.1
  omega

private theorem solveSliceRedT_time_cons (R : List Point3) (bHead : Point3)
    (bTail : List Point3) :
    (solveSliceRedT R (bHead :: bTail)).time ≤
      15000 * ((R.length + (bHead :: bTail).length) ^ 3 *
        Nat.clog 2 (R.length + (bHead :: bTail).length + 2) + 1) := by
  classical
  unfold solveSliceRedT
  dsimp only
  simp only [TimeM.time_bind, TimeM.time_pure, add_zero]
  set n := R.length + (bHead :: bTail).length
  have hd0_t : (solveSliceRedDirT R (bHead :: bTail)).time ≤
      2000 * (n ^ 3 * Nat.clog 2 (n + 2) + 1) :=
    (solveSliceRedDirT_spec R (bHead :: bTail)).2.2
  have hs0_t := (sliceFromDualXYT_spec bHead bTail
    (solveSliceRedDirT R (bHead :: bTail)).ret.1).2
  have hstep_t : ∀ (cur : SliceClassifier × ℕ) (k : Fin 6),
      (solveSliceRedDirStep R bHead bTail cur k).time ≤
        2000 * (n ^ 3 * Nat.clog 2 (n + 2) + 1) + 4 * n + 6 := by
    intro cur k
    unfold solveSliceRedDirStep
    dsimp only
    simp only [TimeM.time_bind, TimeM.time_tick]
    have hm1 := time_mapT_le (fun r ↦ stepT 1 (axisTransform k r)) 1
      (fun _ ↦ by simp [time_stepT]) R
    have hm2 := time_mapT_le (fun b ↦ stepT 1 (axisTransform k b)) 1
      (fun _ ↦ by simp [time_stepT]) bTail
    have hmapR : (mapT (fun r ↦ stepT 1 (axisTransform k r)) R).ret =
        R.map (axisTransform k) := by rw [ret_mapT]; simp only [ret_stepT]
    have hmapB : (mapT (fun b ↦ stepT 1 (axisTransform k b)) bTail).ret =
        bTail.map (axisTransform k) := by rw [ret_mapT]; simp only [ret_stepT]
    have hdk := (solveSliceRedDirT_spec (R.map (axisTransform k))
      (axisTransform k bHead :: bTail.map (axisTransform k))).2.2
    have hsk_t := (sliceFromDualXYT_spec (axisTransform k bHead)
      (bTail.map (axisTransform k))
      (solveSliceRedDirT (R.map (axisTransform k))
        (axisTransform k bHead :: bTail.map (axisTransform k))).ret.1).2
    have hlen_eq : (R.map (axisTransform k)).length +
        (axisTransform k bHead :: bTail.map (axisTransform k)).length = n := by
      simp [n]
    have hif_t : ∀ (P : Prop) [Decidable P] (a b : SliceClassifier × ℕ),
        (if P then (pure a : TimeM ℕ (SliceClassifier × ℕ)) else pure b).time = 0 :=
      fun P _ a b ↦ by split_ifs <;> simp
    rw [hmapR, hmapB, hif_t]
    rw [hlen_eq] at hdk
    simp only [List.length_map] at hsk_t
    have hbT_le : bTail.length ≤ n := by simp [n]; omega
    have hR_le : R.length ≤ n := by simp [n]
    have hRn : R.length + bTail.length ≤ n := by simp [n]
    omega
  have hfold_t := time_foldlT_le (solveSliceRedDirStep R bHead bTail)
    (2000 * (n ^ 3 * Nat.clog 2 (n + 2) + 1) + 4 * n + 6) hstep_t
    ((sliceFromDualXYT bHead bTail (solveSliceRedDirT R (bHead :: bTail)).ret.1).ret,
      (solveSliceRedDirT R (bHead :: bTail)).ret.2) [0, 1, 2, 3, 4, 5]
  simp only [List.length_cons, List.length_nil] at hfold_t
  have hL1 : 1 ≤ Nat.clog 2 (n + 2) := clog2_pos_add_two n
  have hn1 : n ≤ n ^ 3 * Nat.clog 2 (n + 2) + 1 := by
    rcases eq_or_ne n 0 with hn | hne
    · rw [hn]; omega
    · have h1 : n ≤ n ^ 3 := Nat.le_self_pow (by decide : 3 ≠ 0) n
      have h2 : n ^ 3 ≤ n ^ 3 * Nat.clog 2 (n + 2) := Nat.le_mul_of_pos_right _ (by omega)
      omega
  have hbt : bTail.length ≤ n := by simp [n]; omega
  omega

/-- **Theorem 5.1 (Slice, minimizing `k_R`, `O(n³ log n)`)** (`main.tex:883-885`): for any finite
nodup point set `R` and finite point set `B` in `ℝ³` (`n = |R| + |B|`), `solveSliceRedT R B`
computes an optimal slice classifier minimizing red outliers `k_R` subject to `k_B = 0` in
`O(n³ log n)` Real-RAM ticks (`≤ 15000 * (n³ * Nat.clog 2 (n + 2) + 1)`), with zero
general-position assumptions. -/
public theorem theorem_5_1_slice_red (R B : List Point3) (hR : R.Nodup) :
    IsOptimalClassifier SliceClassifier.region .red R.toFinset B.toFinset
      (solveSliceRedT R B).ret ∧
    (solveSliceRedT R B).time ≤
      15000 * ((R.length + B.length) ^ 3 * Nat.clog 2 (R.length + B.length + 2) + 1) := by
  cases B with
  | nil =>
    unfold solveSliceRedT
    simp only [ret_stepT, time_stepT, List.length_nil, add_zero]
    refine ⟨?_, by omega⟩
    rw [isOptimalClassifier_iff]
    refine ⟨by simp [blueOutliers_eq_zero_iff], fun s' _ ↦ ?_⟩
    have h0 : redOutliers R.toFinset
        (SliceClassifier.mk (mkPoint3 0 0 1) 0 0 le_rfl
          ((mkPoint3_ne_zero_iff _ _ _).mpr (Or.inr (Or.inr one_ne_zero)))).region = 0 := by
      rw [redOutliers_eq_zero_iff]
      intro r _ hmem; rw [SliceClassifier.mem_interior_region] at hmem; linarith
    simp [h0]
  | cons bHead bTail =>
    exact ⟨solveSliceRedT_opt_cons R hR bHead bTail, solveSliceRedT_time_cons R bHead bTail⟩

end Papers.arxiv_2607_19754
